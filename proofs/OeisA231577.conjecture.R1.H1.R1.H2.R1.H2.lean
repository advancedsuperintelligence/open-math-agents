import OMAReductions.R_OeisA231577_conjecture_R1_H1_R1_H2_R1
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.AlgebraicGeometry.EllipticCurve.NormalForms
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison

The elliptic curve addition, scalar replay and reduction proofs are adapted
from HexECPP and HexECPPTheory, commit 3a1b9813b1d1876ae0c89f5cfc20da05547bd854
of https://github.com/kim-em/hex-dev. This adaptation counts affine points
over a prime field, checks a stronger numerical bound and batches modular inverses.
-/
namespace Hex.ECPP



/-- Coordinates used when checking a primality certificate's scalar
multiplication: either the point at infinity or a finite pair of natural
numbers. Curve membership and reduced coordinates are checked separately. -/
inductive Point where
  | infinity
  | affine (x y : Nat)
deriving BEq, DecidableEq

/-- Natural subtraction interpreted modulo `n`, for canonical operands. -/

def modSub (n a b : Nat) : Nat := (a % n + n - b % n) % n

/-- The equation of the short Weierstrass curve. -/

def onCurve (n a b x y : Nat) : Bool :=
  (y * y) % n == (x * x * x + a * x + b) % n

/-- A canonical point has both coordinates below the modulus. -/

def Point.canonical (n : Nat) : Point → Bool
  | .infinity => true
  | .affine x y => x < n && y < n

/-- Infinity belongs to every short curve; finite points satisfy its equation. -/

def Point.onCurve (n a b : Nat) : Point → Bool
  | .infinity => true
  | .affine x y => Hex.ECPP.onCurve n a b x y

/-- Complete one division branch, consuming exactly one inverse witness. -/

def addWithInverse (n x₁ y₁ x₂ d v : Nat)
    (inverses : List Nat) : Option (Point × List Nat) := do
  let u :: rest := inverses | none
  if !(u < n && d * u % n == 1) then none
  else
    let slope := v * u % n
    let x₃ := modSub n (modSub n (slope * slope % n) x₁) x₂
    let y₃ := modSub n (slope * (modSub n x₁ x₃) % n) y₁
    some (.affine x₃ y₃, rest)

/-- A candidate inverse produced by the Euclidean algorithm. Every use is checked. -/
def invFuel (fuel : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ → ℕ → ℕ)
    (fun _ _ _ u _ => u)
    (fun _ go n r s u v =>
      bif Nat.beq s 0 then u
      else go n s (r % s) v ((u + n - (r / s * v % n)) % n)) fuel

def invCandidate (n d : ℕ) : ℕ :=
  invFuel (2 * n.log2 + 3) n n d 0 1



def add? (n a : Nat) (P Q : Point) (inverses : List Nat) :
    Option (Point × List Nat) :=
  match P, Q with
  | .infinity, Q => some (Q, inverses)
  | P, .infinity => some (P, inverses)
  | .affine x₁ y₁, .affine x₂ y₂ =>
    if x₁ == x₂ then
      if (y₁ + y₂) % n == 0 then some (.infinity, inverses)
      else if y₁ == y₂ then
        addWithInverse n x₁ y₁ x₂ (2 * y₁ % n)
          ((3 * x₁ * x₁ + a) % n) inverses
      else none
    else
      addWithInverse n x₁ y₁ x₂ (modSub n x₂ x₁)
        (modSub n y₂ y₁) inverses

/-- Replay accepts only canonical points on the supplied curve after each
addition. This makes both arithmetic invariants local, executable checks. -/

def checkedAdd? (n a b : Nat) (P Q : Point) (inverses : List Nat) :
    Option (Point × List Nat) := do
  let (R, rest) ← add? n a P Q inverses
  if R.canonical n && R.onCurve n a b then some (R, rest) else none

/-- Accepted checked additions satisfy the raw branch and both local arithmetic invariants. -/
theorem checkedAdd_facts {n a b : Nat} {P Q R : Point}
    {ws rest : List Nat}
    (h : checkedAdd? n a b P Q ws = some (R, rest)) :
    add? n a P Q ws = some (R, rest) ∧
      R.canonical n = true ∧ R.onCurve n a b = true := by
  unfold checkedAdd? at h
  cases hadd : add? n a P Q ws with
  | none => simp [hadd] at h
  | some pair =>
      rcases pair with ⟨S, tail⟩
      simp [hadd] at h
      rcases h with ⟨⟨hcan, hcurve⟩, rfl, rfl⟩
      exact ⟨rfl, hcan, hcurve⟩

/-- Modular subtraction returns a canonical residue for a positive modulus. -/
theorem modSub_lt {n a b : Nat} (hn : 0 < n) : modSub n a b < n := by
  exact Nat.mod_lt _ hn

/-- A successful division branch returns canonical coordinates. -/
theorem addWithInverse_canonical {n x₁ y₁ x₂ d v : Nat}
    {ws rest : List Nat} {R : Point} (hn : 0 < n)
    (h : addWithInverse n x₁ y₁ x₂ d v ws = some (R, rest)) :
    R.canonical n = true := by
  unfold addWithInverse at h
  cases ws with
  | nil => simp at h
  | cons u tail =>
    simp only at h
    split at h
    · simp at h
    · cases h
      simp [Point.canonical, modSub_lt hn]

/-- A successful division branch used exactly the next checked witness. -/
theorem addWithInverse_spec {n x₁ y₁ x₂ d v : Nat}
    {ws rest : List Nat} {R : Point}
    (h : addWithInverse n x₁ y₁ x₂ d v ws = some (R, rest)) :
    ∃ u, ws = u :: rest ∧ u < n ∧ d * u % n = 1 ∧
      R = .affine
        (modSub n (modSub n ((v * u % n) * (v * u % n) % n) x₁) x₂)
        (modSub n ((v * u % n) *
          (modSub n x₁ (modSub n (modSub n ((v * u % n) * (v * u % n) % n) x₁) x₂)) % n) y₁) := by
  cases ws with
  | nil => simp [addWithInverse] at h
  | cons u tail =>
    by_cases hu : u < n ∧ d * u % n = 1
    · have hbool : (u < n && d * u % n == 1) = true := by
        simp [hu.1, hu.2]
      simp only [addWithInverse, hbool, Bool.not_true, Bool.false_eq_true,
        ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      exact ⟨u, rfl, hu.1, hu.2, rfl⟩
    · have hbool : (u < n && d * u % n == 1) = false := by
        apply eq_false_of_ne_true
        intro htrue
        simp only [Bool.and_eq_true, decide_eq_true_iff, beq_iff_eq] at htrue
        exact hu htrue
      simp [addWithInverse, hbool] at h




/-- Replay the remaining `bits` of `q`, from high index to low index. -/

def replayBits (n a b q : Nat) (Q : Point) :
    (bits : Nat) → Point → List Nat → Option (Point × List Nat)
  | 0, R, inverses => some (R, inverses)
  | bits + 1, R, inverses => do
      let (D, inverses) ← checkedAdd? n a b R R inverses
      let (S, inverses) ←
        if q.testBit bits then checkedAdd? n a b D Q inverses
        else some (D, inverses)
      replayBits n a b q Q bits S inverses

/-- Calculate `q • Q` by binary doubling and addition modulo `n`, verifying
the supplied inverse for every division. Return the resulting point and any
unused inverses, or `none` if a required arithmetic check fails. -/

def replay (n a b q : Nat) (Q : Point) (inverses : List Nat) :
    Option (Point × List Nat) :=
  replayBits n a b q Q ((q.log2 + 1)) .infinity inverses

/-- Verify `q • Q = O` modulo `n`, with every supplied inverse used exactly
once. The certificate for `q` and the curve's nonsingularity are checked
separately by `check`. -/

def replayDone (n a b q : Nat) (Q : Point) (inverses : List Nat) : Bool :=
  match replay n a b q Q inverses with
  | some (.infinity, []) => true
  | _ => false

/-- Every point returned by an accepted replay prefix is a canonical point
on the supplied curve. The induction follows the actual bit schedule. -/
theorem replayBits_facts {n a b q : Nat} (Q : Point) :
    ∀ bits R S ws rest,
      R.canonical n = true → R.onCurve n a b = true →
      replayBits n a b q Q bits R ws = some (S, rest) →
      S.canonical n = true ∧ S.onCurve n a b = true
  | 0, R, S, ws, rest, hcan, hcurve, h => by
      simp only [replayBits, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      exact ⟨hcan, hcurve⟩
  | bits + 1, R, S, ws, rest, _, _, h => by
      cases hD : checkedAdd? n a b R R ws with
      | none => simp [replayBits, hD] at h
      | some pair =>
          rcases pair with ⟨D, ws₁⟩
          have hDf := checkedAdd_facts hD
          cases hbit : q.testBit bits with
          | false =>
              have hrec : replayBits n a b q Q bits D ws₁ =
                  some (S, rest) := by
                simpa [replayBits, hD, hbit] using h
              exact replayBits_facts Q bits D S ws₁ rest hDf.2.1 hDf.2.2 hrec
          | true =>
              cases hT : checkedAdd? n a b D Q ws₁ with
              | none => simp [replayBits, hD, hbit, hT] at h
              | some pair =>
                  rcases pair with ⟨T, ws₂⟩
                  have hTf := checkedAdd_facts hT
                  have hrec : replayBits n a b q Q bits T ws₂ =
                      some (S, rest) := by
                    simpa [replayBits, hD, hbit, hT] using h
                  exact replayBits_facts Q bits T S ws₂ rest
                    hTf.2.1 hTf.2.2 hrec

/-- A successful scalar replay returns canonical coordinates satisfying the curve equation. -/
theorem replay_facts {n a b q : Nat} {Q S : Point} {ws rest : List Nat}
    (h : replay n a b q Q ws = some (S, rest)) :
    S.canonical n = true ∧ S.onCurve n a b = true := by
  exact replayBits_facts Q ((q.log2 + 1)) .infinity S ws rest
    (by rfl) (by rfl) h

/-- Scalar acceptance means infinity with no unused inverse witnesses. -/
theorem replayDone_eq_true_iff {n a b q : Nat} {Q : Point}
    {inverses : List Nat} :
    replayDone n a b q Q inverses = true ↔
      replay n a b q Q inverses = some (.infinity, []) := by
  unfold replayDone
  cases h : replay n a b q Q inverses with
  | none => simp
  | some pair =>
    rcases pair with ⟨P, ws⟩
    cases P <;> cases ws <;> simp

/-- The next binary digit extends the truncated scalar by its positional value. -/
theorem bit_mod_succ (q k : Nat) :
    q % 2 ^ (k + 1) =
      q % 2 ^ k + (q.testBit k).toNat * 2 ^ k := by
  rw [Nat.mod_pow_succ, Nat.toNat_testBit, Nat.mul_comm]




open WeierstrassCurve

/-- The short Weierstrass curve supplied by an ECPP step, reduced modulo `p`. -/
def shortCurve (p a b : ℕ) : WeierstrassCurve (ZMod p) :=
  ⟨0, 0, 0, a, b⟩

/-- The checker's short curve has zero coefficients `a₁`, `a₂` and `a₃`. -/
instance shortCurveIsShortNF (p a b : ℕ) : (shortCurve p a b).IsShortNF :=
  ⟨rfl, rfl, rfl⟩

/-- The checker coprimality guard excludes characteristics two and three. -/
theorem prime_divisor_gt_three {p n : ℕ} (prime : p.Prime) (hp : p ∣ n)
    (hmod : n % 6 = 1 ∨ n % 6 = 5) : 3 < p := by
  have hp2 := prime.two_le
  by_contra h
  have hsmall : p = 2 ∨ p = 3 := by omega
  rcases hsmall with rfl | rfl
  · obtain ⟨k, rfl⟩ := hp
    rcases hmod with hmod | hmod <;> omega
  · obtain ⟨k, rfl⟩ := hp
    rcases hmod with hmod | hmod <;> omega

/-- Reduction modulo a multiple of `p` preserves the residue in `ZMod p`. -/
theorem cast_mod {p n : ℕ} (hp : p ∣ n) (t : ℕ) :
    ((t % n : ℕ) : ZMod p) = t := by
  exact (ZMod.natCast_eq_natCast_iff _ _ p).mpr
    ((Nat.mod_modEq t n).of_dvd hp)

/-- The checker's natural modular subtraction is field subtraction after
reduction at any prime divisor. -/
theorem cast_modSub {p n : ℕ} (hp : p ∣ n) (hn : 0 < n) (a b : ℕ) :
    ((modSub n a b : ℕ) : ZMod p) = (a : ZMod p) - b := by
  have hle : b % n ≤ a % n + n := by
    have hb := Nat.mod_lt b hn
    omega
  simp only [modSub, cast_mod hp, Nat.cast_sub hle, Nat.cast_add]
  rw [(ZMod.natCast_eq_zero_iff n p).mpr hp]
  ring

/-- A consumed inverse witness is an actual inverse in every prime residue field. -/
theorem inverse_witness {p n d u : ℕ} [Fact p.Prime] (hp : p ∣ n)
    (h : d * u % n = 1) : (u : ZMod p) = (d : ZMod p)⁻¹ := by
  have hdu := congrArg (fun t : ℕ => (t : ZMod p)) h
  simp only [cast_mod hp, Nat.cast_mul, Nat.cast_one] at hdu
  exact eq_inv_of_mul_eq_one_left (by simpa only [mul_comm] using hdu)

/-- The coordinates produced by a checked division branch are the field
secant or tangent formulas over every prime divisor. -/
theorem addWithInverse_reduced {p n x₁ y₁ x₂ d v : ℕ} [Fact p.Prime]
    {ws rest : List ℕ} {R : Point} (hp : p ∣ n) (hn : 0 < n)
    (h : addWithInverse n x₁ y₁ x₂ d v ws = some (R, rest)) :
    ∃ X Y : ℕ, R = .affine X Y ∧
      (X : ZMod p) = ((v : ZMod p) / d) ^ 2 - x₁ - x₂ ∧
      (Y : ZMod p) = ((v : ZMod p) / d) * ((x₁ : ZMod p) - X) - y₁ := by
  obtain ⟨u, _, _, hdu, rfl⟩ := addWithInverse_spec h
  let s := v * u % n
  let X := modSub n (modSub n (s * s % n) x₁) x₂
  let Y := modSub n (s * (modSub n x₁ X) % n) y₁
  have hs : (s : ZMod p) = (v : ZMod p) / d := by
    dsimp [s]
    rw [cast_mod hp, Nat.cast_mul, inverse_witness hp hdu, div_eq_mul_inv]
  refine ⟨X, Y, rfl, ?_, ?_⟩
  · dsimp [X]
    rw [cast_modSub hp hn, cast_modSub hp hn, cast_mod hp, Nat.cast_mul, hs]
    ring
  · dsimp [Y]
    rw [cast_modSub hp hn, cast_mod hp, Nat.cast_mul, cast_modSub hp hn, hs]

/-- A checked raw point lies on the reduced short curve. -/
theorem onCurve_reduced {p n a b x y : ℕ} (hp : p ∣ n)
    (h : onCurve n a b x y = true) :
    (shortCurve p a b).toAffine.Equation (x : ZMod p) (y : ZMod p) := by
  have heq : (y * y) % n = (x * x * x + a * x + b) % n := by
    simpa only [onCurve, beq_iff_eq] using h
  have heq' := congrArg (fun t : ℕ => (t : ZMod p)) heq
  simp only [cast_mod hp, Nat.cast_mul, Nat.cast_add] at heq'
  rw [WeierstrassCurve.Affine.equation_iff]
  dsimp [shortCurve]
  simp only [zero_mul, add_zero]
  calc
    (y : ZMod p) ^ 2 = y * y := by ring
    _ = x * x * x + (a : ZMod p) * x + b := heq'
    _ = x ^ 3 + (a : ZMod p) * x + b := by ring

/-- The checked discriminant inverse makes the reduced short curve nonsingular. -/
theorem shortCurve_elliptic {p n a b inv : ℕ} (prime : p.Prime)
    (hp3 : 3 < p) (hp : p ∣ n)
    (h : ((4 * a * a * a + 27 * b * b) * inv) % n = 1) :
    (shortCurve p a b).toAffine.IsElliptic := by
  letI : Fact p.Prime := ⟨prime⟩
  have hcast := congrArg (fun t : ℕ => (t : ZMod p)) h
  simp only [cast_mod hp, Nat.cast_mul, Nat.cast_add, Nat.cast_one] at hcast
  have hfactor : (4 * (a : ZMod p) ^ 3 + 27 * (b : ZMod p) ^ 2) * inv = 1 := by
    calc
      _ = (4 * (a : ZMod p) * a * a + 27 * (b : ZMod p) * b) * inv := by ring
      _ = 1 := hcast
  have hD : (4 * (a : ZMod p) ^ 3 + 27 * (b : ZMod p) ^ 2) ≠ 0 := by
    intro hz
    have hzero : (0 : ZMod p) = 1 := by simpa only [hz, zero_mul] using hfactor
    exact zero_ne_one hzero
  have h16 : (16 : ZMod p) ≠ 0 := by
    intro hz
    have hdiv : p ∣ 16 := (ZMod.natCast_eq_zero_iff 16 p).mp hz
    have hpow : p ∣ 2 ^ 4 := by simpa using hdiv
    have h2 : p ∣ 2 := prime.dvd_of_dvd_pow hpow
    have : p ≤ 2 := Nat.le_of_dvd (by omega) h2
    omega
  apply (WeierstrassCurve.isElliptic_iff (shortCurve p a b)).2
  rw [WeierstrassCurve.Δ_of_isShortNF]
  dsimp [shortCurve]
  have hne : (-16 * (4 * (a : ZMod p) ^ 3 + 27 * (b : ZMod p) ^ 2)) ≠ 0 :=
    mul_ne_zero (neg_ne_zero.mpr h16) hD
  exact isUnit_iff_ne_zero.mpr hne

/-- A raw point represents an actual nonsingular affine point after reducing
its coordinates into a prime field. -/
def Point.Rep (p a b : ℕ) (raw : Point)
    (P : (shortCurve p a b).toAffine.Point) : Prop :=
  match raw with
  | .infinity => P = 0
  | .affine x y =>
      ∃ h : (shortCurve p a b).toAffine.Nonsingular (x : ZMod p) (y : ZMod p),
        P = .some _ _ h

/-- The checked starting point represents a nonidentity group element over
every prime divisor of the candidate. -/
theorem startingPoint_rep {p n a b x y inv : ℕ} (prime : p.Prime)
    (hp3 : 3 < p) (hp : p ∣ n)
    (hdisc : ((4 * a * a * a + 27 * b * b) * inv) % n = 1)
    (hcurve : onCurve n a b x y = true) :
    ∃ P : (shortCurve p a b).toAffine.Point,
      (Point.affine x y).Rep p a b P ∧ P ≠ 0 := by
  letI : Fact p.Prime := ⟨prime⟩
  letI : (shortCurve p a b).toAffine.IsElliptic :=
    shortCurve_elliptic prime hp3 hp hdisc
  have heq := onCurve_reduced hp hcurve
  have hnon : (shortCurve p a b).toAffine.Nonsingular (x : ZMod p) (y : ZMod p) :=
    (WeierstrassCurve.Affine.equation_iff_nonsingular).mp heq
  refine ⟨.some _ _ hnon, ⟨hnon, rfl⟩, ?_⟩
  exact WeierstrassCurve.Affine.Point.some_ne_zero hnon

/-- The witness quotient in the distinct-abscissa branch is Mathlib's
secant slope. -/
theorem secant_slope {p n a b x₁ y₁ x₂ y₂ : ℕ} [Fact p.Prime]
    (hp : p ∣ n) (hn : 0 < n) (hne : (x₁ : ZMod p) ≠ x₂) :
    (shortCurve p a b).toAffine.slope x₁ x₂ y₁ y₂ =
      ((modSub n y₂ y₁ : ℕ) : ZMod p) /
        ((modSub n x₂ x₁ : ℕ) : ZMod p) := by
  rw [WeierstrassCurve.Affine.slope, if_neg hne,
    cast_modSub hp hn, cast_modSub hp hn]
  have hy : (y₁ : ZMod p) - y₂ = -((y₂ : ZMod p) - y₁) := by ring
  have hx : (x₁ : ZMod p) - x₂ = -((x₂ : ZMod p) - x₁) := by ring
  rw [hy, hx]
  simp only [div_neg, neg_div, neg_neg]

/-- The witness quotient in the equal-point branch is Mathlib's tangent
slope. The inverse witness excludes a vertical tangent in every field. -/
theorem tangent_slope {p n a b x y u : ℕ} [Fact p.Prime]
    (hp : p ∣ n)
    (hu : (2 * y % n) * u % n = 1) :
    (shortCurve p a b).toAffine.slope x x y y =
      (((3 * x * x + a) % n : ℕ) : ZMod p) /
        (((2 * y) % n : ℕ) : ZMod p) := by
  have hdu := congrArg (fun t : ℕ => (t : ZMod p)) hu
  simp only [cast_mod hp, Nat.cast_mul, Nat.cast_one] at hdu
  have h2y : (2 : ZMod p) * y ≠ 0 := by
    intro hz
    simp [hz] at hdu
  have hne : (y : ZMod p) ≠ (shortCurve p a b).toAffine.negY x y := by
    intro hy
    simp only [WeierstrassCurve.Affine.negY, shortCurve, zero_mul,
      sub_zero] at hy
    apply h2y
    have hsum : (y : ZMod p) + y = 0 := by
      nth_rw 1 [hy]
      exact neg_add_cancel _
    simpa only [two_mul] using hsum
  rw [WeierstrassCurve.Affine.slope, if_pos rfl, if_neg hne,
    cast_mod hp, cast_mod hp]
  simp only [WeierstrassCurve.Affine.negY, shortCurve, zero_mul,
    sub_zero, Nat.cast_add, Nat.cast_mul]
  congr 1 <;> ring

/-- If raw coordinates equal Mathlib's affine addition formulas, they
represent the actual group sum. -/
theorem formula_rep {p a b x₁ y₁ x₂ y₂ X Y : ℕ} [Fact p.Prime]
    (h₁ : (shortCurve p a b).toAffine.Nonsingular (x₁ : ZMod p) (y₁ : ZMod p))
    (h₂ : (shortCurve p a b).toAffine.Nonsingular (x₂ : ZMod p) (y₂ : ZMod p))
    (hxy : ¬((x₁ : ZMod p) = x₂ ∧
      (y₁ : ZMod p) = (shortCurve p a b).toAffine.negY x₂ y₂))
    (hx : (X : ZMod p) = (shortCurve p a b).toAffine.addX x₁ x₂
      ((shortCurve p a b).toAffine.slope x₁ x₂ y₁ y₂))
    (hy : (Y : ZMod p) = (shortCurve p a b).toAffine.addY x₁ x₂ y₁
      ((shortCurve p a b).toAffine.slope x₁ x₂ y₁ y₂)) :
    (Point.affine X Y).Rep p a b
      (.some _ _ h₁ + .some _ _ h₂) := by
  have hsum := (shortCurve p a b).toAffine.nonsingular_add h₁ h₂ hxy
  have hXY : (shortCurve p a b).toAffine.Nonsingular (X : ZMod p) (Y : ZMod p) := by
    rw [hx, hy]
    exact hsum
  refine ⟨hXY, ?_⟩
  rw [WeierstrassCurve.Affine.Point.add_some hxy]
  simp only [← hx, ← hy]

/-- A checked secant branch is the actual affine group sum in every prime
residue field. -/
theorem secant_rep {p n a b x₁ y₁ x₂ y₂ : ℕ} [Fact p.Prime]
    {ws rest : List ℕ} {R : Point} (hp : p ∣ n) (hn : 0 < n)
    (h₁ : (shortCurve p a b).toAffine.Nonsingular (x₁ : ZMod p) (y₁ : ZMod p))
    (h₂ : (shortCurve p a b).toAffine.Nonsingular (x₂ : ZMod p) (y₂ : ZMod p))
    (h : addWithInverse n x₁ y₁ x₂ (modSub n x₂ x₁)
      (modSub n y₂ y₁) ws = some (R, rest)) :
    R.Rep p a b (.some _ _ h₁ + .some _ _ h₂) := by
  obtain ⟨u, _, _, hdu, _⟩ := addWithInverse_spec h
  have hduF := congrArg (fun t : ℕ => (t : ZMod p)) hdu
  simp only [cast_mod hp, Nat.cast_mul, Nat.cast_one,
    cast_modSub hp hn] at hduF
  have hneq : (x₁ : ZMod p) ≠ x₂ := by
    intro heq
    have hz : (x₂ : ZMod p) - x₁ = 0 := sub_eq_zero.mpr heq.symm
    rw [hz] at hduF
    simp at hduF
  obtain ⟨X, Y, rfl, hx, hy⟩ := addWithInverse_reduced hp hn h
  have hslope := secant_slope (a := a) (b := b)
    (x₁ := x₁) (y₁ := y₁) (x₂ := x₂) (y₂ := y₂) hp hn hneq
  have hxF : (X : ZMod p) = (shortCurve p a b).toAffine.addX x₁ x₂
      ((shortCurve p a b).toAffine.slope x₁ x₂ y₁ y₂) := by
    rw [hslope]
    simpa only [WeierstrassCurve.Affine.addX, shortCurve,
      zero_mul, add_zero, zero_sub, sub_zero] using hx
  have hyF : (Y : ZMod p) = (shortCurve p a b).toAffine.addY x₁ x₂ y₁
      ((shortCurve p a b).toAffine.slope x₁ x₂ y₁ y₂) := by
    rw [hslope]
    simp only [WeierstrassCurve.Affine.addY,
      WeierstrassCurve.Affine.negAddY, WeierstrassCurve.Affine.negY]
    have hxF' := hxF
    rw [hslope] at hxF'
    rw [← hxF']
    dsimp [shortCurve]
    simp only [zero_mul, sub_zero]
    ring_nf at hy ⊢
    exact hy
  exact formula_rep h₁ h₂ (fun hxy => hneq hxy.1) hxF hyF

/-- A checked tangent branch is the actual affine group sum in every prime
residue field. -/
theorem tangent_rep {p n a b x y : ℕ} [Fact p.Prime]
    {ws rest : List ℕ} {R : Point} (hp : p ∣ n) (hn : 0 < n)
    (hpoint : (shortCurve p a b).toAffine.Nonsingular (x : ZMod p) (y : ZMod p))
    (h : addWithInverse n x y x (2 * y % n)
      ((3 * x * x + a) % n) ws = some (R, rest)) :
    R.Rep p a b (.some _ _ hpoint + .some _ _ hpoint) := by
  obtain ⟨u, _, _, hdu, _⟩ := addWithInverse_spec h
  have hduF := congrArg (fun t : ℕ => (t : ZMod p)) hdu
  simp only [cast_mod hp, Nat.cast_mul, Nat.cast_one] at hduF
  have hne : (y : ZMod p) ≠ (shortCurve p a b).toAffine.negY x y := by
    intro heq
    simp only [WeierstrassCurve.Affine.negY, shortCurve, zero_mul,
      sub_zero] at heq
    have hz : (2 : ZMod p) * y = 0 := by
      have hsum : (y : ZMod p) + y = 0 := by
        nth_rw 1 [heq]
        exact neg_add_cancel _
      simpa only [two_mul] using hsum
    norm_num only [Nat.cast_ofNat] at hduF
    rw [hz] at hduF
    simp at hduF
  obtain ⟨X, Y, rfl, hx, hy⟩ := addWithInverse_reduced hp hn h
  have hslope := tangent_slope (a := a) (b := b) (x := x) (y := y) hp hdu
  have hxF : (X : ZMod p) = (shortCurve p a b).toAffine.addX x x
      ((shortCurve p a b).toAffine.slope x x y y) := by
    rw [hslope]
    simpa only [WeierstrassCurve.Affine.addX, shortCurve,
      zero_mul, add_zero, zero_sub, sub_zero] using hx
  have hyF : (Y : ZMod p) = (shortCurve p a b).toAffine.addY x x y
      ((shortCurve p a b).toAffine.slope x x y y) := by
    rw [hslope]
    simp only [WeierstrassCurve.Affine.addY,
      WeierstrassCurve.Affine.negAddY, WeierstrassCurve.Affine.negY]
    have hxF' := hxF
    rw [hslope] at hxF'
    rw [← hxF']
    dsimp [shortCurve]
    simp only [zero_mul, sub_zero]
    ring_nf at hy ⊢
    exact hy
  exact formula_rep hpoint hpoint (fun hxy => hne hxy.2) hxF hyF

/-- Every accepted raw addition agrees with Mathlib's group law after
reduction to a prime divisor. -/
theorem add_rep {p n a b : ℕ} [Fact p.Prime] (hp : p ∣ n) (hn : 0 < n)
    {P Q R : Point} {U V : (shortCurve p a b).toAffine.Point}
    {ws rest : List ℕ} (hP : P.Rep p a b U) (hQ : Q.Rep p a b V)
    (h : add? n a P Q ws = some (R, rest)) :
    R.Rep p a b (U + V) := by
  cases P with
  | infinity =>
    simp only [Point.Rep] at hP
    simp only [add?] at h
    cases h
    simpa [hP] using hQ
  | affine x₁ y₁ =>
    cases Q with
    | infinity =>
      simp only [Point.Rep] at hQ
      simp only [add?] at h
      cases h
      simpa [hQ] using hP
    | affine x₂ y₂ =>
      obtain ⟨h₁, rfl⟩ := hP
      obtain ⟨h₂, rfl⟩ := hQ
      by_cases hx : x₁ = x₂
      · subst x₂
        by_cases hzero : (y₁ + y₂) % n = 0
        · have hfield := congrArg (fun t : ℕ => (t : ZMod p)) hzero
          simp only [cast_mod hp, Nat.cast_add, Nat.cast_zero] at hfield
          have hy : (y₁ : ZMod p) =
              (shortCurve p a b).toAffine.negY x₁ y₂ := by
            simp only [WeierstrassCurve.Affine.negY, shortCurve,
              zero_mul, sub_zero]
            exact eq_neg_of_add_eq_zero_left hfield
          have hgroup := WeierstrassCurve.Affine.Point.add_of_Y_eq
            (h₁ := h₁) (h₂ := h₂) rfl hy
          simp [add?, hzero] at h
          rcases h with ⟨rfl, rfl⟩
          simp [Point.Rep, hgroup]
        · by_cases hy : y₁ = y₂
          · subst y₂
            have h' : addWithInverse n x₁ y₁ x₁ (2 * y₁ % n)
                ((3 * x₁ * x₁ + a) % n) ws = some (R, rest) := by
              simpa [add?, hzero] using h
            exact tangent_rep hp hn h₁ h'
          · simp [add?, hzero, hy] at h
      · have h' : addWithInverse n x₁ y₁ x₂ (modSub n x₂ x₁)
            (modSub n y₂ y₁) ws = some (R, rest) := by
          simpa [add?, hx] using h
        exact secant_rep hp hn h₁ h₂ h'




open WeierstrassCurve

/-- Over a finite ring, the nonsingular affine points and infinity form a
finite type, via Mathlib's nonsingular-point equivalence. -/
noncomputable instance pointFintype {F : Type*} [CommRing F] [Fintype F]
    (W : WeierstrassCurve.Affine F) : Fintype W.Point := by
  classical
  letI : Fintype (WithZero {xy : F × F // W.Nonsingular xy.fst xy.snd}) :=
    Fintype.ofEquiv
      (Option {xy : F × F // W.Nonsingular xy.fst xy.snd}) (Equiv.refl _)
  exact Fintype.ofEquiv
    (WithZero {xy : F × F // W.Nonsingular xy.fst xy.snd})
    (W.nonsingularPointEquiv).symm




/-- A nonzero point annihilated by a prime has that order, which divides the
cardinality of its finite group. -/
theorem prime_order_dvd_card {G : Type*} [AddGroup G] [Fintype G]
    {q : ℕ} (hq : q.Prime) {Q : G} (hne : Q ≠ 0) (hzero : q • Q = 0) :
    q ∣ Fintype.card G := by
  letI : Fact q.Prime := ⟨hq⟩
  have hord : addOrderOf Q = q := addOrderOf_eq_prime hzero hne
  rw [← hord]
  exact addOrderOf_dvd_card

/-- A prime annihilating a nonzero point is at most the finite group order. -/
theorem prime_order_le_card {G : Type*} [AddGroup G] [Fintype G]
    {q : ℕ} (hq : q.Prime) {Q : G} (hne : Q ≠ 0) (hzero : q • Q = 0) :
    q ≤ Fintype.card G := by
  exact Nat.le_of_dvd Fintype.card_pos (prime_order_dvd_card hq hne hzero)




/-- The structurally recursive raw replay computes the canonical binary
prefix of the scalar in the actual elliptic-curve group. -/
theorem replayBits_rep {p n a b q : ℕ} [Fact p.Prime] (hp : p ∣ n) (hn : 0 < n)
    (Q : Point) (V : (shortCurve p a b).toAffine.Point)
    (hQ : Q.Rep p a b V) :
    ∀ (k : ℕ) {R S : Point} {ws rest : List ℕ}
      (U : (shortCurve p a b).toAffine.Point),
      R.Rep p a b U → replayBits n a b q Q k R ws = some (S, rest) →
      S.Rep p a b ((2 ^ k) • U + (q % 2 ^ k) • V)
  | 0, R, S, ws, rest, U, hR, h => by
      simp only [replayBits, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      simpa [Nat.mod_one] using hR
  | k + 1, R, S, ws, rest, U, hR, h => by
      cases hD : checkedAdd? n a b R R ws with
      | none => simp [replayBits, hD] at h
      | some pair =>
        rcases pair with ⟨D, ws₁⟩
        have hDrep := add_rep hp hn hR hR (checkedAdd_facts hD).1
        cases hbit : q.testBit k with
        | false =>
          have hrec : replayBits n a b q Q k D ws₁ = some (S, rest) := by
            simpa [replayBits, hD, hbit] using h
          have hrecRep := replayBits_rep hp hn Q V hQ k (U + U) hDrep hrec
          have hscalar : (2 ^ k) • (U + U) + (q % 2 ^ k) • V =
              (2 ^ (k + 1)) • U + (q % 2 ^ (k + 1)) • V := by
            rw [bit_mod_succ]
            simp [hbit, pow_succ, mul_nsmul, nsmul_add, two_nsmul]
          rw [← hscalar]
          exact hrecRep
        | true =>
          cases hT : checkedAdd? n a b D Q ws₁ with
          | none => simp [replayBits, hD, hbit, hT] at h
          | some pair =>
            rcases pair with ⟨T, ws₂⟩
            have hrec : replayBits n a b q Q k T ws₂ = some (S, rest) := by
              simpa [replayBits, hD, hbit, hT] using h
            have hTrep := add_rep hp hn hDrep hQ (checkedAdd_facts hT).1
            have hrecRep := replayBits_rep hp hn Q V hQ k
              ((U + U) + V) hTrep hrec
            have hscalar : (2 ^ k) • ((U + U) + V) + (q % 2 ^ k) • V =
                (2 ^ (k + 1)) • U + (q % 2 ^ (k + 1)) • V := by
              rw [bit_mod_succ]
              simp [hbit, pow_succ, mul_nsmul, nsmul_add, add_nsmul, two_nsmul]
              abel
            rw [← hscalar]
            exact hrecRep

/-- If the complete replay returns infinity, its field point is annihilated
by the child subject. -/
theorem replay_zero {p n a b q : ℕ} [Fact p.Prime] (hp : p ∣ n) (hn : 0 < n)
    (Q : Point) (V : (shortCurve p a b).toAffine.Point)
    (hQ : Q.Rep p a b V) {ws rest : List ℕ}
    (h : replay n a b q Q ws = some (.infinity, rest)) : q • V = 0 := by
  have hrep := replayBits_rep hp hn Q V hQ ((q.log2 + 1))
    (R := .infinity) (S := .infinity) (ws := ws) (rest := rest)
    0 (by rfl) h
  change (2 ^ (q.log2 + 1)) • (0 : (shortCurve p a b).toAffine.Point) +
    (q % 2 ^ (q.log2 + 1)) • V = 0 at hrep
  simpa [Nat.mod_eq_of_lt (Nat.lt_log2_self (n := q))] using hrep

/-- Arithmetic on numerator-denominator pairs for generating candidate inverses in bulk. -/
abbrev Fr := ℕ × ℕ

def frMul (n : ℕ) (x y : Fr) : Fr := (x.1*y.1%n, x.2*y.2%n)
def frSub (n : ℕ) (x y : Fr) : Fr := (modSub n (x.1*y.2) (y.1*x.2), x.2*y.2%n)
def frAdd (n : ℕ) (x y : Fr) : Fr := ((x.1*y.2+y.1*x.2)%n, x.2*y.2%n)
def frDiv (n : ℕ) (x y : Fr) : Fr := (x.1*y.2%n, x.2*y.1%n)
abbrev RP := Option (Fr × Fr)
abbrev Batch := ℕ × List (ℕ × ℕ × ℕ)

/-- Each prospective affine denominator contributes a numerator and denominator to the batch. -/
def frPointAdd (n a : ℕ) (P Q : RP) (st : Batch) : RP × Batch :=
  match P, Q with
  | none, _ => (Q, st)
  | _, none => (P, st)
  | some (x,y), some (z,w) =>
    let dx := frSub n z x
    let tangent := Nat.beq dx.1 0
    bif tangent && Nat.beq (frAdd n y w).1 0 then (none, st)
    else
      let d := bif tangent then frMul n (2,1) y else dx
      let v := bif tangent then frAdd n (frMul n (3,1) (frMul n x x)) (a,1) else frSub n w y
      let k := frDiv n v d
      let x' := frSub n (frSub n (frMul n k k) x) z
      let y' := frSub n (frMul n k (frSub n x x')) y
      (some (x',y'), (st.1*d.1%n,(d.2,d.1,st.1)::st.2))

def frLoop (n a q : ℕ) (Q : RP) : ℕ → RP → Batch → Batch
  | 0, _, st => st
  | k+1, P, st =>
    let (D, st) := frPointAdd n a P P st
    let (S, st) := bif q.testBit k then frPointAdd n a D Q st else (D,st)
    frLoop n a q Q k S st

def batchFinish (n : ℕ) (ws : List (ℕ × ℕ × ℕ)) (v : ℕ) (acc : List ℕ) : List ℕ :=
  match ws with
  | [] => acc
  | (u,d,k)::tail => batchFinish n tail (v*d%n) ((u*v%n*k%n)::acc)

def autoTrace (n a x y q : ℕ) : List ℕ :=
  let st := frLoop n a q (some ((x,1),(y,1))) (q.log2+1) none (1,[])
  batchFinish n st.2 (invCandidate n st.1) []
theorem card_short_le (p a b : ℕ) [Fact p.Prime] :
    Fintype.card (shortCurve p a b).toAffine.Point ≤ 2 * p + 1 := by
  classical
  let f : (shortCurve p a b).toAffine.Point → Option (ZMod p × Bool)
    | .zero => none
    | .some x y _ => some (x, decide (y.val ≤ (-y).val))
  have fi : Function.Injective f := by
    intro P Q h
    cases P with
    | zero => cases Q <;> simp_all [f]
    | some x y hy =>
      cases Q with
      | zero => simp [f] at h
      | some z w hw =>
        have hp := Option.some.inj h
        have hx : x = z := congrArg Prod.fst hp
        subst z
        have hsign : (y.val ≤ (-y).val) ↔ (w.val ≤ (-w).val) := by
          exact decide_eq_decide.mp (congrArg Prod.snd hp)
        have e1 := (WeierstrassCurve.Affine.equation_iff ..).mp hy.1
        have e2 := (WeierstrassCurve.Affine.equation_iff ..).mp hw.1
        simp [shortCurve] at e1 e2
        have hysq : y ^ 2 = w ^ 2 := e1.trans e2.symm
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp hysq with hsame | hneg
        · subst w; rfl
        · subst y
          simp only [neg_neg] at hsign
          have hwv : (-w).val = w.val := by omega
          have hw' := ZMod.val_injective p hwv
          simp only [hw']
  have bound := Fintype.card_le_of_injective f fi
  simpa [Fintype.card_option, Fintype.card_prod, ZMod.card, Nat.mul_comm] using bound

def checkRough (n a b x y u q : ℕ) (ws : List ℕ) : Bool :=
  3 < n && (n % 6 == 1 || n % 6 == 5) &&
  onCurve n a b x y && (4*a*a*a+27*b*b)*u % n == 1 &&
  2*Nat.sqrt n + 1 < q && replayDone n a b q (.affine x y) ws

theorem rough_sound {n a b x y u q : ℕ} {ws : List ℕ}
    (hq : q.Prime) (h : checkRough n a b x y u q ws = true) : n.Prime := by
  simp only [checkRough, Bool.and_eq_true, Bool.or_eq_true,
    decide_eq_true_iff, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨hn, hm⟩, hc⟩, hd⟩, hsize⟩, hr⟩ := h
  by_contra hnp
  let p := Nat.minFac n
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hdvd : p ∣ n := Nat.minFac_dvd n
  letI : Fact p.Prime := ⟨hp⟩
  have hsmall : p ≤ Nat.sqrt n := Nat.le_sqrt'.mpr (Nat.minFac_sq_le_self (by omega) hnp)
  have h3 := prime_divisor_gt_three hp hdvd hm
  obtain ⟨P, hP, hP0⟩ := startingPoint_rep hp h3 hdvd hd hc
  have hzero : q • P = 0 :=
    replay_zero hdvd (by omega) _ P hP (replayDone_eq_true_iff.mp hr)
  have hl := prime_order_le_card hq hP0 hzero
  have hu := card_short_le p a b
  omega

/-- Recover the constant coefficient from the point and verify a complete step. -/
def compactCheck (n a x y q : ℕ) : Bool :=
  let b := modSub n (y*y) (x*x*x+a*x)
  let d := (4*a*a*a+27*b*b) % n
  checkRough n a b x y (invCandidate n d) q (autoTrace n a x y q)

theorem compact_sound (n a x y q : ℕ) (hq : q.Prime)
    (h : compactCheck n a x y q = true) : n.Prime :=
  rough_sound hq h

end Hex.ECPP

namespace A231577Certificate

def pmf : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, a, e, m => a ^ e % m
  | f + 1, a, e, m =>
    if e = 0 then 1 % m
    else if e % 2 = 0 then pmf f (a * a % m) (e / 2) m
    else a * pmf f (a * a % m) (e / 2) m % m

theorem pmf_eq (f a e m : ℕ) : pmf f a e m = a ^ e % m := by
  induction f generalizing a e with
  | zero => rfl
  | succ f ih =>
    simp only [pmf]
    split_ifs with h0 h2
    · subst h0; simp
    · rw [ih, ← Nat.pow_mod, ← pow_two, ← pow_mul]
      congr 2; omega
    · rw [ih, Nat.mul_mod, Nat.mod_mod, ← Nat.pow_mod, ← Nat.mul_mod, ← pow_two, ← pow_mul,
        ← pow_succ']
      congr 2; omega

/-- The computable part of a Lucas (Pratt) certificate. -/
def chk (p a : ℕ) (L : List (ℕ × ℕ)) : Bool :=
  (L.map (fun qk => qk.1 ^ qk.2)).prod == p - 1 && pmf (p.log2 + 2) a (p - 1) p == 1 &&
    L.all (fun qk => pmf (p.log2 + 2) a ((p - 1) / qk.1) p != 1)

theorem pratt (p a : ℕ) (L : List (ℕ × ℕ)) (hc : chk p a L = true) (hp : 1 < p)
    (hL : ∀ qk ∈ L, qk.1.Prime) : p.Prime := by
  simp only [chk, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, bne_iff_ne, ne_eq,
    pmf_eq] at hc
  obtain ⟨⟨hprod, hpow⟩, hall⟩ := hc
  have h1 : (1 : ℕ) % p = 1 := Nat.mod_eq_of_lt hp
  apply lucas_primality p (a : ZMod p)
  · rw [← Nat.cast_pow, ← ZMod.natCast_mod, hpow, Nat.cast_one]
  · intro q hq hdvd heq
    rw [← hprod] at hdvd
    obtain ⟨r, hr, hqr⟩ := (Prime.dvd_prod_iff hq.prime).mp hdvd
    obtain ⟨qk, hqk, rfl⟩ := List.mem_map.mp hr
    have hq' : q = qk.1 := (Nat.prime_dvd_prime_iff_eq hq (hL qk hqk)).mp (hq.dvd_of_dvd_pow hqr)
    subst hq'
    apply hall qk hqk
    have h2 := (ZMod.natCast_eq_natCast_iff' (a ^ ((p - 1) / qk.1)) 1 p).mp
      (by rw [Nat.cast_pow, Nat.cast_one]; exact heq)
    rw [h1] at h2
    exact h2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def trial (n : Nat) := decide (2 ≤ n) &&
  (List.range (n.sqrt - 1)).all (fun j => n % (j + 2) != 0)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem trial_spec (n : Nat) : trial n = true ↔ n.Prime := by
  rw [Nat.prime_def_le_sqrt]
  simp only [trial, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    bne_iff_ne, ne_eq]
  constructor
  · rintro ⟨hn, h⟩
    refine ⟨hn,fun m hm hb hd => ?_⟩
    have hm' := h (m-2) (by omega)
    rw [Nat.sub_add_cancel hm] at hm'
    exact hm' (Nat.mod_eq_zero_of_dvd hd)
  · rintro ⟨hn, h⟩
    exact ⟨hn, fun j hj he => h (j+2) (by omega) (by omega) (Nat.dvd_of_mod_eq_zero he)⟩


private inductive Cert where
  | leaf (p : Nat)
  | node (p a : Nat) (factors : List (Cert × Nat))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def Cert.value : Cert → Nat
  | .leaf p => p
  | .node p _ _ => p

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def certOK : Nat → Cert → Bool
  | 0, _ => false
  | _+1, .leaf p => trial p
  | f+1, .node p a cs =>
    decide (1 < p) && chk p a (cs.map fun z => (z.1.value,z.2)) &&
      cs.all (fun z => certOK f z.1)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert_sound {f : Nat} {c : Cert} (h : certOK f c = true) : c.value.Prime := by
  induction f generalizing c with
  | zero => simp [certOK] at h
  | succ f ih =>
    cases c with
    | leaf p => exact (trial_spec p).mp h
    | node p a cs =>
      simp only [certOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
      apply pratt p a _ h.1.2 h.1.1
      intro q hq
      obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hq
      exact ih (h.2 z hz)

private inductive Row where
  | except
  | plain (x : Nat)
  | large (x : Nat) (c : Cert)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def poly (n x : Nat) := 2^x + (n-x)*(n-x+1)/2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def smallMass : Nat := 0x165d0f09d97c66797b2ee65ba85697c957c147bb1ffb2587188c75fb2507c9d96b7212faec6f3b5816b681cea14faaac4250d4ba94fdca3ab18c11a087913d45b1793a881d539a45bad82c879279a62988fdf0be27104ce652a41fd626386decabdddee3e2a7ef2379b125b5d64ef16a3d05eb199440e45c6a12301b8e56dfb43d874c5099a53d9075e0cfb98b448755fdd3427b0d90d90a8037cb4d926f6b9b90d065524519fd92e2183a6c705d9df2e36ba01891d8fe44f5708dc2cd6a3980df0e94c66d8322083966910eb1e60209b392c15f7ba03bc0598ad68ffb87407e932c73a8229c0e1523b129751f354eaadf780d5623c3ca69e356a0925b946a536a64cffb9ce71fb785af3334a844aee3f7c1306e21316fe962b354fafe86e39a5c9b27a4c811fd3fddfd6f703e16c73223c6b5e3f43aa3fd26cdc0534bf46aca1b6f8e659e457e66c37c5245034c69e509507d7168063fbf2cb3091ac90a7c74661ea8d9f49fd228d8dc88445f8aa6d4b505af713ace13c4cfdd0533fb005f13148b59700f13f570bdfe78e496e8caa03b53292ff8589c6d8670e28c420798854213615df32aba31783d10cd4e2054bd17f9a95c2ac4bbf65692abd5eb562a5a81694674e54f7b3dcd01bd3df1e1c54aa808a49ea0ee522cfb78f6b262f5c1b94302b6caf1f2b911be89b7d00da43a762844663b6547d9c9586e8ae79974eb4f79194c0c37dc94a4d6533fa27aaf0ae98b3e8bb5191845f9ea69f83c6216da552a78db869361b9fbb53ec11b7fe877f429d40a2c62f38f54464813fb861b5aa09e21103246eb505234329913dda252359d9f860fd58f58ea01e70acd5a6d173a763ca5a16c81d2c6e2e47f87a65b80c2729789dd259232b7d8bc971225092299d3b44ab98c69bae3e935c2492e1de0ddcf3f08d1dd14245f4db2d9e27e2184fa4df678cbcf56645d26a1a53d6760ce15d7b02a6c43b1019d2b2baff58d63b4d80716ae9224f2b209aace10f67b1d050c42cbbb3444934238e2d8abcdcaa20bf37598cb77b87f4b000064c8798d18e4b6d5c631ca8e6577723e89092d195c446efbf6399aee2a24cfc836fde8422c45549eb9edb8eeec75fabbf5321c69aec8cf157a8a7609665d82dc7b9c862ff27550e8108385eeb31d4028a3cf05f78d451b4f4b84039fba30b15604bf47191e31bd9263ad1de73f8317c8d6e4ccf3708ad11038b2000018bdc00bd2743113a3f4477e80024b3c3042b564d72fc229ae5ff9afb0abc21e14584e625002bad5a4d2240fe3393fd23556a0eb55a87763ac93217c0c54bac7f9830fc35551eebf5aa2dbbe59fa1b8b56bda24a5af2f833baa0a7aff6fe1e93a2e267e1d290bf13301e71987c5a058cdc1dacb090b37f11220904a0203d872850c2864bc76404367a0134c65cd4ee53d090bda07df56e53e928fb852610bdde1059001453030939011a0cc990bacf7d24a71b331add2dbeec79fe9e39860692f406911a603295ee5699ace033eb4112adf0f7ec0e12ac87b17650a2f1b2384e2b292d58b5fb62951120de94174246c12d034c463a5a2da21a7f41043147d8361586c5b08b33087be85f7085c68ee17b3728c2946948508a9055d566bcfab9acec606891e28d68e6e3f6269e1347d1e5fa660d21c20cd1c8e96c65cffc63d78b1a67ccb9e2f63690f88b1ac48965d1d7ef9c96db7d829b43b8e04095e28e7c107006fa8a2fb2c7b84ae4a864f03a279318dafc58806867f50bd3ae7537c089fbc3cc0534514c4e9be348d52f2e7bc9bf67e5dc0d0ecdd3c614bae0888b8217293b72aade393f5e137c657c2fb4976ee91b1bf4d3827ea3d7562bd0a85ed82e88278124685f305f0aed9f90f999acd9cffefc6da7cc643aea515116de8de467545b5116fe01e44a0aecdb582e5dda023f33a3835b2231d020b3c21a1122cf89b359eac400e895783b0fe5c33f6667b9131dfb85ca6d0dc4540d546c76e7e37bf51f2c85fcb5f93c8af2e9322604c17a39136e614bc77464c711fe8e2a2f6fa88403205db2f155a486a3367f122ea4df43acd655a21fc0e4de5b29d1017dfee50f60407836c7c4f4c5f14bfc995fedee2d9ba4381345ebce2ae48a12f3fc97fc15eb3ccafb783e6a3214b991d5ae424c153c1d3acd332e076662f674fba972bade5ebea38ffc891d071d71aa0b9859fc4041c7573f2322c5f01ffd7b6e455934a496a4ed2af7dd1c7d12598d611ecbf547bb3ccbbff855ab96c2ae1689ef2eadd67873df9d954732c2fee2110688f7360093c3c5696b78add14f5c53f7fdbb120648fc171df693ce99b3c73f19e9933849b44a087f6129db3d543aff1af9a0c98d2c6b709e8d6acfa969faed44c6da4c131c2315c5e22af10b981e33aa96f5c2dc68bf039fffa6eb1041bb11776d1a03a61d998cd09c206859a0b445c2147a26f0358e152b2e9bb1ea3abb23a8480fbb6b1d1fc61dd1c2f52f4d2cecfc77d6c223ff6fec633cca06ed7b9fb9e3d15c4a6e50de710bb8a0319a57d98cb50c39684dad86ecbcefd71272473d806c9a400606822bd0167e455d29261275e8d9b576c1ad42c794d5b37b43b97b32bd3a5324cf5652f3f63fa8edaa7e182a8e0079621ffaffadfadfcf08b76476e4e1586f1993e56c7ac0e6203b1a496f0443726b73552ba0a6992bb05935b709cf493d824d5b23f3e90958000b5cfbe8c2b0ed99141134c53ac39783ed4d2139d0c293660102cf12858df3048f68a195cfa4768037d35fce14a2276036affd696da4d0c363cdb1d3aa8bbecc8d90fb51211f5af8667781a1d4ed0c828e3a44220a15ff16dd9703fb3ad6323f3258caafc9796914d80d8d020c535a1fb43fe847a070c6dd88bc25948221236950bb6770704c9e59121c33e6ce41c5da2a2a8eff3e5ffbc3048cae5eff1f11ab45313cf5d804030facb57624059df36c304b06fd72681ec0f1d7415ee84d78787184262cdc237ca8f49534c0bf036f29e6a3881a121dd0c140b16468e51f50fa1b8fce7812f22f94805b040f25c8482dc95fb92a43e01cfba80ac49668f9aee2414d27c1676a05a7067f1dd4d114e1b25b1dcd1e05cd968d3147731ab48dd351c9008897cd72ba506cc2789c259109ed951202f1dd490982099b954079c1f35332d8af003a941dd01c1d8afb1adf49f5e78f9c74e38c52bf247cd9c825877bcb7031c97c73a2e7c31b681dc381ebaf022d7bffe9d466366199318e40f22105afdfc031d99f45e58193ee3f9885a7a54319fdb1c39cd2c386a78790066923c704cb6596afac5b8ecacdb9dccff5e8e37d97836a536ae04c6824ac30cde8a32aa589e913ef87a3f052bc9d7a11aca8e7a8e9b6a440044f6a4c2e43fbe2b552af8a16cc0a392b24207269f49a9e602ac4693cf8b869abeaccc1577e85fc6a034710ed55de172f2fffe87042e92aebd720145bcc1f09b2145e043e6e3d1430e31020c40bb8bab7fc4e3d39ffb630d6acb110fc74a2343f00912e2c2d182e4f4f091ab26375971a7548966df7bca1da318ed9b22e1e5b52e7db7d9dd7efa53b90485df1a22e7323f612260b79069d007fa01a65fcd3e12b236812a2060bd328f2e131971212f181143a86e8cfbba000cf17ca3c39572629aaf4a87a0964703bb6827ba146220d28cf45e7f7dc2d77ad4ad6a9ba86be1d9b5feabcabf385f19a6f429c4e508134adbb4c895ddd65186bf368cf5932665dcf638c63e7d4cdfa1439d63f208c8a00c38b30c3ebcc9a2bf6eb9ab4e227e4931d652e215731f5f2400e615de0124d9915b9bd92f3eebfba3353130d5750c6797781efd5a870b051f89d3b62ad7b4c9623c7d54921f6d0ca74845816831353359f88a7b091a33a4ea6460cd369df986c40d37bc2a59ac2b045a349e4a6c664bdb5a55e90378ab20afbc97a54ef8c9555a3ee90b1e4ec8d18b5d535d773a80fa677760c7b1d38c01513de9b36339156a751a6bc12115f7f13fa4580d4cb5907fac59dea7cab27158409622d55e788c6bd0a1f1c1cbb69282f87d01959724f3b3ca524471f738aae755dc708abd8df14611377435839c1b4a0bdea93ef69d142563258e070c545f23ee04f3c854c1372a320de091c75acc3d5e5e233ce946b5765ac80fc1b741292ac0cde7a8052b8945bf8b1ebb26b21a92e27acbdce1f8c84000


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem smallMass_dvd_check :
    (List.range 16384).all (fun i => smallMass % (i + 1) == 0) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem smallMass_dvd {m : Nat} (hm : 1 ≤ m) (hb : m ≤ 16384) :
    m ∣ smallMass := by
  have h := List.all_eq_true.mp smallMass_dvd_check (m - 1) (List.mem_range.mpr (by omega))
  rw [Nat.sub_add_cancel hm, beq_iff_eq] at h
  exact Nat.dvd_of_mod_eq_zero h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def fastSmall (p : Nat) : Bool :=
  decide (2 ≤ p ∧ p.sqrt ≤ 16384) && p.gcd smallMass == 1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem fastSmall_sound {p : Nat} (h : fastSmall p = true) : p.Prime := by
  simp only [fastSmall, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  refine Nat.prime_def_le_sqrt.mpr ⟨h.1.1, ?_⟩
  intro m hm hb hd
  have hd1 : m ∣ 1 := h.2 ▸ Nat.dvd_gcd hd (smallMass_dvd (by omega) (le_trans hb h.1.2))
  have := Nat.le_of_dvd Nat.zero_lt_one hd1
  omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def rowsOK (gaps : List Nat) : Nat → List Row → Bool
  | _, [] => true
  | n, .except :: rs => gaps.contains n && rowsOK gaps (n+1) rs
  | n, .plain x :: rs => (decide (1 ≤ x ∧ x < n) && fastSmall (poly n x)) && rowsOK gaps (n+1) rs
  | n, .large x c :: rs => (decide (1 ≤ x ∧ x < n) &&
      (2^x + (n-x)*(n-x+1)/2 == c.value) && certOK 32 c) && rowsOK gaps (n+1) rs

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rows_sound (gaps : List Nat) (start : Nat) (rs : List Row)
    (ok : rowsOK gaps start rs = true) (n : Nat) (hl : start ≤ n)
    (hr : n < start + rs.length) (hn : n ∉ gaps) : 0 < OeisA231577.a n := by
  induction rs generalizing start with
  | nil => simp at hr; omega
  | cons r rs ih =>
    simp only [List.length_cons] at hr
    cases r with
    | except =>
      simp only [rowsOK, Bool.and_eq_true, List.contains_iff_mem] at ok
      have hne : n ≠ start := by
        intro h
        exact hn (h.symm ▸ ok.1)
      exact ih (start+1) ok.2 (by omega) (by omega)
    | plain x =>
      simp only [rowsOK, Bool.and_eq_true, decide_eq_true_eq] at ok
      by_cases h : start = n
      · subst n
        exact OMA.R_OeisA231577_conjecture_R1.pos_of start x ok.1.1.1 ok.1.1.2 (fastSmall_sound ok.1.2)
      · exact ih (start+1) ok.2 (by omega) (by omega)
    | large x c =>
      simp only [rowsOK, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at ok
      by_cases h : start = n
      · subst n
        apply OMA.R_OeisA231577_conjecture_R1.pos_of start x ok.1.1.1.1 ok.1.1.1.2
        rw [ok.1.1.2]
        exact cert_sound ok.1.2
      · exact ih (start+1) ok.2 (by omega) (by omega)




private abbrev L := Cert.leaf
private abbrev N := Cert.node
private abbrev T := Row.plain
private abbrev W := Row.large

















set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def gaps : List Nat := [5536,6042,6235,6631,7188,8011,9407,9611,9852,11519,11800,12414,12744,13115,13453,13972]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def rs3874 : List Row := [
  T 1,
  T 18,
  T 19,
  T 7,
  W 32 (N 4302365077 2 [(L 2,2),(L 3,2),(N 119510141 2 [(L 2,2),(L 5,1),(L 257,1),(L 23251,1)],1)]),
  T 1,
  T 7,
  T 12,
  T 16,
  T 6,
  T 27,
  T 4,
  T 1,
  T 9,
  T 18,
  T 4,
  T 5,
  T 13,
  T 7,
  W 39 (N 549763242473 3 [(L 2,3),(L 2903,1),(N 23672203 2 [(L 2,1),(L 3,1),(N 3945367 3 [(L 2,1),(L 3,2),(N 219187 3 [(L 2,1),(L 3,5),(L 11,1),(L 41,1)],1)],1)],1)]),
  T 9,
  T 1,
  T 3,
  T 3,
  T 5,
  T 14,
  T 26,
  T 12,
  T 4,
  T 13,
  T 10,
  W 39 (N 549763288799 7 [(L 2,1),(L 149,1),(L 5807,1),(N 317693 2 [(L 2,2),(N 79423 3 [(L 2,1),(L 3,1),(L 7,1),(L 31,1),(L 61,1)],1)],1)]),
  T 13,
  T 2,
  T 3,
  T 3,
  T 8,
  W 42 (N 4398053997619 2 [(L 2,1),(L 3,2),(L 41,1),(L 43,1),(L 1993,1),(N 69539 2 [(L 2,1),(L 7,1),(L 4967,1)],1)]),
  T 15,
  T 4,
  T 5,
  T 18,
  T 11,
  T 3,
  T 4,
  T 1,
  W 35 (N 34367286923 2 [(L 2,1),(L 6569,1),(N 2615869 6 [(L 2,2),(L 3,3),(L 53,1),(L 457,1)],1)]),
  T 8]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def rs3922 : List Row := [
  T 17,
  T 26,
  T 7,
  T 12,
  T 12,
  T 13,
  T 6,
  W 44 (N 17592193592971 2 [(L 2,1),(L 3,1),(L 5,1),(L 373,1),(N 1572135263 5 [(L 2,1),(L 227,1),(N 3462853 5 [(L 2,2),(L 3,1),(N 288571 2 [(L 2,1),(L 3,1),(L 5,1),(L 9619,1)],1)],1)],1)]),
  T 1,
  T 26,
  T 2,
  T 8,
  T 1,
  T 5,
  T 2,
  T 7,
  T 24,
  T 13,
  W 30 (N 1081387829 2 [(L 2,2),(L 1399,1),(N 193243 2 [(L 2,1),(L 3,1),(L 7,1),(L 43,1),(L 107,1)],1)]),
  T 4,
  T 4,
  T 13,
  T 3,
  T 3,
  T 13,
  T 17,
  T 6,
  T 8,
  T 8,
  T 6,
  T 11,
  T 16,
  T 4,
  T 6,
  T 15,
  T 3,
  T 12,
  T 21,
  T 15,
  T 4,
  T 4,
  T 14,
  T 2,
  T 4,
  T 1,
  T 10,
  T 27,
  T 15]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def rs3970 : List Row := [
  T 17,
  W 57 (N 144115188083517527 5 [(L 2,1),(L 127,1),(N 567382630250069 2 [(L 2,2),(L 19,1),(L 109,1),(L 12037,1),(N 5690071 3 [(L 2,1),(L 3,2),(L 5,1),(L 17,1),(L 3719,1)],1)],1)]),
  T 15,
  T 7,
  T 4,
  T 10,
  W 46 (N 70368751902079 7 [(L 2,1),(L 3,2),(L 7,1),(L 19,1),(N 29393797787 2 [(L 2,1),(L 29,1),(L 83,1),(N 6105899 2 [(L 2,1),(N 3052949 2 [(L 2,2),(N 763237 2 [(L 2,2),(L 3,3),(L 37,1),(L 191,1)],1)],1)],1)],1)]),
  T 3,
  T 8,
  T 1,
  T 10,
  T 3,
  W 28 (N 276254491 3 [(L 2,1),(L 3,1),(L 5,1),(L 19,1),(L 113,1),(L 4289,1)]),
  T 6,
  T 3,
  T 4,
  T 12,
  T 1,
  T 18,
  T 12,
  T 8,
  T 1,
  T 3,
  T 12,
  T 12,
  T 21,
  T 7,
  T 19,
  T 17,
  T 22,
  T 7,
  T 11,
  T 1,
  T 5,
  T 14,
  T 3,
  T 1,
  T 9,
  T 18,
  T 7,
  T 9,
  T 13,
  T 2,
  T 3,
  T 9,
  T 10,
  T 3,
  T 7]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def rs4018 : List Row := [
  T 12,
  T 2,
  T 19,
  T 4,
  T 16,
  W 45 (N 35184380003063 5 [(L 2,1),(N 417773 2 [(L 2,2),(L 19,1),(L 23,1),(L 239,1)],1),(N 42109447 3 [(L 2,1),(L 3,1),(L 97,1),(N 72353 3 [(L 2,5),(L 7,1),(L 17,1),(L 19,1)],1)],1)]),
  T 14,
  T 8,
  T 8,
  T 10,
  W 34 (N 17187847199 37 [(L 2,1),(N 264893 2 [(L 2,2),(L 47,1),(L 1409,1)],1),(L 32443,1)]),
  T 12,
  T 5,
  T 6,
  T 7,
  T 8,
  T 16,
  T 6,
  W 31 (N 2155505663 5 [(L 2,1),(L 17389,1),(L 61979,1)]),
  T 12,
  T 12,
  T 2,
  T 15,
  T 3,
  T 17,
  T 26,
  T 2,
  T 7,
  T 16,
  W 37 (N 137446995527 5 [(L 2,1),(L 661,1),(N 103968983 5 [(L 2,1),(L 13,1),(L 47,1),(N 85081 7 [(L 2,3),(L 3,1),(L 5,1),(L 709,1)],1)],1)]),
  T 11,
  T 3,
  T 4,
  T 2,
  T 10,
  W 36 (N 68727546889 38 [(L 2,3),(L 3,1),(L 7,1),(L 11,1),(L 13,1),(N 2860787 2 [(L 2,1),(L 23,1),(L 62191,1)],1)]),
  T 4,
  T 9,
  T 6,
  T 20,
  T 16,
  T 9,
  T 10,
  T 23,
  T 4,
  T 5,
  T 11,
  T 12]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def rs4066 : List Row := [
  T 1,
  T 21,
  T 6,
  T 16,
  T 9,
  T 1,
  T 2,
  T 4,
  T 1,
  T 25,
  T 3,
  T 3,
  T 5,
  T 10,
  T 10,
  W 43 (N 8796101176949 2 [(L 2,2),(L 199,1),(L 457,1),(N 24180259 2 [(L 2,1),(L 3,1),(L 29,1),(N 138967 3 [(L 2,1),(L 3,1),(L 19,1),(L 23,1),(L 53,1)],1)],1)]),
  T 8,
  T 13,
  T 2,
  T 8,
  T 25,
  T 1,
  T 3,
  T 7,
  W 36 (N 68727696221 10 [(L 2,2),(L 5,1),(L 17,1),(N 202140283 2 [(L 2,1),(L 3,1),(L 109,1),(N 309083 2 [(L 2,1),(L 29,1),(L 73,2)],1)],1)]),
  W 33 (N 8598170303 5 [(L 2,1),(L 277,1),(N 15520163 5 [(L 2,1),(L 7,2),(L 29,1),(L 43,1),(L 127,1)],1)]),
  W 79 (N 604462909807314595407179 2 [(L 2,1),(L 23,1),(N 13140498039289447726243 12 [(L 2,1),(L 3,2),(L 7,1),(L 29,2),(L 17189,1),(L 13999,1),(N 515344517 2 [(L 2,2),(L 4253,1),(L 30293,1)],1)],1)]),
  T 4,
  T 8,
  T 1,
  T 14,
  T 4,
  T 4,
  T 13,
  T 6,
  T 7,
  T 24,
  T 5,
  T 2,
  T 12,
  T 8,
  T 1,
  W 46 (N 70368752429617 5 [(L 2,4),(L 3,1),(L 641,1),(N 2287075937 3 [(L 2,5),(N 71471123 2 [(L 2,1),(L 19,1),(N 1880819 2 [(L 2,1),(L 283,1),(L 3323,1)],1)],1)],1)]),
  T 3,
  T 8,
  T 17,
  T 3,
  T 7]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def rs4114 : List Row := [
  T 5,
  T 5,
  T 7,
  T 7,
  T 4,
  T 14,
  T 18,
  T 11,
  T 8,
  W 29 (N 545253377 3 [(L 2,11),(L 17,1),(L 15661,1)]),
  T 2,
  T 7,
  T 4,
  W 50 (N 1125899915155627 5 [(L 2,1),(L 3,1),(L 13,1),(N 480803 2 [(L 2,1),(L 7,1),(L 61,1),(L 563,1)],1),(N 30021889 11 [(L 2,8),(L 3,1),(L 13,1),(L 31,1),(L 97,1)],1)]),
  T 3,
  T 8,
  T 8,
  T 2,
  T 10,
  T 3,
  T 4,
  T 6,
  T 26,
  T 4,
  T 5,
  W 29 (N 545319017 3 [(L 2,3),(L 11,1),(L 29,1),(L 31,1),(L 61,1),(L 113,1)]),
  T 6,
  T 7,
  T 21,
  T 14,
  T 14,
  T 4,
  W 28 (N 276916477 2 [(L 2,2),(L 3,1),(L 29,1),(N 795737 3 [(L 2,3),(L 17,1),(L 5851,1)],1)]),
  T 2,
  T 6,
  T 3,
  T 8,
  W 93 (N 9903520314283042199201229503 5 [(L 2,1),(N 1601203 3 [(L 2,1),(L 3,1),(N 266867 2 [(L 2,1),(L 17,1),(L 47,1),(L 167,1)],1)],1),(N 3092524906049714558117 2 [(L 2,2),(L 1231,1),(N 75793 10 [(L 2,4),(L 3,1),(L 1579,1)],1),(N 8286403255063 3 [(L 2,1),(L 3,1),(L 23,1),(L 29,1),(L 3911,1),(N 529421 2 [(L 2,2),(L 5,1),(L 103,1),(L 257,1)],1)],1)],1)]),
  T 2,
  T 11,
  T 5,
  T 6,
  T 14,
  T 8,
  T 9,
  W 42 (N 4398054988007 5 [(L 2,1),(L 9857,1),(N 223092979 2 [(L 2,1),(L 3,1),(N 37182163 2 [(L 2,1),(L 3,1),(L 17,2),(L 41,1),(L 523,1)],1)],1)]),
  W 30 (N 1082272339 3 [(L 2,1),(L 3,2),(L 7,1),(L 19,1),(N 452077 2 [(L 2,2),(L 3,1),(L 101,1),(L 373,1)],1)]),
  W 31 (N 2156014163 2 [(L 2,1),(L 1303,1),(N 827327 5 [(L 2,1),(L 569,1),(L 727,1)],1)])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def rs4162 : List Row := [
  T 1,
  T 6,
  T 19,
  T 19,
  T 8,
  T 2,
  T 11,
  T 27,
  T 12,
  T 13,
  T 11,
  T 16,
  T 12,
  T 6,
  T 3,
  T 4,
  T 8,
  T 2,
  T 19,
  T 3,
  T 9,
  T 6,
  T 14,
  W 40 (N 1099520220361 7 [(L 2,3),(L 3,1),(L 5,1),(N 9162668503 5 [(L 2,1),(L 3,2),(L 13,1),(L 43,1),(N 910621 6 [(L 2,2),(L 3,2),(L 5,1),(L 5059,1)],1)],1)]),
  T 1,
  T 10,
  W 31 (N 2156126051 2 [(L 2,1),(L 5,2),(L 13,1),(N 3317117 2 [(L 2,2),(L 11,1),(N 75389 2 [(L 2,2),(L 47,1),(L 401,1)],1)],1)]),
  T 4,
  T 12,
  T 13,
  T 10,
  T 3,
  T 16,
  T 10,
  T 11,
  T 3,
  T 13,
  T 14,
  W 30 (N 1082438359 3 [(L 2,1),(L 3,1),(L 83,1),(N 2173571 2 [(L 2,1),(L 5,1),(L 7,1),(L 31051,1)],1)]),
  T 8,
  T 12,
  T 26,
  T 10,
  T 11,
  T 12,
  W 29 (N 545600843 2 [(L 2,1),(L 2089,1),(N 130589 2 [(L 2,2),(L 32647,1)],1)]),
  T 15,
  T 16]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def rs4210 : List Row := [
  T 24,
  T 5,
  T 3,
  T 8,
  T 8,
  W 46 (N 70368752870029 7 [(L 2,2),(L 3,2),(L 12781,1),(N 152936983 3 [(L 2,1),(L 3,2),(L 11,2),(L 23,1),(L 43,1),(L 71,1)],1)]),
  T 7,
  T 16,
  T 8,
  T 22,
  T 6,
  T 12,
  T 13,
  W 53 (N 9007199263437527 5 [(L 2,1),(L 2671,1),(L 19927,1),(N 84614339 2 [(L 2,1),(L 17,1),(L 37,1),(N 67261 2 [(L 2,2),(L 3,1),(L 5,1),(L 19,1),(L 59,1)],1)],1)]),
  T 2,
  T 11,
  W 44 (N 17592194791069 6 [(L 2,2),(L 3,1),(L 89,1),(L 2297,1),(N 7171133 2 [(L 2,2),(L 19,1),(L 157,1),(L 601,1)],1)]),
  T 21,
  T 7,
  T 4,
  T 4,
  T 5,
  T 27,
  T 7,
  T 4,
  W 29 (N 545718233 3 [(L 2,3),(L 353,1),(N 193243 2 [(L 2,1),(L 3,1),(L 7,1),(L 43,1),(L 107,1)],1)]),
  T 2,
  T 8,
  T 16,
  T 9,
  T 6,
  T 12,
  T 1,
  T 5,
  W 39 (N 549764657003 2 [(L 2,1),(L 11,2),(L 23,1),(N 98771947 7 [(L 2,1),(L 3,1),(L 7,2),(L 13,1),(L 43,1),(L 601,1)],1)]),
  T 3,
  T 8,
  T 18,
  T 6,
  T 11,
  T 17,
  T 2,
  T 10,
  T 12,
  T 4,
  W 30 (N 1082669249 3 [(L 2,6),(L 19,1),(L 23,1),(L 38711,1)]),
  T 15,
  T 15]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def rs4258 : List Row := [
  T 12,
  T 5,
  T 3,
  W 35 (N 34368670019 2 [(L 2,1),(N 17184335009 3 [(L 2,5),(L 53,1),(N 10132273 5 [(L 2,4),(L 3,2),(L 17,1),(L 4139,1)],1)],1)]),
  T 9,
  W 46 (N 70368753071317 2 [(L 2,2),(L 3,1),(L 7,1),(N 837723250849 19 [(L 2,5),(L 3,1),(L 11,1),(L 113,1),(N 7020341 2 [(L 2,2),(L 5,1),(L 173,1),(L 2029,1)],1)],1)]),
  T 7,
  T 3,
  T 4,
  T 10,
  T 23,
  T 12,
  T 1,
  T 14,
  T 2,
  T 4,
  T 9,
  T 1,
  W 62 (N 4611686018436268909 6 [(L 2,2),(L 3,1),(L 89,1),(N 707671 3 [(L 2,1),(L 3,3),(L 5,1),(L 2621,1)],1),(N 6101787511 3 [(L 2,1),(L 3,4),(L 5,1),(L 7,1),(L 13,1),(N 82781 2 [(L 2,2),(L 5,1),(L 4139,1)],1)],1)]),
  T 15,
  T 24,
  T 10,
  T 10,
  T 3,
  T 1,
  W 46 (N 70368753155867 2 [(L 2,1),(L 11,1),(N 3198579688903 3 [(L 2,1),(L 3,1),(L 13,1),(L 17,1),(N 2412201877 2 [(L 2,2),(L 3,1),(L 7,1),(L 17,1),(N 1689217 5 [(L 2,7),(L 3,1),(L 53,1),(L 83,1)],1)],1)],1)]),
  T 7,
  T 7,
  T 8,
  T 10,
  T 6,
  T 3,
  T 16,
  T 2,
  T 3,
  T 3,
  T 1,
  T 21,
  T 3,
  T 20,
  T 24,
  T 1,
  T 11,
  W 56 (N 72057594046940071 3 [(L 2,1),(L 3,1),(L 5,1),(L 23,1),(L 131,1),(N 797185463513 5 [(L 2,3),(L 23,1),(N 4332529693 2 [(L 2,2),(L 3,2),(L 79,1),(N 1523393 3 [(L 2,6),(L 13,1),(L 1831,1)],1)],1)],1)]),
  T 9,
  T 13,
  T 15,
  T 8]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def rs4306 : List Row := [
  T 5,
  T 17,
  T 3,
  T 4,
  T 21,
  T 25,
  T 2,
  T 4,
  T 8,
  T 6,
  T 6,
  W 36 (N 68728642357 2 [(L 2,2),(L 3,1),(L 11,1),(L 83,1),(N 6273151 3 [(L 2,1),(L 3,1),(L 5,2),(L 13,1),(L 3217,1)],1)]),
  T 8,
  T 10,
  W 51 (N 2251799822799563 2 [(L 2,1),(L 7,1),(L 59,1),(L 283,1),(N 9633038539 3 [(L 2,1),(L 3,1),(L 103,1),(N 15587441 3 [(L 2,4),(L 5,1),(L 11,1),(L 17713,1)],1)],1)]),
  T 4,
  T 9,
  T 13,
  T 2,
  W 28 (N 277669709 2 [(L 2,2),(L 23,1),(L 67,1),(L 107,1),(L 421,1)]),
  T 20,
  T 2,
  W 51 (N 2251799822833751 7 [(L 2,1),(L 5,4),(L 7,1),(L 727,1),(N 353987003 2 [(L 2,1),(N 176993501 2 [(L 2,2),(L 5,3),(L 53,1),(L 6679,1)],1)],1)]),
  T 3,
  T 12,
  T 2,
  T 27,
  T 8,
  T 16,
  T 9,
  T 2,
  W 39 (N 549765052439 7 [(L 2,1),(L 7,1),(L 41,1),(L 599,1),(N 1598963 2 [(L 2,1),(N 799481 3 [(L 2,3),(L 5,1),(L 11,1),(L 23,1),(L 79,1)],1)],1)]),
  W 28 (N 277725661 10 [(L 2,2),(L 3,1),(L 5,1),(L 19,1),(L 179,1),(L 1361,1)]),
  T 1,
  T 3,
  T 3,
  T 8,
  W 34 (N 17189155079 13 [(L 2,1),(L 1361,1),(N 6314899 2 [(L 2,1),(L 3,1),(L 379,1),(L 2777,1)],1)]),
  T 10,
  T 19,
  T 4,
  T 13,
  W 31 (N 2156804051 2 [(L 2,1),(L 5,2),(L 421,1),(N 102461 2 [(L 2,2),(L 5,1),(L 47,1),(L 109,1)],1)]),
  T 3,
  T 1,
  T 1,
  T 2,
  T 4]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def rs4354 : List Row := [
  T 12,
  T 10,
  T 2,
  T 11,
  T 12,
  T 1,
  T 10,
  T 8,
  W 28 (N 277829401 13 [(L 2,3),(L 3,1),(L 5,2),(L 19,1),(L 24371,1)]),
  T 13,
  T 14,
  T 8,
  T 1,
  T 9,
  T 3,
  T 23,
  T 4,
  T 2,
  T 19,
  T 12,
  T 8,
  W 37 (N 137448364763 2 [(L 2,1),(L 12343,1),(N 5567867 2 [(L 2,1),(N 2783933 2 [(L 2,2),(L 223,1),(L 3121,1)],1)],1)]),
  T 15,
  T 3,
  T 12,
  T 21,
  T 6,
  W 31 (N 2156947073 3 [(L 2,7),(L 7,2),(N 343901 2 [(L 2,2),(L 5,2),(L 19,1),(L 181,1)],1)]),
  T 4,
  T 13,
  T 2,
  T 11,
  T 8,
  T 13,
  T 26,
  T 7,
  T 1,
  T 2,
  T 27,
  T 8,
  T 4,
  T 9,
  T 6,
  T 4,
  T 16,
  W 65 (N 36893488147428497177 3 [(L 2,3),(L 349,1),(N 13214000052803903 5 [(L 2,1),(L 11,1),(N 88007 5 [(L 2,1),(L 79,1),(L 557,1)],1),(N 6824870363 2 [(L 2,1),(L 23,1),(N 148366747 5 [(L 2,1),(L 3,2),(L 11,1),(L 227,1),(L 3301,1)],1)],1)],1)]),
  W 30 (N 1083292459 7 [(L 2,1),(L 3,1),(L 31,1),(L 163,1),(L 35731,1)]),
  T 4]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def rs4402 : List Row := [
  T 12,
  W 34 (N 17189415449 3 [(L 2,3),(N 2148676931 2 [(L 2,1),(L 5,1),(N 214867693 5 [(L 2,2),(L 3,2),(L 13,1),(L 17,1),(L 113,1),(L 239,1)],1)],1)]),
  T 14,
  T 7,
  T 12,
  T 9,
  T 14,
  W 28 (N 278034227 5 [(L 2,1),(L 31,1),(N 4484423 5 [(L 2,1),(N 2242211 2 [(L 2,1),(L 5,1),(N 224221 11 [(L 2,2),(L 3,1),(L 5,1),(L 37,1),(L 101,1)],1)],1)],1)]),
  T 21,
  T 1,
  T 2,
  T 7,
  T 1,
  T 10,
  T 6,
  T 12,
  T 17,
  T 9,
  T 10,
  T 8,
  T 1,
  T 6,
  T 2,
  T 3,
  T 4,
  T 2,
  T 18,
  W 32 (N 4304636299 3 [(L 2,1),(L 3,4),(L 127,1),(N 209227 3 [(L 2,1),(L 3,1),(L 34871,1)],1)]),
  T 20,
  T 2,
  T 2,
  T 15,
  T 1,
  W 29 (N 546579533 2 [(L 2,2),(L 151,1),(N 904933 2 [(L 2,2),(L 3,5),(L 7,2),(L 19,1)],1)]),
  T 2,
  T 8,
  T 8,
  T 2,
  T 3,
  T 12,
  T 9,
  T 6,
  T 7,
  T 11,
  T 13,
  T 2,
  T 14,
  T 16]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def rs4450 : List Row := [
  T 16,
  T 6,
  T 7,
  T 4,
  T 9,
  T 18,
  T 11,
  T 23,
  W 68 (N 295147905179362464101 2 [(L 2,2),(L 5,2),(L 571,1),(N 125453 2 [(L 2,2),(L 79,1),(L 397,1)],1),(N 41202403007 5 [(L 2,1),(L 25601,1),(N 804703 3 [(L 2,1),(L 3,1),(L 43,1),(L 3119,1)],1)],1)]),
  T 2,
  T 18,
  T 8,
  T 1,
  T 9,
  T 15,
  T 16,
  T 20,
  W 122 (N 5316911983139663491615228241130819989 2 [(L 2,2),(L 4591,1),(N 289529077713987338903029200671467 5 [(L 2,1),(L 3,2),(L 541,1),(N 5177113 5 [(L 2,3),(L 3,1),(L 17,1),(L 12689,1)],1),(N 670492337 3 [(L 2,4),(N 41905771 2 [(L 2,1),(L 3,1),(L 5,1),(L 23,1),(L 60733,1)],1)],1),(N 8565267949097 3 [(L 2,3),(L 137,1),(L 4289,1),(N 1822109 2 [(L 2,2),(N 455527 3 [(L 2,1),(L 3,2),(L 25307,1)],1)],1)],1)],1)]),
  T 19,
  T 12,
  T 4,
  T 5,
  T 15,
  T 3,
  T 8,
  T 21,
  T 2,
  T 11,
  T 16,
  T 22,
  T 11,
  T 16,
  T 12,
  T 13,
  T 3,
  T 3,
  T 1,
  T 2,
  T 6,
  T 11,
  T 9,
  T 26,
  T 18,
  W 28 (N 278405801 3 [(L 2,3),(L 5,2),(L 23,1),(L 29,1),(L 2087,1)]),
  T 4,
  T 5,
  T 15,
  T 3]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def rs4498 : List Row := [
  T 8,
  T 10,
  T 19,
  T 4,
  T 17,
  T 9,
  T 19,
  T 12,
  T 16,
  T 1,
  W 171 (N 2993155353253689176481146537402947624255349857421801 6 [(L 2,3),(L 5,2),(L 12043,1),(N 165667 2 [(L 2,1),(L 3,1),(L 27611,1)],1),(N 364531130813 2 [(L 2,2),(L 367,1),(N 248318209 11 [(L 2,8),(L 3,2),(N 107777 3 [(L 2,8),(L 421,1)],1)],1)],1),(N 195797264347 2 [(L 2,1),(L 3,2),(L 17,1),(N 639860341 17 [(L 2,2),(L 3,1),(L 5,1),(L 7,1),(L 19,1),(L 181,1),(L 443,1)],1)],1),(N 105096275716090699 2 [(L 2,1),(L 3,2),(L 13,1),(L 17,1),(N 26419375494241 13 [(L 2,5),(L 3,1),(L 5,1),(L 37,1),(L 6481,1),(N 229529 3 [(L 2,3),(L 13,1),(L 2207,1)],1)],1)],1)]),
  T 7,
  T 8,
  T 2,
  T 3,
  T 4,
  T 4,
  W 121 (N 2658455991569831745807614120570344967 5 [(L 2,1),(L 101,1),(N 13160673225593226464394129309754183 13 [(L 2,1),(L 3,2),(L 137,1),(L 46471,1),(N 724804207 3 [(L 2,1),(L 3,1),(L 7,1),(N 17257243 3 [(L 2,1),(L 3,1),(N 2876207 5 [(L 2,1),(N 1438103 5 [(L 2,1),(L 53,1),(L 13567,1)],1)],1)],1)],1),(N 158446375883843291 2 [(L 2,1),(L 5,1),(L 19,1),(N 360257 3 [(L 2,6),(L 13,1),(L 433,1)],1),(N 2314814963 2 [(L 2,1),(L 17,1),(L 53,1),(L 73,1),(L 17597,1)],1)],1)],1)]),
  T 7,
  T 15,
  W 32 (N 4305031637 2 [(L 2,2),(L 53,1),(L 1567,1),(L 12959,1)]),
  T 1,
  T 6,
  T 7,
  T 20,
  T 9,
  T 7,
  T 12,
  T 4,
  T 1,
  T 14,
  T 3,
  T 4,
  T 2,
  T 2,
  T 12,
  T 4,
  T 6,
  T 2,
  T 7,
  T 17,
  T 25,
  T 11,
  T 3,
  T 1,
  T 6,
  T 2,
  T 3]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def rs4546 : List Row := [
  T 4,
  T 9,
  T 18,
  T 8,
  T 9,
  T 2,
  T 2,
  T 3,
  T 8,
  T 5,
  T 6,
  T 3,
  T 8,
  T 2,
  T 7,
  T 7,
  T 20,
  T 18,
  T 2,
  T 8,
  T 13,
  T 1,
  T 3,
  T 7,
  T 1,
  T 2,
  T 3,
  T 7,
  T 12,
  T 18,
  T 2,
  T 12,
  T 8,
  T 14,
  T 3,
  T 7,
  T 20,
  W 254 (N 28948022309329048855892746252171976963317496166410141009864396001978291782269 2 [(L 2,2),(L 3,1),(L 2311,1),(N 298811453 2 [(L 2,2),(L 71,1),(L 181,1),(L 5813,1)],1),(N 98586995917 5 [(L 2,2),(L 3,1),(L 41,1),(L 257,1),(L 883,2)],1),(N 35434053335601194321704830612147443160818181964719899 2 [(L 2,1),(N 114277 2 [(L 2,2),(L 3,1),(L 89,1),(L 107,1)],1),(N 15477577 5 [(L 2,3),(L 3,1),(N 644899 2 [(L 2,1),(L 3,1),(L 19,1),(L 5657,1)],1)],1),(N 10016800744933978189820604070688291289281 6 [(L 2,6),(L 5,1),(L 229,1),(N 225583 3 [(L 2,1),(L 3,1),(L 7,1),(L 41,1),(L 131,1)],1),(N 702490644223 6 [(L 2,1),(L 3,1),(L 29,1),(L 151,1),(N 26737103 5 [(L 2,1),(L 7,1),(L 751,1),(L 2543,1)],1)],1),(N 862574592185828939 2 [(L 2,1),(L 13,1),(N 33175945853301113 3 [(L 2,3),(N 4146993231662639 13 [(L 2,1),(L 7,1),(N 1801853 2 [(L 2,2),(L 13,1),(L 34651,1)],1),(N 164393989 2 [(L 2,2),(L 3,1),(L 11,2),(L 43,1),(L 2633,1)],1)],1)],1)],1)],1)],1)]),
  T 27,
  T 8,
  T 21,
  T 2,
  T 11,
  T 4,
  T 12,
  T 5,
  T 2,
  T 4]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def rs4594 : List Row := [
  T 8,
  T 6,
  T 3,
  T 7,
  T 12,
  T 2,
  T 6,
  T 20,
  T 24,
  T 26,
  T 2,
  T 8,
  T 4,
  T 2,
  T 7,
  T 19,
  T 12,
  T 14,
  T 7,
  T 11,
  T 8,
  T 10,
  T 6,
  T 8,
  T 20,
  T 5,
  T 15,
  T 4,
  T 8,
  T 25,
  T 7,
  T 11,
  T 8,
  T 2,
  T 3,
  T 12,
  T 5,
  T 5,
  T 3,
  T 4,
  T 4,
  T 18,
  T 11,
  T 11,
  T 12,
  T 13,
  T 18,
  T 16]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def rs4642 : List Row := [
  T 13,
  T 17,
  T 2,
  T 4,
  T 5,
  T 9,
  T 19,
  T 8,
  T 1,
  T 1,
  T 11,
  T 27,
  T 4,
  T 10,
  T 2,
  T 11,
  T 16,
  T 1,
  T 6,
  T 12,
  T 21,
  W 49 (N 562949964068117 2 [(L 2,2),(N 15481601 3 [(L 2,8),(L 5,2),(L 41,1),(L 59,1)],1),(N 9090629 2 [(L 2,2),(N 2272657 11 [(L 2,4),(L 3,1),(L 113,1),(L 419,1)],1)],1)]),
  T 10,
  T 4,
  T 17,
  W 62 (N 4611686018437993219 3 [(L 2,1),(L 3,1),(L 29147,1),(N 26370272632049 3 [(L 2,4),(L 167,1),(N 9869114009 3 [(L 2,3),(L 13,1),(N 94895327 5 [(L 2,1),(L 17,1),(N 2791039 6 [(L 2,1),(L 3,1),(N 465173 2 [(L 2,2),(N 116293 2 [(L 2,2),(L 3,1),(L 11,1),(L 881,1)],1)],1)],1)],1)],1)],1)]),
  T 14,
  T 8,
  T 24,
  T 1,
  T 10,
  T 4,
  T 20,
  T 1,
  T 6,
  T 19,
  W 65 (N 36893488147429745423 5 [(L 2,1),(N 41966299 3 [(L 2,1),(L 3,2),(L 11,1),(L 181,1),(L 1171,1)],1),(N 439560897989 2 [(L 2,2),(N 109890224497 10 [(L 2,4),(L 3,2),(L 13,1),(L 523,1),(N 112241 6 [(L 2,4),(L 5,1),(L 23,1),(L 61,1)],1)],1)],1)]),
  T 2,
  T 18,
  T 4,
  T 8,
  T 9,
  T 2,
  T 3,
  T 13,
  W 97 (N 158456325028528675187098437017 3 [(L 2,3),(L 79,1),(N 313289625899 2 [(L 2,1),(L 83,1),(N 1887286903 3 [(L 2,1),(L 3,1),(L 97,1),(L 113,1),(L 28697,1)],1)],1),(N 800288335604887 3 [(L 2,1),(L 3,1),(L 107,1),(N 1305527 5 [(L 2,1),(L 23,1),(L 101,1),(L 281,1)],1),(N 954829 2 [(L 2,2),(L 3,4),(L 7,1),(L 421,1)],1)],1)]),
  T 11,
  T 8]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def rs4690 : List Row := [
  T 8,
  T 5,
  T 2,
  T 24,
  W 48 (N 281474987505637 5 [(L 2,2),(L 3,1),(L 20857,1),(N 1124622379 2 [(L 2,1),(L 3,2),(L 11,1),(L 29,1),(L 73,1),(L 2683,1)],1)]),
  T 21,
  T 7,
  T 8,
  T 8,
  T 10,
  W 47 (N 140737499182859 2 [(L 2,1),(L 29,1),(N 539207 5 [(L 2,1),(L 17,1),(L 15859,1)],1),(N 4500143 5 [(L 2,1),(L 277,1),(L 8123,1)],1)]),
  W 31 (N 2158390433 3 [(L 2,5),(L 11,1),(L 83,1),(N 73877 2 [(L 2,2),(L 11,1),(L 23,1),(L 73,1)],1)]),
  T 13,
  W 58 (N 288230376162502079 11 [(L 2,1),(L 509,1),(L 719,1),(N 393788546309 2 [(L 2,2),(L 37,1),(L 211,1),(N 12610111 6 [(L 2,1),(L 3,1),(L 5,1),(L 19,1),(L 22123,1)],1)],1)]),
  T 3,
  T 16,
  T 16,
  T 1,
  T 18,
  T 12,
  T 9,
  T 1,
  T 10,
  T 12,
  T 1,
  T 6,
  T 2,
  T 8,
  T 9,
  T 1,
  T 18,
  T 11,
  T 13,
  T 18,
  W 42 (N 4398057474007 7 [(L 2,1),(L 3,1),(L 7,1),(L 2999,1),(N 34916857 5 [(L 2,3),(L 3,1),(L 13,1),(N 111913 10 [(L 2,3),(L 3,1),(L 4663,1)],1)],1)]),
  T 8,
  T 5,
  T 9,
  T 14,
  T 7,
  T 12,
  T 26,
  T 10,
  T 8,
  T 1,
  T 17,
  W 34 (N 17190925937 3 [(L 2,4),(L 877,1),(N 1225123 2 [(L 2,1),(L 3,1),(L 17,1),(L 12011,1)],1)]),
  W 84 (N 19342813113834066806126347 3 [(L 2,1),(L 3,2),(L 13,1),(N 82661594503564388060369 3 [(L 2,4),(L 317,1),(N 1535879 7 [(L 2,1),(L 107,1),(L 7177,1)],1),(N 10611274055911 6 [(L 2,1),(L 3,1),(L 5,1),(L 11,1),(N 32155375927 3 [(L 2,1),(L 3,1),(N 5359229321 3 [(L 2,3),(L 5,1),(L 43,1),(N 3115831 3 [(L 2,1),(L 3,1),(L 5,1),(L 283,1),(L 367,1)],1)],1)],1)],1)],1)])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def rs4738 : List Row := [
  T 13,
  T 9,
  T 3,
  T 7,
  T 9,
  T 25,
  T 2,
  T 8,
  T 13,
  T 2,
  T 11,
  T 4,
  T 12,
  T 2,
  W 30 (N 1084892827 3 [(L 2,1),(L 3,1),(L 59,1),(L 619,1),(L 4951,1)]),
  T 19,
  T 4,
  T 9,
  T 2,
  W 28 (N 279619541 2 [(L 2,2),(L 5,1),(L 43,1),(L 347,1),(L 937,1)]),
  T 13,
  T 5,
  T 3,
  T 15,
  T 1,
  T 5,
  T 19,
  T 23,
  T 8,
  T 2,
  T 26,
  T 4,
  T 1,
  T 13,
  T 2,
  T 4,
  T 12,
  T 10,
  T 3,
  T 4,
  W 28 (N 279719081 3 [(L 2,3),(L 5,1),(L 653,1),(L 10709,1)]),
  T 1,
  T 7,
  T 15,
  T 1,
  W 49 (N 562949964629057 3 [(L 2,6),(N 8796093197329 17 [(L 2,4),(L 3,2),(L 2539,1),(N 24058283 2 [(L 2,1),(L 229,1),(L 52529,1)],1)],1)]),
  T 10,
  T 8]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def rs4786 : List Row := [
  T 1,
  T 10,
  T 15,
  T 7,
  T 4,
  T 13,
  T 11,
  T 4,
  T 8,
  T 6,
  T 26,
  T 3,
  T 5,
  W 29 (N 548249747 2 [(L 2,1),(L 11,1),(N 24920443 2 [(L 2,1),(L 3,2),(L 181,1),(L 7649,1)],1)]),
  T 6,
  T 16,
  T 4,
  T 6,
  T 19,
  T 3,
  T 8,
  T 2,
  T 6,
  T 3,
  T 1,
  T 17,
  T 19,
  T 8,
  T 20,
  T 10,
  T 6,
  T 4,
  T 24,
  W 34 (N 17191319689 13 [(L 2,3),(L 3,3),(L 131,1),(L 307,1),(L 1979,1)]),
  T 3,
  T 3,
  T 12,
  T 9,
  T 15,
  T 8,
  T 5,
  T 13,
  T 19,
  T 12,
  T 8,
  T 1,
  T 3,
  T 3]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def rs4834 : List Row := [
  T 13,
  T 6,
  T 6,
  T 12,
  T 4,
  T 2,
  T 7,
  T 3,
  T 12,
  T 25,
  T 22,
  T 27,
  T 8,
  T 2,
  T 3,
  T 4,
  T 5,
  W 133 (N 10889035741470030830827987437816593898713 3 [(L 2,3),(L 367,1),(N 340789 2 [(L 2,2),(L 3,1),(L 7,1),(L 4057,1)],1),(N 10554209 3 [(L 2,5),(L 7,2),(L 53,1),(L 127,1)],1),(N 40418484763 2 [(L 2,1),(L 3,1),(N 6736414127 5 [(L 2,1),(L 13,1),(L 13217,1),(L 19603,1)],1)],1),(N 25511857799059 2 [(L 2,1),(L 3,2),(N 1417325433281 3 [(L 2,6),(L 5,1),(L 13397,1),(N 330607 3 [(L 2,1),(L 3,2),(L 18367,1)],1)],1)],1)]),
  T 10,
  T 3,
  T 4,
  T 5,
  T 14,
  T 7,
  T 16,
  T 5,
  T 3,
  T 16,
  T 8,
  T 6,
  T 10,
  T 3,
  T 4,
  T 13,
  T 6,
  T 7,
  T 12,
  T 6,
  T 3,
  T 8,
  T 20,
  T 9,
  T 26,
  T 3,
  T 8,
  T 10,
  T 23,
  T 15]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def rs4882 : List Row := [
  T 4,
  T 5,
  T 19,
  T 8,
  T 12,
  T 1,
  T 11,
  T 16,
  T 1,
  T 13,
  T 22,
  T 7,
  W 29 (N 548707457 3 [(L 2,7),(L 11,1),(L 79,1),(L 4933,1)]),
  T 9,
  T 2,
  T 4,
  T 16,
  T 21,
  T 6,
  T 3,
  T 9,
  T 6,
  T 3,
  T 4,
  T 13,
  W 33 (N 8601814967 5 [(L 2,1),(L 59,1),(L 67,1),(L 227,1),(L 4793,1)]),
  T 3,
  T 7,
  T 4,
  T 13,
  T 2,
  T 8,
  T 1,
  T 6,
  T 2,
  T 27,
  T 5,
  T 10,
  T 26,
  T 19,
  T 8,
  T 9,
  T 2,
  T 4,
  T 13,
  T 1,
  T 6,
  T 8]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def rs4930 : List Row := [
  T 4,
  T 26,
  T 3,
  T 4,
  T 4,
  T 1,
  T 6,
  T 3,
  T 24,
  W 85 (N 38685626227668133602380717 2 [(L 2,2),(L 7,1),(N 1381629508131004771513597 2 [(L 2,2),(L 3,1),(L 19,1),(L 223,1),(N 814901 3 [(L 2,2),(L 5,2),(L 29,1),(L 281,1)],1),(L 57947,1),(N 575461247 7 [(L 2,1),(L 19,1),(L 31,1),(L 241,1),(L 2027,1)],1)],1)]),
  T 3,
  T 16,
  T 4,
  T 14,
  T 7,
  T 12,
  T 8,
  T 13,
  T 18,
  T 12,
  T 8,
  T 2,
  T 2,
  T 16,
  T 1,
  T 6,
  T 2,
  T 8,
  T 12,
  T 13,
  T 7,
  T 12,
  T 9,
  W 109 (N 649037107316853453566312052935597 3 [(L 2,2),(L 7,1),(L 11,1),(L 31,1),(N 2194310563 2 [(L 2,1),(L 3,1),(N 365718427 2 [(L 2,1),(L 3,1),(L 1123,1),(L 54277,1)],1)],1),(N 30978402863039233379 2 [(L 2,1),(L 7,1),(L 37,1),(L 1489,1),(N 7699829 2 [(L 2,2),(N 1924957 2 [(L 2,2),(L 3,2),(L 11,1),(L 4861,1)],1)],1),(N 5216191 15 [(L 2,1),(L 3,1),(L 5,1),(L 7,1),(L 59,1),(L 421,1)],1)],1)]),
  T 3,
  T 8,
  W 28 (N 280629847 10 [(L 2,1),(L 3,4),(L 7,1),(L 17,1),(L 14557,1)]),
  T 10,
  T 18,
  W 31 (N 2159678039 7 [(L 2,1),(L 7,2),(L 61,1),(N 361271 7 [(L 2,1),(L 5,1),(L 7,1),(L 13,1),(L 397,1)],1)]),
  T 20,
  T 21,
  T 2,
  T 3,
  T 13,
  T 6,
  T 15,
  T 4]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def rs4978 : List Row := [
  T 8,
  T 9,
  T 3,
  T 4,
  T 4,
  T 26,
  T 2,
  T 3,
  T 1,
  T 18,
  T 18,
  T 7,
  T 1,
  T 21,
  T 7,
  T 4,
  T 16,
  T 1,
  T 11,
  T 8,
  T 9,
  T 2,
  T 11,
  T 3,
  T 1,
  W 54 (N 18014398521730759 7 [(L 2,1),(L 3,2),(L 7,1),(L 811,1),(N 176290279703 5 [(L 2,1),(L 46549,1),(N 1893599 7 [(L 2,1),(L 7,1),(N 135257 5 [(L 2,3),(L 11,1),(L 29,1),(L 53,1)],1)],1)],1)]),
  T 22,
  T 12,
  T 4,
  W 62 (N 4611686018439616889 3 [(L 2,3),(L 41,1),(L 1009,1),(L 60661,1),(N 229712779 2 [(L 2,1),(L 3,2),(L 1381,1),(L 9241,1)],1)]),
  W 43 (N 8796105350303 5 [(L 2,1),(L 47,1),(L 197,1),(L 211,1),(N 2251199 11 [(L 2,1),(N 1125599 13 [(L 2,1),(L 19,2),(L 1559,1)],1)],1)]),
  T 27,
  T 4,
  T 13,
  T 15,
  T 15,
  T 4,
  T 6,
  T 27,
  T 11,
  T 5,
  T 1,
  T 10,
  T 12,
  T 9,
  T 18,
  T 2,
  T 4]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def rs5026 : List Row := [
  T 8,
  T 9,
  T 15,
  T 7,
  T 17,
  T 22,
  T 19,
  T 11,
  T 9,
  W 126 (N 85070591730234615865843651857954104459 2 [(L 2,1),(N 42535295865117307932921825928977052229 2 [(L 2,2),(N 24422685666238019 2 [(L 2,1),(L 1373,1),(L 18223,1),(N 488059771 2 [(L 2,1),(L 3,1),(L 5,1),(L 11,1),(L 23,1),(L 64303,1)],1)],1),(N 435407641551049871003 2 [(L 2,1),(L 13,1),(L 19,1),(N 881391986945445083 2 [(L 2,1),(L 103,1),(L 911,1),(L 2441,1),(N 1924047197 2 [(L 2,2),(L 8167,1),(L 58897,1)],1)],1)],1)],1)]),
  T 2,
  T 7,
  T 13,
  T 9,
  W 58 (N 288230376164124397 6 [(L 2,2),(L 3,1),(L 197,1),(L 1493,1),(L 2963,1),(N 27561371 10 [(L 2,1),(L 5,1),(L 283,1),(L 9739,1)],1)]),
  T 24,
  T 21,
  T 9,
  T 22,
  T 15,
  T 8,
  T 2,
  T 23,
  T 8,
  T 4,
  W 41 (N 2199035808107 2 [(L 2,1),(L 61,1),(N 18024883673 3 [(L 2,3),(L 19,1),(N 118584761 3 [(L 2,3),(L 5,1),(L 7,1),(L 47,1),(L 9011,1)],1)],1)]),
  T 3,
  T 4,
  T 8,
  T 10,
  T 11,
  T 15,
  T 12,
  T 1,
  T 6,
  T 16,
  T 8,
  W 33 (N 8602587557 2 [(L 2,2),(L 29873,1),(N 71993 3 [(L 2,3),(L 8999,1)],1)]),
  T 2,
  T 8,
  T 12,
  T 10,
  T 6,
  T 8,
  T 8,
  T 2,
  T 3,
  T 7]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def rs5074 : List Row := [
  T 1,
  T 9,
  T 2,
  T 4,
  T 5,
  T 10,
  T 6,
  T 8,
  T 8,
  T 6,
  T 2,
  T 15,
  T 8,
  W 53 (N 9007199267414087 5 [(L 2,1),(L 17,1),(N 264917625512179 22 [(L 2,1),(L 3,1),(L 127,1),(L 6257,1),(N 55563517 2 [(L 2,2),(L 3,3),(L 127,1),(L 4051,1)],1)],1)]),
  T 19,
  T 12,
  T 8,
  T 1,
  T 18,
  T 8,
  T 4,
  T 5,
  T 11,
  T 4,
  T 12,
  W 33 (N 8602769303 5 [(L 2,1),(N 4301384651 2 [(L 2,1),(L 5,2),(L 617,1),(N 139429 2 [(L 2,2),(L 3,3),(L 1291,1)],1)],1)]),
  T 7,
  T 4,
  T 12,
  W 34 (N 17192719099 3 [(L 2,1),(L 3,3),(L 23,1),(L 47,1),(L 383,1),(L 769,1)]),
  T 2,
  T 23,
  T 25,
  T 13,
  T 3,
  T 12,
  T 8,
  T 5,
  T 2,
  T 11,
  T 5,
  T 21,
  T 19,
  T 3,
  W 48 (N 281474989565641 43 [(L 2,3),(L 3,1),(L 5,1),(L 13,1),(L 61,1),(N 78737 3 [(L 2,4),(L 7,1),(L 19,1),(L 37,1)],1),(L 37567,1)]),
  T 1,
  W 30 (N 1086698419 3 [(L 2,1),(L 3,1),(L 13,1),(N 13932031 11 [(L 2,1),(L 3,1),(L 5,1),(L 7,1),(N 66343 5 [(L 2,1),(L 3,1),(L 11057,1)],1)],1)]),
  T 8]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def rs5122 : List Row := [
  T 12,
  T 6,
  T 3,
  T 4,
  T 12,
  T 1,
  T 6,
  T 4,
  T 1,
  T 1,
  T 18,
  T 3,
  T 5,
  T 5,
  T 2,
  T 12,
  T 9,
  T 9,
  W 43 (N 8796106014461 2 [(L 2,2),(L 5,1),(N 439805300723 2 [(L 2,1),(L 367,1),(L 439,1),(N 1364897 3 [(L 2,5),(L 13,1),(L 17,1),(L 193,1)],1)],1)]),
  T 11,
  T 1,
  T 6,
  T 14,
  T 3,
  T 4,
  W 53 (N 9007199267717957 2 [(L 2,2),(L 31,1),(N 72638703771919 3 [(L 2,1),(L 3,1),(L 661,1),(N 18315356473 10 [(L 2,3),(L 3,4),(L 7,1),(N 4037777 3 [(L 2,4),(L 73,1),(L 3457,1)],1)],1)],1)]),
  T 6,
  T 4,
  T 16,
  T 6,
  T 2,
  T 16,
  T 13,
  T 1,
  T 6,
  T 4,
  T 20,
  T 2,
  T 15,
  T 16,
  T 4,
  T 26,
  T 11,
  T 4,
  T 21,
  T 2,
  T 18,
  T 3]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def rs5170 : List Row := [
  T 5,
  T 6,
  T 7,
  T 20,
  T 5,
  T 1,
  T 2,
  T 16,
  W 36 (N 68732699389 2 [(L 2,2),(L 3,1),(L 17,1),(L 37,1),(N 9106081 7 [(L 2,5),(L 3,1),(L 5,1),(L 61,1),(L 311,1)],1)]),
  T 5,
  T 15,
  T 8,
  T 12,
  T 5,
  T 3,
  T 4,
  T 5,
  T 10,
  T 19,
  T 3,
  T 16,
  W 34 (N 17193169087 3 [(L 2,1),(L 3,1),(N 2865528181 26 [(L 2,2),(L 3,2),(L 5,1),(N 15919601 3 [(L 2,4),(L 5,2),(L 39799,1)],1)],1)]),
  T 10,
  T 19,
  T 1,
  T 6,
  T 15,
  T 23,
  T 17,
  T 1,
  T 10,
  T 3,
  T 1,
  T 13,
  T 10,
  T 3,
  T 12,
  T 18,
  T 14,
  T 4,
  T 8,
  T 1,
  T 22,
  T 15,
  T 9,
  T 6,
  T 6,
  T 3]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def rs5218 : List Row := [
  T 12,
  T 5,
  T 27,
  T 7,
  T 12,
  T 6,
  T 7,
  T 12,
  W 32 (N 4308458711 7 [(L 2,1),(L 5,1),(L 37,1),(N 11644483 2 [(L 2,1),(L 3,1),(N 1940747 2 [(L 2,1),(L 59,1),(L 16447,1)],1)],1)]),
  T 18,
  T 15,
  T 4,
  T 1,
  W 45 (N 35184385538723 2 [(L 2,1),(L 7,1),(N 2513170395623 5 [(L 2,1),(L 31,2),(L 37,1),(L 43,1),(N 821861 3 [(L 2,2),(L 5,1),(L 13,1),(L 29,1),(L 109,1)],1)],1)]),
  T 3,
  T 12,
  T 5,
  T 1,
  T 2,
  T 27,
  T 8,
  T 22,
  T 6,
  T 12,
  T 8,
  W 29 (N 550466417 3 [(L 2,4),(N 34404151 11 [(L 2,1),(L 3,1),(L 5,2),(L 11,1),(L 29,1),(L 719,1)],1)]),
  T 14,
  T 20,
  W 32 (N 4308562801 23 [(L 2,4),(L 3,3),(L 5,2),(N 398941 14 [(L 2,2),(L 3,1),(L 5,1),(L 61,1),(L 109,1)],1)]),
  T 13,
  T 19,
  T 4,
  T 25,
  T 14,
  T 2,
  T 3,
  T 5,
  T 5,
  T 15,
  T 7,
  T 8,
  T 13,
  T 7,
  T 8,
  T 21,
  T 13,
  T 27,
  T 3]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def rs5266 : List Row := [
  T 4,
  T 10,
  T 7,
  W 76 (N 75557863725914336905357 5 [(L 2,2),(L 3,1),(L 17,1),(L 3469,1),(N 106769006898516181 2 [(L 2,2),(L 3,2),(L 5,1),(L 761,1),(N 779449605041 3 [(L 2,4),(L 5,1),(L 421,1),(N 23142803 2 [(L 2,1),(L 31,2),(L 12041,1)],1)],1)],1)]),
  T 4,
  T 6,
  T 2,
  T 11,
  T 12,
  W 29 (N 550633793 3 [(L 2,6),(L 79,1),(N 108907 12 [(L 2,1),(L 3,1),(L 7,1),(L 2593,1)],1)]),
  T 3,
  T 12,
  T 4,
  T 5,
  T 15,
  T 12,
  T 8,
  T 6,
  W 30 (N 1087546709 2 [(L 2,2),(N 271886677 2 [(L 2,2),(L 3,1),(L 1549,1),(L 14627,1)],1)]),
  T 20,
  T 13,
  T 10,
  T 14,
  T 7,
  T 1,
  T 14,
  T 2,
  T 4,
  T 9,
  T 1,
  T 26,
  T 3,
  T 9,
  T 22,
  T 3,
  T 15,
  W 36 (N 68733344747 2 [(L 2,1),(L 11,1),(L 2221,1),(N 1406683 3 [(L 2,1),(L 3,2),(L 17,1),(L 4597,1)],1)]),
  T 17,
  T 14,
  T 16,
  T 21,
  T 2,
  T 7,
  T 3,
  T 8,
  T 1,
  T 22,
  T 12]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def rs5314 : List Row := [
  T 1,
  T 10,
  T 14,
  T 4,
  W 32 (N 4308940837 2 [(L 2,2),(L 3,2),(L 17,1),(L 127,1),(L 55439,1)]),
  T 13,
  T 10,
  T 16,
  T 8,
  T 17,
  T 22,
  W 32 (N 4308977867 5 [(L 2,1),(L 31,1),(L 2287,1),(L 30389,1)]),
  T 1,
  T 21,
  T 18,
  T 16,
  T 12,
  W 34 (N 17193900937 13 [(L 2,3),(L 3,1),(L 971,1),(N 737809 13 [(L 2,4),(L 3,1),(L 19,1),(L 809,1)],1)]),
  T 18,
  T 12,
  T 1,
  T 1,
  T 2,
  W 28 (N 282530851 10 [(L 2,1),(L 3,1),(L 5,2),(L 7,1),(L 23,1),(L 11699,1)]),
  W 37 (N 137453006423 5 [(L 2,1),(L 17,1),(N 142757 2 [(L 2,2),(L 89,1),(L 401,1)],1),(L 28319,1)]),
  W 69 (N 590295810358719540797 2 [(L 2,2),(L 7,2),(L 47417,1),(N 63515475845303 5 [(L 2,1),(L 13,1),(L 39163,1),(N 62377829 2 [(L 2,2),(L 17,1),(L 31,1),(L 127,1),(L 233,1)],1)],1)]),
  T 19,
  T 7,
  T 21,
  W 49 (N 562949967437177 3 [(L 2,3),(L 11,1),(L 227,1),(N 28181315951 19 [(L 2,1),(L 5,2),(N 563626319 7 [(L 2,1),(N 281813159 11 [(L 2,1),(L 11,1),(L 23,1),(N 556943 5 [(L 2,1),(L 281,1),(L 991,1)],1)],1)],1)],1)]),
  T 10,
  T 12,
  T 12,
  T 10,
  T 6,
  T 3,
  T 12,
  T 2,
  T 3,
  W 35 (N 34373881589 2 [(L 2,2),(L 181,1),(L 1289,1),(L 36833,1)]),
  T 8,
  T 1,
  T 7,
  W 32 (N 4309147771 2 [(L 2,1),(L 3,1),(L 5,1),(N 143638259 2 [(L 2,1),(N 71819129 3 [(L 2,3),(L 2069,1),(L 4339,1)],1)],1)]),
  T 12,
  T 22,
  T 3,
  T 12]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def rs5362 : List Row := [
  T 1,
  W 46 (N 70368758315567 5 [(L 2,1),(L 19,1),(N 63967993 5 [(L 2,3),(L 3,1),(L 11,1),(L 337,1),(L 719,1)],1),(L 28949,1)]),
  T 2,
  T 4,
  T 8,
  T 10,
  T 14,
  T 3,
  T 1,
  T 1,
  T 3,
  T 19,
  T 16,
  T 17,
  T 22,
  T 19,
  T 17,
  T 1,
  T 11,
  T 12,
  T 16,
  W 97 (N 158456325028528675187101874213 2 [(L 2,2),(L 167,1),(N 766031501 14 [(L 2,2),(L 5,3),(L 13,1),(N 117851 2 [(L 2,1),(L 5,2),(L 2357,1)],1)],1),(N 309660982738067659 14 [(L 2,1),(L 3,1),(L 127,1),(N 12275449 22 [(L 2,3),(L 3,1),(N 511477 2 [(L 2,2),(L 3,1),(L 7,1),(L 6089,1)],1)],1),(N 33105041 3 [(L 2,4),(L 5,1),(L 41,1),(L 10093,1)],1)],1)]),
  W 34 (N 17194183109 2 [(L 2,2),(L 31,1),(N 138662767 3 [(L 2,1),(L 3,4),(L 11,1),(N 77813 2 [(L 2,2),(L 7,2),(L 397,1)],1)],1)]),
  T 4,
  T 5,
  W 41 (N 2199037548083 2 [(L 2,1),(L 467,1),(L 1439,1),(N 1636157 2 [(L 2,2),(L 449,1),(L 911,1)],1)]),
  T 3,
  T 7,
  T 16,
  T 1,
  T 10,
  T 4,
  T 1,
  T 5,
  T 27,
  T 7,
  T 4,
  T 22,
  T 3,
  T 7,
  W 33 (N 8604350357 2 [(L 2,2),(L 7,1),(N 307298227 5 [(L 2,1),(L 3,1),(L 31,1),(N 1652141 2 [(L 2,2),(L 5,1),(L 7,1),(L 11801,1)],1)],1)]),
  T 13,
  T 7,
  T 3,
  T 25,
  T 13,
  T 6,
  T 12]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def rs5410 : List Row := [
  T 5,
  T 6,
  T 15,
  T 4,
  T 4,
  T 21,
  T 2,
  T 8,
  T 4,
  T 1,
  T 3,
  T 7,
  T 12,
  T 6,
  W 34 (N 17194397929 13 [(L 2,3),(L 3,1),(L 19,1),(N 37707013 5 [(L 2,2),(L 3,3),(L 7,1),(L 49877,1)],1)]),
  T 8,
  T 21,
  T 10,
  T 7,
  T 12,
  T 24,
  T 1,
  T 15,
  T 16,
  T 1,
  T 9,
  T 7,
  T 4,
  T 4,
  T 2,
  W 47 (N 140737502900249 3 [(L 2,3),(L 131,1),(L 151,1),(L 443,1),(N 2007557 2 [(L 2,2),(N 501889 7 [(L 2,7),(L 3,1),(L 1307,1)],1)],1)]),
  T 8,
  T 13,
  T 13,
  T 2,
  T 8,
  T 16,
  T 21,
  T 15,
  T 7,
  T 4,
  T 2,
  T 10,
  T 4,
  T 1,
  T 1,
  T 2,
  T 8]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def rs5458 : List Row := [
  T 4,
  W 33 (N 8604658043 2 [(L 2,1),(N 4302329021 2 [(L 2,2),(L 5,1),(L 11,1),(N 19556041 11 [(L 2,3),(L 3,1),(L 5,1),(L 7,1),(L 31,1),(L 751,1)],1)],1)]),
  T 3,
  T 8,
  T 12,
  T 6,
  T 11,
  T 12,
  T 1,
  T 1,
  T 15,
  T 3,
  T 4,
  T 21,
  T 2,
  T 7,
  T 20,
  T 21,
  T 19,
  T 23,
  T 9,
  T 10,
  W 38 (N 274892717347 2 [(L 2,1),(L 3,1),(L 13,1),(L 1949,1),(N 1808243 2 [(L 2,1),(N 904121 6 [(L 2,3),(L 5,1),(L 7,1),(L 3229,1)],1)],1)]),
  T 12,
  T 1,
  T 18,
  T 3,
  T 8,
  T 5,
  T 9,
  T 6,
  T 8,
  W 36 (N 68734352521 11 [(L 2,3),(L 3,3),(L 5,1),(L 191,1),(N 333209 3 [(L 2,3),(L 41651,1)],1)]),
  T 2,
  T 11,
  T 7,
  T 1,
  T 9,
  T 6,
  T 12,
  W 28 (N 283398641 3 [(L 2,4),(L 5,1),(L 7,1),(L 23,1),(L 22003,1)]),
  T 1,
  T 6,
  T 4,
  T 13,
  T 13,
  T 15,
  T 12]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def rs5506 : List Row := [
  T 4,
  T 2,
  T 26,
  T 8,
  T 8,
  T 1,
  T 2,
  T 12,
  T 4,
  T 1,
  T 2,
  T 4,
  T 13,
  T 5,
  T 3,
  W 44 (N 17592201045919 3 [(L 2,1),(L 3,2),(L 1039,1),(N 940658809 7 [(L 2,3),(L 3,1),(N 39194117 2 [(L 2,2),(L 13,1),(L 23,1),(L 32771,1)],1)],1)]),
  T 20,
  W 49 (N 562949968406387 2 [(L 2,1),(L 11,1),(L 31,1),(L 797,1),(L 3659,1),(N 283051 10 [(L 2,1),(L 3,2),(L 5,2),(L 17,1),(L 37,1)],1)]),
  T 19,
  T 4,
  T 4,
  T 17,
  T 23,
  T 8,
  T 12,
  T 2,
  T 7,
  T 19,
  T 4,
  T 1,
  .except,
  T 24,
  T 4,
  T 2,
  T 15,
  T 4,
  T 1,
  W 38 (N 274893062209 7 [(L 2,6),(L 3,1),(N 1431734699 2 [(L 2,1),(L 29,1),(N 24685081 37 [(L 2,3),(L 3,1),(L 5,1),(L 7,1),(L 29387,1)],1)],1)]),
  T 10,
  W 60 (N 1152921504621892331 2 [(L 2,1),(L 5,1),(L 13,1),(L 307,1),(L 52511,1),(N 550133033 3 [(L 2,3),(L 149,1),(N 461521 13 [(L 2,4),(L 3,2),(L 5,1),(L 641,1)],1)],1)]),
  T 12,
  T 1,
  T 7,
  T 12,
  T 8,
  T 1,
  T 2,
  T 3]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def rs5554 : List Row := [
  T 16,
  T 10,
  T 14,
  T 7,
  T 8,
  T 2,
  T 11,
  T 23,
  T 1,
  T 26,
  W 30 (N 1089057169 13 [(L 2,4),(L 3,2),(N 7562897 3 [(L 2,4),(L 11,1),(L 97,1),(L 443,1)],1)]),
  T 3,
  T 5,
  T 2,
  T 3,
  T 7,
  T 12,
  T 13,
  T 10,
  T 3,
  T 4,
  T 26,
  T 3,
  T 12,
  T 8,
  T 10,
  T 7,
  T 11,
  T 4,
  T 6,
  T 14,
  T 16,
  T 4,
  T 1,
  T 15,
  T 16,
  T 1,
  T 14,
  T 7,
  T 7,
  T 4,
  T 9,
  T 6,
  W 28 (N 283945121 3 [(L 2,5),(L 5,1),(L 19,1),(L 23,1),(L 31,1),(L 131,1)]),
  T 16,
  T 10,
  T 6,
  T 27]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def rs5602 : List Row := [
  T 1,
  W 66 (N 73786976294853538417 10 [(L 2,4),(L 3,1),(L 7,1),(L 1543,1),(N 142322810185117 5 [(L 2,2),(L 3,2),(L 11,1),(L 4517,1),(N 79566313 5 [(L 2,3),(L 3,1),(L 7,1),(L 137,1),(L 3457,1)],1)],1)]),
  T 27,
  T 4,
  T 17,
  T 13,
  T 6,
  T 12,
  T 1,
  T 1,
  T 3,
  T 4,
  T 4,
  T 6,
  T 7,
  T 16,
  T 4,
  T 2,
  T 7,
  T 8,
  T 9,
  T 13,
  T 2,
  T 12,
  T 1,
  T 17,
  T 6,
  T 16,
  T 16,
  T 22,
  T 10,
  T 11,
  T 25,
  T 6,
  T 3,
  T 20,
  T 4,
  W 30 (N 1089475069 13 [(L 2,2),(L 3,1),(L 11,1),(L 73,1),(N 113063 5 [(L 2,1),(L 56531,1)],1)]),
  T 7,
  T 8,
  T 9,
  W 37 (N 137454669893 2 [(L 2,2),(L 23017,1),(N 1492969 17 [(L 2,3),(L 3,1),(L 62207,1)],1)]),
  T 2,
  T 3,
  T 1,
  T 18,
  T 26,
  T 7]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def rs5650 : List Row := [
  T 17,
  T 2,
  T 18,
  T 4,
  W 28 (N 284264207 5 [(L 2,1),(L 19,1),(L 29,1),(N 257953 5 [(L 2,5),(L 3,1),(L 2687,1)],1)]),
  T 6,
  T 23,
  T 3,
  T 8,
  T 1,
  T 3,
  T 3,
  T 1,
  W 74 (N 18889465931478596476039 3 [(L 2,1),(L 3,1),(L 163,1),(N 19314382343025149771 2 [(L 2,1),(L 5,1),(L 13,1),(L 17,1),(L 19,2),(L 53,1),(L 7573,1),(N 60316693 2 [(L 2,2),(L 3,1),(N 5026391 13 [(L 2,1),(L 5,1),(L 17,1),(L 29567,1)],1)],1)],1)]),
  T 2,
  T 12,
  T 12,
  T 9,
  W 43 (N 8796108845333 2 [(L 2,2),(L 83,1),(L 223,1),(L 359,1),(N 330943 5 [(L 2,1),(L 3,1),(L 19,1),(L 2903,1)],1)]),
  T 27,
  T 8,
  T 25,
  T 3,
  T 15,
  T 1,
  T 5,
  T 7,
  T 4,
  T 8,
  T 9,
  T 6,
  T 8,
  T 1,
  T 18,
  T 3,
  T 3,
  W 28 (N 284444767 3 [(L 2,1),(L 3,2),(N 15802487 5 [(L 2,1),(L 7,1),(L 17,1),(L 67,1),(L 991,1)],1)]),
  T 2,
  T 18,
  T 7,
  T 8,
  T 2,
  T 2,
  T 11,
  T 13,
  T 1,
  T 3,
  T 15]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def rs5698 : List Row := [
  T 13,
  T 9,
  W 106 (N 81129638414606681695789020793279 15 [(L 2,1),(L 3,1),(N 260629 2 [(L 2,2),(L 3,1),(L 37,1),(L 587,1)],1),(N 65695807 5 [(L 2,1),(L 3,3),(L 11,1),(L 19,1),(L 5821,1)],1),(N 789710478243595871 7 [(L 2,1),(L 5,1),(L 13,1),(L 41,1),(N 148163316743639 7 [(L 2,1),(L 7,1),(L 17,1),(N 622534944301 2 [(L 2,2),(L 3,1),(L 5,2),(L 11159,1),(N 185959 3 [(L 2,1),(L 3,2),(L 10331,1)],1)],1)],1)],1)]),
  T 19,
  T 8,
  T 26,
  T 7,
  T 8,
  T 13,
  T 13,
  T 18,
  T 7,
  T 12,
  T 5,
  T 7,
  T 7,
  T 12,
  T 18,
  T 6,
  T 15,
  T 12,
  W 30 (N 1089927029 2 [(L 2,2),(N 272481757 2 [(L 2,2),(L 3,1),(N 22706813 2 [(L 2,2),(L 79,1),(L 181,1),(L 397,1)],1)],1)]),
  T 10,
  T 8,
  T 13,
  T 9,
  T 2,
  T 16,
  T 4,
  T 13,
  T 23,
  T 11,
  T 9,
  W 37 (N 137455167137 3 [(L 2,5),(L 7,1),(L 1069,1),(N 574031 31 [(L 2,1),(L 5,1),(L 137,1),(L 419,1)],1)]),
  T 15,
  T 3,
  T 8,
  T 17,
  T 22,
  T 8,
  T 24,
  T 1,
  T 19,
  T 15,
  T 1,
  T 6,
  T 3,
  T 3]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def rs5746 : List Row := [
  T 17,
  T 2,
  T 7,
  T 7,
  T 5,
  T 1,
  T 11,
  T 8,
  T 8,
  T 5,
  T 3,
  T 12,
  T 12,
  T 10,
  T 6,
  T 4,
  T 4,
  T 25,
  T 14,
  T 27,
  T 13,
  T 18,
  T 14,
  T 19,
  T 1,
  T 5,
  T 10,
  W 43 (N 8796109441523 2 [(L 2,1),(L 13,1),(N 338311901597 2 [(L 2,2),(L 37,1),(L 4603,1),(N 496609 37 [(L 2,5),(L 3,1),(L 7,1),(L 739,1)],1)],1)]),
  T 4,
  T 25,
  T 14,
  T 11,
  T 4,
  W 30 (N 1090270199 7 [(L 2,1),(L 19,1),(N 28691321 3 [(L 2,3),(L 5,1),(L 7,1),(L 43,1),(L 2383,1)],1)]),
  T 18,
  T 8,
  T 12,
  T 5,
  T 22,
  T 7,
  T 12,
  T 2,
  W 38 (N 274894441069 7 [(L 2,2),(L 3,1),(L 13,1),(L 19013,1),(N 92681 3 [(L 2,3),(L 5,1),(L 7,1),(L 331,1)],1)]),
  T 15,
  T 4,
  T 13,
  T 2,
  T 7]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def rs5794 : List Row := [
  T 13,
  T 5,
  W 54 (N 18014398525970137 10 [(L 2,3),(L 3,2),(L 15607,1),(N 16031266709 2 [(L 2,2),(L 23,2),(L 43,1),(N 176191 3 [(L 2,1),(L 3,1),(L 5,1),(L 7,1),(L 839,1)],1)],1)]),
  W 43 (N 8796109579343 5 [(L 2,1),(N 157243 3 [(L 2,1),(L 3,1),(L 73,1),(L 359,1)],1),(N 27969797 2 [(L 2,2),(L 53,1),(N 131933 2 [(L 2,2),(L 32983,1)],1)],1)]),
  W 28 (N 285084791 31 [(L 2,1),(L 5,1),(L 29,1),(L 347,1),(L 2833,1)]),
  T 10,
  T 7,
  T 11,
  T 13,
  W 58 (N 288230376168217129 7 [(L 2,3),(L 3,1),(L 31,1),(L 14767,1),(N 26234605511 7 [(L 2,1),(L 5,1),(N 2623460551 3 [(L 2,1),(L 3,1),(L 5,2),(L 61,1),(L 163,1),(L 1759,1)],1)],1)]),
  W 35 (N 34376381933 2 [(L 2,2),(N 8594095483 17 [(L 2,1),(L 3,2),(L 7,1),(N 68207107 2 [(L 2,1),(L 3,1),(L 11,1),(N 1033441 7 [(L 2,5),(L 3,1),(L 5,1),(L 2153,1)],1)],1)],1)]),
  T 3,
  T 5,
  T 9,
  T 6,
  T 4,
  T 8,
  T 6,
  T 2,
  T 11,
  T 21,
  T 10,
  T 22,
  T 3,
  T 4,
  T 2,
  T 10,
  T 12,
  T 4,
  T 14,
  T 14,
  W 39 (N 549772555679 7 [(L 2,1),(L 911,1),(N 301741249 11 [(L 2,6),(L 3,1),(N 1571569 7 [(L 2,4),(L 3,1),(L 29,1),(L 1129,1)],1)],1)]),
  W 32 (N 4311755411 2 [(L 2,1),(L 5,1),(L 37,1),(L 89,1),(L 127,1),(L 1031,1)]),
  T 10,
  T 3,
  T 3,
  T 1,
  W 34 (N 17196674687 5 [(L 2,1),(L 191,1),(L 3671,1),(L 12263,1)]),
  W 38 (N 274894695059 2 [(L 2,1),(L 1567,1),(N 87713687 5 [(L 2,1),(L 181,1),(L 337,1),(L 719,1)],1)]),
  T 8,
  T 12,
  T 6,
  T 6,
  T 15,
  T 4,
  T 1,
  T 3,
  W 28 (N 285333847 3 [(L 2,1),(L 3,1),(L 7,1),(N 6793663 3 [(L 2,1),(L 3,1),(L 47,1),(L 24091,1)],1)])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def rs5842 : List Row := [
  T 12,
  T 5,
  W 34 (N 17196750139 2 [(L 2,1),(L 3,1),(L 613,1),(N 4675571 10 [(L 2,1),(L 5,1),(N 467557 2 [(L 2,2),(L 3,1),(L 47,1),(L 829,1)],1)],1)]),
  T 7,
  T 4,
  T 21,
  T 7,
  T 8,
  T 1,
  T 22,
  W 159 (N 730750818665451459101842416358141509827982479459 2 [(L 2,1),(L 199,1),(N 116438461 6 [(L 2,2),(L 3,1),(L 5,1),(L 19,1),(N 102139 3 [(L 2,1),(L 3,1),(L 29,1),(L 587,1)],1)],1),(N 600563521 14 [(L 2,6),(L 3,2),(L 5,1),(N 208529 3 [(L 2,4),(L 13033,1)],1)],1),(N 26256137183754988217957107091 2 [(L 2,1),(L 5,1),(L 179,1),(L 331,1),(L 9041,1),(N 4901548890084904501 2 [(L 2,2),(L 3,1),(L 5,3),(L 31,1),(L 307,1),(N 573479 7 [(L 2,1),(L 17,1),(L 101,1),(L 167,1)],1),(N 598721 3 [(L 2,6),(L 5,1),(L 1871,1)],1)],1)],1)]),
  T 15,
  T 8,
  T 26,
  T 26,
  T 7,
  T 8,
  T 10,
  T 10,
  W 32 (N 4311958831 3 [(L 2,1),(L 3,1),(L 5,1),(N 143731961 3 [(L 2,3),(L 5,1),(L 19,1),(L 379,1),(L 499,1)],1)]),
  T 16,
  T 5,
  T 2,
  T 4,
  T 24,
  W 149 (N 713623846352979940529142984724747568207723933 2 [(L 2,2),(N 658219 3 [(L 2,1),(L 3,1),(L 11,1),(L 9973,1)],1),(N 62685824623 7 [(L 2,1),(L 3,1),(L 13003,1),(N 803479 3 [(L 2,1),(L 3,1),(L 13,1),(L 10301,1)],1)],1),(N 4323839900629368047912357659 2 [(L 2,1),(L 3,1),(N 8010332906629 2 [(L 2,2),(L 3,1),(L 13,1),(L 11093,1),(N 4628891 2 [(L 2,1),(L 5,1),(L 7,1),(L 89,1),(L 743,1)],1)],1),(N 89963799487267 2 [(L 2,1),(L 3,1),(N 14993966581211 2 [(L 2,1),(L 5,1),(N 1499396658121 7 [(L 2,3),(L 3,3),(L 5,1),(L 59,1),(L 2179,1),(L 10799,1)],1)],1)],1)],1)]),
  T 19,
  T 11,
  T 24,
  T 2,
  T 7,
  T 4,
  T 9,
  W 97 (N 158456325028528675187104596203 2 [(L 2,1),(L 7,1),(N 343801 7 [(L 2,3),(L 3,2),(L 5,2),(L 191,1)],1),(N 7890143 7 [(L 2,1),(L 13,1),(L 17,1),(L 17851,1)],1),(N 4172434558083301 2 [(L 2,2),(L 3,1),(L 5,2),(L 277,1),(L 2647,1),(N 18968569 17 [(L 2,3),(L 3,1),(L 37,1),(L 41,1),(L 521,1)],1)],1)]),
  T 26,
  T 3,
  T 16,
  T 14,
  T 7,
  T 24,
  T 12,
  T 25,
  T 7,
  T 27,
  T 1,
  T 2,
  T 3,
  T 4]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def rs5890 : List Row := [
  T 4,
  T 6,
  T 3,
  W 40 (N 1099528759507 2 [(L 2,1),(L 3,1),(L 26347,1),(N 6955433 3 [(L 2,3),(L 11,1),(N 79039 6 [(L 2,1),(L 3,2),(L 4391,1)],1)],1)]),
  T 8,
  T 21,
  T 19,
  T 11,
  T 4,
  T 13,
  T 6,
  T 12,
  T 16,
  T 9,
  T 10,
  T 7,
  T 4,
  T 1,
  T 6,
  T 24,
  T 1,
  T 5,
  T 18,
  T 3,
  T 5,
  T 9,
  T 6,
  T 7,
  T 5,
  T 1,
  T 6,
  T 15,
  T 4,
  T 5,
  T 10,
  T 19,
  T 4,
  T 2,
  W 39 (N 549773156993 3 [(L 2,7),(L 127,1),(L 631,1),(L 53597,1)]),
  T 19,
  T 5,
  T 2,
  T 2,
  T 4,
  T 1,
  T 18,
  T 3,
  T 7]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def rs5938 : List Row := [
  T 12,
  T 9,
  T 18,
  T 12,
  T 4,
  T 13,
  T 2,
  W 144 (N 22300745198530623141535718272648361522809117 2 [(L 2,2),(L 3,1),(L 313,1),(N 5937365601312732465797582074720011055061 3 [(L 2,2),(L 5,1),(L 127,1),(N 2337545512327847427479363021543311439 23 [(L 2,1),(N 1168772756163923713739681510771655719 11 [(L 2,1),(L 43,1),(N 13590380885627019927205598962461113 3 [(L 2,3),(L 59,1),(N 1424023 3 [(L 2,1),(L 3,1),(L 17,1),(L 23,1),(L 607,1)],1),(N 1629077 2 [(L 2,2),(L 17,1),(L 23957,1)],1),(N 12411692684851673351 19 [(L 2,1),(L 5,2),(L 6451,1),(N 38479902913817 5 [(L 2,3),(L 7,1),(L 13,1),(L 43,1),(N 1229232779 2 [(L 2,1),(L 19,1),(N 32348231 11 [(L 2,1),(L 5,1),(N 3234823 3 [(L 2,1),(L 3,1),(L 47,1),(L 11471,1)],1)],1)],1)],1)],1)],1)],1)],1)],1)]),
  T 1,
  T 17,
  T 14,
  T 7,
  W 41 (N 2199040716647 5 [(L 2,1),(N 1099520358323 2 [(L 2,1),(L 97,1),(L 2003,1),(N 2829571 3 [(L 2,1),(L 3,1),(L 5,1),(L 257,1),(L 367,1)],1)],1)]),
  T 5,
  W 87 (N 154742504910672534379592573 2 [(L 2,2),(L 7,1),(L 757,1),(N 3085793 3 [(L 2,5),(N 96431 11 [(L 2,1),(L 5,1),(L 9643,1)],1)],1),(N 2365859350455749 2 [(L 2,2),(L 7,2),(L 61,1),(N 197880507733 2 [(L 2,2),(L 3,1),(N 16490042311 7 [(L 2,1),(L 3,1),(L 5,1),(L 7,1),(N 78524011 2 [(L 2,1),(L 3,2),(L 5,1),(L 283,1),(L 3083,1)],1)],1)],1)],1)]),
  T 19,
  T 12,
  T 18,
  T 7,
  T 15,
  T 13,
  T 1,
  T 3,
  T 7,
  T 16,
  T 6,
  T 7,
  T 7,
  T 16,
  T 9,
  T 6,
  T 12,
  T 12,
  T 25,
  T 2,
  T 12,
  T 4,
  T 9,
  T 2,
  W 40 (N 1099529254729 21 [(L 2,3),(L 3,2),(L 79,1),(N 193306831 3 [(L 2,1),(L 3,1),(L 5,1),(L 17,1),(N 379033 5 [(L 2,3),(L 3,1),(L 17,1),(L 929,1)],1)],1)]),
  T 12,
  T 2,
  T 7,
  T 12,
  T 1,
  T 5,
  T 14,
  T 27]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def rs5986 : List Row := [
  T 1,
  T 2,
  T 6,
  W 28 (N 286205197 2 [(L 2,2),(L 3,1),(N 23850433 5 [(L 2,6),(L 3,2),(L 47,1),(L 881,1)],1)]),
  T 12,
  T 13,
  T 19,
  T 3,
  T 4,
  T 10,
  T 3,
  W 31 (N 2165283209 3 [(L 2,3),(L 11,1),(L 263,1),(N 93557 2 [(L 2,2),(L 19,1),(L 1231,1)],1)]),
  T 4,
  W 29 (N 554694347 2 [(L 2,1),(L 31,1),(L 103,1),(N 86861 2 [(L 2,2),(L 5,1),(L 43,1),(L 101,1)],1)]),
  T 19,
  T 8,
  W 33 (N 8607752057 3 [(L 2,3),(N 1075969007 5 [(L 2,1),(L 7,1),(L 53,1),(L 83,1),(L 17471,1)],1)]),
  T 13,
  T 7,
  T 8,
  T 1,
  W 29 (N 554742143 5 [(L 2,1),(L 107,1),(N 2592253 7 [(L 2,2),(L 3,2),(L 13,1),(L 29,1),(L 191,1)],1)]),
  W 46 (N 70368761953367 5 [(L 2,1),(L 13591,1),(N 440347 2 [(L 2,1),(L 3,1),(L 79,1),(L 929,1)],1),(L 5879,1)]),
  T 3,
  T 5,
  T 6,
  T 15,
  T 7,
  T 8,
  T 18,
  T 7,
  W 32 (N 4312880401 13 [(L 2,4),(L 3,1),(L 5,2),(N 3594067 5 [(L 2,1),(L 3,1),(L 7,1),(L 83,1),(L 1031,1)],1)]),
  T 24,
  T 14,
  T 3,
  T 3,
  T 4,
  T 18,
  T 27,
  T 24,
  T 12,
  T 1,
  T 18,
  T 8,
  T 4,
  T 1,
  T 10,
  W 28 (N 286468471 3 [(L 2,1),(L 3,2),(L 5,1),(L 433,1),(L 7351,1)])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def rs6034 : List Row := [
  T 4,
  T 6,
  T 3,
  T 11,
  T 8,
  T 1,
  T 10,
  T 23,
  .except,
  W 125 (N 42535295865117307932921825928988540753 3 [(L 2,4),(L 17,1),(L 149,1),(N 25080821903 5 [(L 2,1),(L 19,1),(N 660021629 2 [(L 2,2),(L 7,1),(L 269,1),(N 87629 2 [(L 2,2),(L 19,1),(L 1153,1)],1)],1)],1),(N 41845862265520747987103 5 [(L 2,1),(L 11,1),(L 31193,1),(N 60977932498726037 2 [(L 2,2),(L 173,1),(N 88118399564633 3 [(L 2,3),(L 239,1),(L 16073,1),(N 2867357 2 [(L 2,2),(L 17,1),(L 149,1),(L 283,1)],1)],1)],1)],1)]),
  T 23,
  T 4,
  T 1,
  W 58 (N 288230376169648799 19 [(L 2,1),(N 144115188084824399 11 [(L 2,1),(L 13,1),(L 89,1),(N 110681 3 [(L 2,3),(L 5,1),(L 2767,1)],1),(N 562695347 2 [(L 2,1),(L 67,1),(L 83,1),(L 50593,1)],1)],1)]),
  T 6,
  T 8,
  T 9,
  T 13,
  T 22,
  T 11,
  W 60 (N 1152921504624813991 6 [(L 2,1),(L 3,2),(L 5,1),(L 11,1),(L 103,1),(L 659,1),(N 17157021913 5 [(L 2,3),(L 3,3),(L 7219,1),(L 11003,1)],1)]),
  T 6,
  T 6,
  T 8,
  T 4,
  T 10,
  T 6,
  T 7,
  T 20,
  T 9,
  T 2,
  T 15,
  T 8,
  T 1,
  T 15,
  T 4,
  W 28 (N 286691359 11 [(L 2,1),(L 3,1),(N 47781893 2 [(L 2,2),(L 41,1),(L 47,1),(L 6199,1)],1)]),
  T 21,
  T 15,
  T 4,
  T 12,
  T 18,
  T 7,
  T 4,
  T 9,
  T 14,
  T 6,
  T 3]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def rs6082 : List Row := [
  T 1,
  T 14,
  T 10,
  T 8,
  T 12,
  T 1,
  T 11,
  W 47 (N 140737506611231 17 [(L 2,1),(L 5,1),(L 22637,1),(N 621714479 7 [(L 2,1),(L 7,1),(L 11,1),(L 37,1),(N 109111 3 [(L 2,1),(L 3,1),(L 5,1),(L 3637,1)],1)],1)]),
  T 8,
  T 13,
  T 15,
  T 4,
  T 12,
  W 65 (N 36893488147437286697 3 [(L 2,3),(L 59809,1),(N 1205707 2 [(L 2,1),(L 3,1),(L 23,1),(L 8737,1)],1),(N 63951599 31 [(L 2,1),(L 353,1),(N 90583 5 [(L 2,1),(L 3,1),(L 31,1),(L 487,1)],1)],1)]),
  T 26,
  T 12,
  T 5,
  T 1,
  T 10,
  T 3,
  T 13,
  T 25,
  T 2,
  T 7,
  W 32 (N 4313417071 3 [(L 2,1),(L 3,1),(L 5,1),(L 823,1),(N 174703 3 [(L 2,1),(L 3,1),(L 11,1),(L 2647,1)],1)]),
  T 17,
  T 3,
  T 11,
  T 4,
  T 2,
  T 7,
  T 3,
  T 4,
  T 5,
  T 15,
  T 4,
  W 29 (N 555411917 2 [(L 2,2),(N 138852979 2 [(L 2,1),(L 3,1),(L 11,1),(L 23,2),(L 41,1),(L 97,1)],1)]),
  T 21,
  W 46 (N 70368762627439 3 [(L 2,1),(L 3,1),(L 11,1),(N 361723 2 [(L 2,1),(L 3,1),(L 19,2),(L 167,1)],1),(N 2947541 2 [(L 2,2),(L 5,1),(N 147377 3 [(L 2,4),(L 61,1),(L 151,1)],1)],1)]),
  T 4,
  T 8,
  T 13,
  T 22,
  T 27,
  T 16,
  T 13,
  T 11,
  T 3]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def rs6130 : List Row := [
  T 4,
  T 26,
  T 7,
  T 7,
  T 8,
  T 25,
  T 11,
  T 15,
  T 12,
  T 1,
  T 27,
  T 7,
  T 1,
  T 5,
  W 39 (N 549774452453 2 [(L 2,2),(L 5087,1),(N 27018599 11 [(L 2,1),(N 13509299 2 [(L 2,1),(L 11,1),(L 167,1),(L 3677,1)],1)],1)]),
  T 12,
  T 8,
  T 1,
  T 11,
  T 11,
  T 4,
  T 1,
  W 71 (N 2361183241434841099169 6 [(L 2,5),(L 43,1),(L 59,1),(N 96013 2 [(L 2,2),(L 3,3),(L 7,1),(L 127,1)],1),(N 92401 34 [(L 2,4),(L 3,1),(L 5,2),(L 7,1),(L 11,1)],1),(N 3278329 7 [(L 2,3),(L 3,1),(L 23,1),(L 5939,1)],1)]),
  T 8,
  T 1,
  W 86 (N 77371252455336267199614679 6 [(L 2,1),(L 3,2),(L 11,1),(L 5743,1),(N 68041772817269215927 3 [(L 2,1),(L 3,1),(L 13,1),(L 37,1),(L 23677,1),(N 294353 3 [(L 2,4),(L 18397,1)],1),(N 3382861 10 [(L 2,2),(L 3,1),(L 5,1),(L 13,1),(L 4337,1)],1)],1)]),
  T 7,
  T 11,
  T 4,
  T 1,
  T 6,
  T 23,
  T 1,
  T 13,
  T 10,
  T 19,
  T 4,
  T 2,
  T 6,
  T 4,
  T 5,
  T 6,
  T 2,
  T 27,
  T 12,
  T 1,
  T 2,
  T 3]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def rs6178 : List Row := [
  T 5,
  T 5,
  T 10,
  T 8,
  W 48 (N 281474995526701 2 [(L 2,2),(L 3,1),(L 5,2),(N 938249985089 3 [(L 2,6),(L 13,1),(N 1127704309 2 [(L 2,2),(L 3,1),(L 701,1),(N 134059 10 [(L 2,1),(L 3,1),(L 22343,1)],1)],1)],1)]),
  W 46 (N 70368763012117 2 [(L 2,2),(L 3,1),(N 241873 10 [(L 2,4),(L 3,1),(L 5039,1)],1),(N 24244391 13 [(L 2,1),(L 5,1),(N 2424439 3 [(L 2,1),(L 3,3),(L 17,1),(L 19,1),(L 139,1)],1)],1)]),
  T 7,
  T 3,
  T 12,
  T 13,
  T 27,
  T 3,
  T 1,
  T 5,
  T 3,
  W 31 (N 2166471851 2 [(L 2,1),(L 5,2),(N 43329437 2 [(L 2,2),(L 67,1),(L 107,1),(L 1511,1)],1)]),
  T 4,
  T 9,
  T 6,
  T 3,
  T 9,
  W 30 (N 1092773189 2 [(L 2,2),(L 13,1),(L 31,1),(L 79,1),(L 8581,1)]),
  T 15,
  T 4,
  T 4,
  W 78 (N 302231454903657312437419 3 [(L 2,1),(L 3,1),(L 7,1),(N 7195987021515650296129 19 [(L 2,6),(L 3,2),(L 5419,1),(N 2305412995656887 5 [(L 2,1),(L 37,1),(L 2039,1),(N 15279171001 14 [(L 2,3),(L 3,1),(L 5,3),(L 59,1),(N 86323 2 [(L 2,1),(L 3,1),(L 14387,1)],1)],1)],1)],1)]),
  T 7,
  T 4,
  T 5,
  T 13,
  T 19,
  T 11,
  T 21,
  W 37 (N 137458015697 3 [(L 2,4),(L 4789,1),(N 1793929 13 [(L 2,3),(L 3,1),(N 74747 2 [(L 2,1),(L 7,1),(L 19,1),(L 281,1)],1)],1)]),
  T 2,
  T 12,
  W 32 (N 4314078949 2 [(L 2,2),(L 3,1),(L 53,1),(N 6783143 5 [(L 2,1),(L 397,1),(L 8543,1)],1)]),
  T 6,
  T 2,
  T 4,
  T 20,
  T 1,
  T 6,
  T 4,
  T 9,
  T 14,
  T 3,
  T 12]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def rs6226 : List Row := [
  T 1,
  T 10,
  T 14,
  T 19,
  T 4,
  T 1,
  T 2,
  T 3,
  T 4,
  .except,
  T 22,
  T 19,
  T 13,
  T 21,
  T 3,
  T 8,
  T 12,
  W 37 (N 137458213793 3 [(L 2,5),(L 191,1),(L 1063,1),(L 21157,1)]),
  T 14,
  T 3,
  T 12,
  W 53 (N 9007199273926907 2 [(L 2,1),(L 13,1),(N 143977 5 [(L 2,3),(L 3,1),(L 7,1),(L 857,1)],1),(N 2406153353 3 [(L 2,3),(L 269,1),(N 1118101 2 [(L 2,2),(L 3,1),(L 5,2),(L 3727,1)],1)],1)]),
  W 39 (N 549775092833 5 [(L 2,5),(L 7,1),(L 57991,1),(L 42323,1)]),
  T 15,
  T 8,
  W 34 (N 17199197837 2 [(L 2,2),(L 487,1),(N 8829157 6 [(L 2,2),(L 3,1),(L 7,1),(L 89,1),(L 1181,1)],1)]),
  T 2,
  T 4,
  T 4,
  T 1,
  T 11,
  T 12,
  T 16,
  T 2,
  W 39 (N 549775167419 2 [(L 2,1),(N 274887583709 2 [(L 2,2),(N 68721895927 5 [(L 2,1),(L 3,2),(L 89,1),(L 8123,1),(L 5281,1)],1)],1)]),
  T 3,
  T 8,
  T 5,
  T 7,
  T 12,
  T 8,
  T 2,
  T 11,
  T 3,
  W 32 (N 4314426737 3 [(L 2,4),(L 17,1),(L 31,1),(L 37,1),(L 13829,1)]),
  T 1,
  T 3,
  T 4]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def rs6274 : List Row := [
  T 24,
  T 26,
  T 6,
  T 11,
  T 9,
  T 9,
  T 6,
  T 11,
  T 1,
  T 17,
  T 2,
  T 7,
  T 4,
  W 30 (N 1093319977 5 [(L 2,3),(L 3,1),(L 7,1),(L 1237,1),(L 5261,1)]),
  T 3,
  T 11,
  T 12,
  W 73 (N 9444732965739309762263 5 [(L 2,1),(L 41,1),(N 115179670313894021491 14 [(L 2,1),(L 3,2),(L 5,1),(L 353,1),(L 10957,1),(N 330877285841 3 [(L 2,4),(L 5,1),(L 23473,1),(N 176201 6 [(L 2,3),(L 5,2),(L 881,1)],1)],1)],1)]),
  W 47 (N 140737507858463 5 [(L 2,1),(L 43,1),(L 191,1),(L 349,1),(L 727,1),(L 33769,1)]),
  T 4,
  T 4,
  T 1,
  T 3,
  T 4,
  T 12,
  T 5,
  W 30 (N 1093401409 31 [(L 2,6),(L 3,1),(L 11,1),(L 67,1),(L 7727,1)]),
  T 19,
  T 8,
  T 13,
  T 11,
  T 3,
  T 12,
  T 2,
  W 39 (N 549775467203 2 [(L 2,1),(L 13,1),(L 47,1),(L 173,1),(N 2600567 5 [(L 2,1),(N 1300283 2 [(L 2,1),(L 23,2),(L 1229,1)],1)],1)]),
  T 3,
  T 5,
  W 146 (N 89202980794122492566142873090593446042928359 3 [(L 2,1),(L 3,1),(N 715101139 3 [(L 2,1),(L 3,2),(L 19,1),(L 73,1),(L 28643,1)],1),(N 11817060448038667 23 [(L 2,1),(L 3,1),(N 1969510074673111 6 [(L 2,1),(L 3,1),(L 5,1),(N 65650335822437 2 [(L 2,2),(L 89,1),(L 383,1),(L 521,1),(L 619,1),(L 1493,1)],1)],1)],1),(N 1759345723510951361 3 [(L 2,6),(L 5,1),(L 1213,1),(N 4532527111271 11 [(L 2,1),(L 5,1),(L 2741,1),(N 165360347 2 [(L 2,1),(N 82680173 2 [(L 2,2),(L 19,1),(N 1087897 5 [(L 2,3),(L 3,1),(L 45329,1)],1)],1)],1)],1)],1)]),
  T 2,
  T 8,
  T 8,
  T 1,
  T 7,
  T 15,
  T 8,
  T 2,
  T 15,
  T 3]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def rs6322 : List Row := [
  T 1,
  T 17,
  T 3,
  T 19,
  T 5,
  T 1,
  T 7,
  T 24,
  T 9,
  T 2,
  T 3,
  T 15,
  T 13,
  W 30 (N 1093621489 17 [(L 2,4),(L 3,1),(N 22783781 2 [(L 2,2),(L 5,1),(L 211,1),(L 5399,1)],1)]),
  T 22,
  T 11,
  T 12,
  T 1,
  T 18,
  T 4,
  T 8,
  T 26,
  T 15,
  T 15,
  T 1,
  W 81 (N 2417851639229258369046863 5 [(L 2,1),(L 139,2),(N 62570561545190682911 7 [(L 2,1),(L 5,1),(N 888541 18 [(L 2,2),(L 3,1),(L 5,1),(L 59,1),(L 251,1)],1),(N 160253 2 [(L 2,2),(L 40063,1)],1),(N 43942667 2 [(L 2,1),(N 21971333 2 [(L 2,2),(N 5492833 7 [(L 2,5),(L 3,1),(L 29,1),(L 1973,1)],1)],1)],1)],1)]),
  W 98 (N 316912650057057350374195335719 7 [(L 2,1),(L 4463,1),(N 2329577 3 [(L 2,3),(L 73,1),(L 3989,1)],1),(N 15240724855075023509 2 [(L 2,2),(L 139,1),(N 7170013 6 [(L 2,2),(L 3,3),(L 197,1),(L 337,1)],1),(N 3823058011 2 [(L 2,1),(L 3,1),(L 5,1),(L 53,1),(L 1151,1),(L 2089,1)],1)],1)]),
  T 4,
  T 9,
  T 2,
  T 2,
  T 8,
  T 1,
  T 18,
  T 11,
  T 3,
  T 16,
  T 2,
  T 6,
  T 12,
  T 12,
  T 9,
  T 19,
  T 15,
  T 1,
  T 18,
  T 23,
  T 15]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def rs6370 : List Row := [
  T 16,
  T 14,
  T 15,
  T 4,
  T 12,
  T 1,
  T 6,
  T 20,
  T 13,
  T 1,
  T 10,
  T 4,
  T 24,
  T 17,
  T 10,
  T 7,
  T 8,
  T 18,
  T 11,
  T 11,
  T 12,
  W 46 (N 70368764310349 2 [(L 2,2),(L 3,1),(L 7,1),(L 47,1),(L 137,1),(L 631,1),(N 206183 5 [(L 2,1),(N 103091 6 [(L 2,1),(L 5,1),(L 13,2),(L 61,1)],1)],1)]),
  T 27,
  T 3,
  T 12,
  W 30 (N 1094001619 2 [(L 2,1),(L 3,1),(L 36709,1),(L 4967,1)]),
  T 2,
  T 20,
  T 8,
  T 9,
  T 11,
  T 3,
  T 8,
  T 13,
  T 14,
  T 4,
  T 17,
  W 38 (N 274898192209 17 [(L 2,4),(L 3,1),(L 79,1),(L 2357,1),(L 30757,1)]),
  T 3,
  T 12,
  T 12,
  T 21,
  T 2,
  T 16,
  T 8,
  T 10,
  T 22,
  T 3]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def rs6418 : List Row := [
  T 13,
  T 9,
  T 15,
  T 11,
  W 28 (N 288880271 7 [(L 2,1),(L 5,1),(L 7,1),(N 4126861 10 [(L 2,2),(L 3,2),(L 5,1),(L 101,1),(L 227,1)],1)]),
  T 18,
  T 2,
  T 12,
  T 1,
  T 1,
  T 11,
  T 7,
  T 24,
  T 2,
  T 10,
  T 4,
  T 5,
  T 9,
  T 23,
  T 16,
  T 24,
  T 10,
  T 23,
  T 4,
  T 8,
  T 6,
  W 30 (N 1094314729 29 [(L 2,3),(L 3,1),(L 13,1),(L 19,1),(L 367,1),(L 503,1)]),
  T 7,
  T 8,
  T 9,
  T 7,
  T 4,
  T 4,
  T 5,
  T 2,
  T 15,
  T 1,
  T 9,
  T 3,
  T 11,
  T 4,
  T 2,
  T 18,
  T 24,
  T 13,
  T 17,
  T 23,
  T 8]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def rs6466 : List Row := [
  T 5,
  T 17,
  T 7,
  T 8,
  T 8,
  T 13,
  T 7,
  T 20,
  T 4,
  T 6,
  T 15,
  T 7,
  T 5,
  T 9,
  T 6,
  T 4,
  T 12,
  T 6,
  T 23,
  T 3,
  T 1,
  T 10,
  T 15,
  T 7,
  T 8,
  T 17,
  W 51 (N 2251799834431709 2 [(L 2,2),(L 11,1),(N 51177268964357 2 [(L 2,2),(L 29,1),(L 487,1),(N 905920643 5 [(L 2,1),(L 11,1),(L 23,1),(N 1790357 2 [(L 2,2),(L 37,1),(L 12097,1)],1)],1)],1)]),
  T 8,
  T 4,
  T 6,
  T 7,
  T 3,
  T 9,
  T 2,
  T 11,
  T 16,
  T 1,
  T 6,
  T 2,
  T 7,
  W 33 (N 8610887693 2 [(L 2,2),(L 11,1),(L 823,1),(N 237791 7 [(L 2,1),(L 5,1),(L 7,1),(L 43,1),(L 79,1)],1)]),
  T 13,
  T 6,
  T 15,
  W 45 (N 35184392990177 3 [(L 2,5),(L 55163,1),(N 19932061 2 [(L 2,2),(L 3,1),(L 5,1),(N 332201 3 [(L 2,3),(L 5,2),(L 11,1),(L 151,1)],1)],1)]),
  T 1,
  T 23,
  T 12]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def rs6514 : List Row := [
  T 4,
  T 6,
  T 6,
  W 31 (N 2168520989 2 [(L 2,2),(L 601,1),(N 902047 3 [(L 2,1),(L 3,1),(L 149,1),(L 1009,1)],1)]),
  W 28 (N 289498751 11 [(L 2,1),(L 5,4),(N 231599 7 [(L 2,1),(L 43,1),(L 2693,1)],1)]),
  T 9,
  T 23,
  T 8,
  T 20,
  T 13,
  T 10,
  W 36 (N 68740533541 19 [(L 2,2),(L 3,2),(L 5,1),(L 7,1),(L 1321,1),(L 41299,1)]),
  T 4,
  T 22,
  T 6,
  T 4,
  W 28 (N 289576709 2 [(L 2,2),(L 17,1),(L 83,1),(L 51307,1)]),
  T 1,
  T 10,
  T 12,
  T 12,
  T 1,
  T 2,
  T 7,
  T 8,
  T 5,
  T 10,
  T 16,
  W 32 (N 4316160601 37 [(L 2,3),(L 3,3),(L 5,2),(L 17,1),(L 47017,1)]),
  T 14,
  T 10,
  T 8,
  T 13,
  T 13,
  T 3,
  T 3,
  T 5,
  T 6,
  T 7,
  T 4,
  T 4,
  T 26,
  T 26,
  T 11,
  T 4,
  T 22,
  T 10,
  T 7]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def rs6562 : List Row := [
  T 13,
  T 18,
  T 2,
  T 12,
  T 4,
  T 1,
  T 23,
  T 4,
  T 1,
  W 42 (N 4398067828289 3 [(L 2,6),(L 787,1),(N 87318691 2 [(L 2,1),(L 3,1),(L 5,1),(L 157,1),(L 18539,1)],1)]),
  W 75 (N 37778931862957182818321 3 [(L 2,4),(L 5,1),(L 733,1),(N 9751451 2 [(L 2,1),(L 5,2),(N 195029 2 [(L 2,2),(L 48757,1)],1)],1),(N 66067286563 2 [(L 2,1),(L 3,2),(L 59,1),(L 439,1),(N 141709 6 [(L 2,2),(L 3,1),(L 7,2),(L 241,1)],1)],1)]),
  T 3,
  T 13,
  T 10,
  T 3,
  T 16,
  T 12,
  T 10,
  T 6,
  T 3,
  T 21,
  T 6,
  T 10,
  T 3,
  T 16,
  T 2,
  T 3,
  T 8,
  W 48 (N 281474998112809 13 [(L 2,3),(L 3,3),(N 193093 2 [(L 2,2),(L 3,1),(L 16091,1)],1),(N 6748691 2 [(L 2,1),(L 5,1),(L 13,1),(L 51913,1)],1)]),
  T 13,
  T 18,
  T 8,
  T 8,
  T 25,
  T 3,
  T 7,
  T 8,
  T 10,
  T 7,
  T 11,
  T 24,
  T 13,
  T 10,
  T 4,
  T 1,
  T 1,
  T 11,
  T 4]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def rs6610 : List Row := [
  T 12,
  T 2,
  T 18,
  T 12,
  T 12,
  T 9,
  T 6,
  T 11,
  T 9,
  T 10,
  T 3,
  T 4,
  T 1,
  T 9,
  T 2,
  T 19,
  T 4,
  T 13,
  W 31 (N 2169247151 7 [(L 2,1),(L 5,2),(L 7,2),(L 109,1),(L 8123,1)]),
  T 11,
  T 1,
  .except,
  T 11,
  T 24,
  T 5,
  T 18,
  T 3,
  T 7,
  T 20,
  T 1,
  T 10,
  T 4,
  T 13,
  T 6,
  T 10,
  T 3,
  T 4,
  T 17,
  T 15,
  T 20,
  T 21,
  T 1,
  T 2,
  T 4,
  T 4,
  T 5,
  T 26,
  T 27]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def rs6658 : List Row := [
  T 4,
  T 9,
  T 7,
  T 7,
  T 20,
  T 13,
  T 7,
  T 15,
  T 13,
  T 2,
  T 11,
  T 12,
  T 12,
  T 6,
  T 22,
  T 11,
  T 24,
  T 6,
  T 26,
  T 8,
  T 4,
  T 5,
  W 99 (N 633825300114114700748373260759 11 [(L 2,1),(L 11,1),(L 13,1),(L 127,1),(L 4229,1),(N 4126312651901810469791 23 [(L 2,1),(L 5,1),(L 1667,1),(N 247529253263455937 3 [(L 2,6),(L 223,1),(L 967,1),(L 34471,1),(N 520309 6 [(L 2,2),(L 3,2),(L 97,1),(L 149,1)],1)],1)],1)]),
  T 3,
  T 12,
  W 33 (N 8612049167 5 [(L 2,1),(L 7,1),(N 615146369 3 [(L 2,7),(N 4805831 7 [(L 2,1),(L 5,1),(N 480583 5 [(L 2,1),(L 3,2),(L 26699,1)],1)],1)],1)]),
  T 15,
  T 4,
  T 5,
  T 18,
  T 11,
  T 3,
  T 1,
  T 1,
  T 23,
  T 27,
  T 1,
  T 5,
  T 3,
  T 4,
  T 8,
  T 2,
  T 6,
  T 4,
  W 40 (N 1099533822229 2 [(L 2,2),(L 3,2),(N 30542606173 5 [(L 2,2),(L 3,4),(L 13,1),(L 19,1),(L 79,1),(L 4831,1)],1)]),
  T 18,
  T 2,
  T 12]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def rs6706 : List Row := [
  T 25,
  T 9,
  T 15,
  T 12,
  T 5,
  T 2,
  T 7,
  T 15,
  T 8,
  T 17,
  T 15,
  T 3,
  T 20,
  W 34 (N 17202217139 2 [(L 2,1),(L 1229,1),(N 6998461 2 [(L 2,2),(L 3,1),(L 5,1),(L 7,1),(L 19,1),(L 877,1)],1)]),
  T 3,
  T 7,
  T 4,
  T 13,
  T 7,
  T 27,
  T 4,
  W 29 (N 559305863 5 [(L 2,1),(L 103,1),(L 823,1),(L 3299,1)]),
  T 3,
  T 3,
  T 1,
  W 41 (N 2199045636947 2 [(L 2,1),(N 1099522818473 5 [(L 2,3),(L 13,1),(L 43,1),(L 1223,1),(N 201037 5 [(L 2,2),(L 3,1),(L 11,1),(L 1523,1)],1)],1)]),
  W 63 (N 9223372036877016923 2 [(L 2,1),(N 145931 2 [(L 2,1),(L 5,1),(L 14593,1)],1),(N 31601825646631 3 [(L 2,1),(L 3,1),(L 5,1),(L 17,2),(L 17977,1),(N 202757 2 [(L 2,2),(L 173,1),(L 293,1)],1)],1)]),
  T 12,
  T 9,
  T 18,
  T 22,
  T 11,
  T 9,
  T 5,
  T 6,
  T 4,
  T 24,
  T 9,
  T 10,
  T 4,
  T 12,
  T 18,
  T 23,
  T 3,
  T 1,
  T 13,
  T 10,
  T 4]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def rs6754 : List Row := [
  T 5,
  W 66 (N 73786976294860581169 19 [(L 2,4),(L 3,1),(L 13,1),(L 5407,1),(N 86323 2 [(L 2,1),(L 3,1),(L 14387,1)],1),(N 253344937 10 [(L 2,3),(L 3,1),(L 13,1),(L 19,1),(L 42737,1)],1)]),
  T 19,
  T 19,
  T 17,
  T 9,
  T 10,
  W 56 (N 72057594060409801 11 [(L 2,3),(L 3,1),(L 5,2),(N 561599 11 [(L 2,1),(L 227,1),(L 1237,1)],1),(N 213846517 2 [(L 2,2),(L 3,2),(L 13,2),(L 35149,1)],1)]),
  T 1,
  T 5,
  T 2,
  T 12,
  T 4,
  T 21,
  T 14,
  T 7,
  T 5,
  T 13,
  T 11,
  W 59 (N 576460752325965743 5 [(L 2,1),(L 31,1),(L 17029,1),(N 545995306229 2 [(L 2,2),(L 1531,1),(N 89156647 3 [(L 2,1),(L 3,3),(L 521,1),(L 3169,1)],1)],1)]),
  T 16,
  T 5,
  T 22,
  W 40 (N 1099534324729 23 [(L 2,3),(L 3,1),(L 7,1),(L 5821,1),(N 1124351 7 [(L 2,1),(L 5,2),(L 113,1),(L 199,1)],1)]),
  T 8,
  T 9,
  T 3,
  T 11,
  T 9,
  T 13,
  T 2,
  T 20,
  T 1,
  W 49 (N 562949976125003 2 [(L 2,1),(L 89,1),(L 359,1),(N 8809583051 6 [(L 2,1),(L 5,2),(L 23,1),(N 7660507 2 [(L 2,1),(L 3,1),(L 7,1),(L 17,1),(L 10729,1)],1)],1)]),
  T 3,
  T 12,
  T 4,
  T 21,
  T 2,
  T 24,
  T 9,
  T 25,
  T 6,
  T 12,
  T 9,
  W 49 (N 562949976205937 3 [(L 2,4),(L 11,1),(N 3198579410261 2 [(L 2,2),(L 5,1),(L 13,1),(L 14627,1),(N 841063 3 [(L 2,1),(L 3,1),(N 140177 3 [(L 2,4),(L 8761,1)],1)],1)],1)]),
  T 18,
  T 4]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def rs6802 : List Row := [
  T 12,
  T 17,
  T 15,
  T 24,
  T 8,
  T 2,
  T 18,
  T 15,
  T 4,
  T 6,
  T 15,
  T 3,
  T 1,
  T 6,
  T 2,
  T 8,
  T 12,
  T 1,
  W 30 (N 1096797269 2 [(L 2,2),(L 7,1),(L 19,1),(N 2061649 11 [(L 2,4),(L 3,2),(L 103,1),(L 139,1)],1)]),
  T 3,
  T 1,
  T 6,
  W 70 (N 1180591620717434115059 2 [(L 2,1),(L 11,1),(L 61,1),(L 31723,1),(N 311033 3 [(L 2,3),(L 17,1),(L 2287,1)],1),(N 89159261 3 [(L 2,2),(L 5,1),(L 113,1),(L 39451,1)],1)]),
  T 8,
  T 8,
  T 2,
  W 39 (N 549778862543 5 [(L 2,1),(L 7,1),(L 13,1),(L 653,1),(L 1181,1),(L 3917,1)]),
  T 7,
  T 16,
  T 1,
  T 19,
  T 3,
  T 21,
  T 18,
  T 11,
  T 15,
  T 17,
  W 30 (N 1096926469 2 [(L 2,2),(L 3,1),(L 11,2),(L 19,1),(L 39761,1)]),
  T 7,
  T 8,
  T 9,
  T 18,
  T 10,
  T 12,
  T 12,
  T 1,
  T 3,
  T 15]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def rs6850 : List Row := [
  T 1,
  T 2,
  T 10,
  T 11,
  T 4,
  T 1,
  T 19,
  T 4,
  T 13,
  T 10,
  T 3,
  T 3,
  W 28 (N 291790651 2 [(L 2,1),(L 3,1),(L 5,2),(L 23,1),(L 83,1),(L 1019,1)]),
  T 5,
  W 42 (N 4398069784357 2 [(L 2,2),(L 3,2),(L 1433,1),(N 85253737 10 [(L 2,3),(L 3,1),(L 29,1),(L 347,1),(L 353,1)],1)]),
  T 12,
  T 5,
  T 1,
  T 7,
  T 8,
  T 9,
  T 5,
  T 3,
  T 12,
  T 8,
  T 26,
  T 2,
  T 4,
  T 16,
  T 2,
  T 7,
  T 11,
  T 1,
  T 13,
  T 3,
  T 19,
  T 1,
  T 22,
  T 3,
  T 8,
  W 57 (N 144115188099204233 3 [(L 2,3),(N 18014398512400529 3 [(L 2,4),(L 7,1),(N 184559 7 [(L 2,1),(L 11,1),(L 8389,1)],1),(N 871498241 3 [(L 2,9),(L 5,1),(N 340429 2 [(L 2,2),(L 3,1),(L 11,1),(L 2579,1)],1)],1)],1)]),
  T 2,
  T 10,
  T 11,
  T 13,
  T 6,
  T 2,
  T 12]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def rs6898 : List Row := [
  T 16,
  T 22,
  T 3,
  T 12,
  T 9,
  T 6,
  T 10,
  T 3,
  T 8,
  W 89 (N 618970019642690137472808083 2 [(L 2,1),(L 13,2),(N 1831272247463580288381089 3 [(L 2,5),(N 3356027023 3 [(L 2,1),(L 3,1),(N 559337837 2 [(L 2,2),(L 31,1),(N 4510789 2 [(L 2,2),(L 3,1),(N 375899 2 [(L 2,1),(L 29,1),(L 6481,1)],1)],1)],1)],1),(L 30829,1),(N 553118327 5 [(L 2,1),(N 276559163 2 [(L 2,1),(L 11,1),(L 17,1),(N 739463 5 [(L 2,1),(N 369731 2 [(L 2,1),(L 5,1),(L 36973,1)],1)],1)],1)],1)],1)]),
  T 6,
  T 3,
  T 1,
  T 2,
  T 7,
  T 4,
  W 36 (N 68743133617 5 [(L 2,4),(L 3,1),(L 19,1),(N 75376243 5 [(L 2,1),(L 3,2),(N 4187569 17 [(L 2,4),(L 3,1),(L 7,1),(L 11,2),(L 103,1)],1)],1)]),
  T 1,
  T 2,
  T 15,
  T 4,
  W 90 (N 1237940039285380274922445259 2 [(L 2,1),(L 311,1),(N 1990257297886463464505539 2 [(L 2,1),(L 3,4),(N 12285538875842367064849 11 [(L 2,4),(L 3,1),(N 157181 2 [(L 2,2),(L 5,1),(L 29,1),(L 271,1)],1),(N 1628369374034071 3 [(L 2,1),(L 3,2),(L 5,1),(L 17,1),(L 367,1),(L 1279,1),(N 2267383 3 [(L 2,1),(L 3,1),(L 13,1),(L 41,1),(L 709,1)],1)],1)],1)],1)]),
  T 10,
  T 3,
  T 12,
  W 46 (N 70368767827667 2 [(L 2,1),(L 7,1),(L 11,1),(L 53,1),(L 229,1),(L 383,1),(N 98299 2 [(L 2,1),(L 3,2),(L 43,1),(L 127,1)],1)]),
  T 14,
  T 8,
  T 5,
  T 13,
  T 6,
  T 16,
  T 9,
  T 5,
  T 3,
  T 7,
  T 5,
  T 5,
  T 19,
  T 8,
  T 9,
  T 13,
  T 6,
  T 16,
  T 12,
  W 29 (N 560776067 2 [(L 2,1),(L 7919,1),(L 35407,1)]),
  T 14,
  T 3]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def rs6946 : List Row := [
  W 28 (N 292368277 2 [(L 2,2),(L 3,2),(L 19,1),(N 427439 11 [(L 2,1),(L 11,1),(L 19429,1)],1)]),
  T 2,
  T 19,
  T 4,
  T 16,
  T 2,
  T 2,
  T 3,
  T 1,
  T 6,
  T 6,
  T 4,
  T 20,
  T 5,
  T 7,
  T 11,
  T 9,
  T 13,
  T 14,
  T 4,
  T 24,
  T 17,
  T 6,
  T 4,
  T 12,
  T 5,
  T 3,
  T 7,
  T 16,
  T 9,
  T 11,
  T 4,
  T 12,
  T 1,
  T 26,
  T 12,
  T 4,
  T 6,
  T 10,
  T 12,
  T 8,
  T 10,
  T 7,
  T 12,
  T 1,
  T 2,
  T 15,
  T 8]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def rs6994 : List Row := [
  T 13,
  W 29 (N 561136973 2 [(L 2,2),(L 11,1),(N 12753113 3 [(L 2,3),(L 43,1),(L 131,1),(L 283,1)],1)]),
  T 6,
  T 8,
  T 5,
  T 13,
  T 11,
  T 8,
  T 13,
  T 13,
  T 3,
  W 32 (N 4319282147 2 [(L 2,1),(L 43,1),(N 50224211 2 [(L 2,1),(L 5,1),(N 5022421 10 [(L 2,2),(L 3,1),(L 5,1),(L 13,1),(L 47,1),(L 137,1)],1)],1)]),
  T 8,
  T 10,
  W 38 (N 274902200879 11 [(L 2,1),(L 2153,1),(N 63841663 5 [(L 2,1),(L 3,3),(N 1182253 5 [(L 2,2),(L 3,1),(L 83,1),(L 1187,1)],1)],1)]),
  T 12,
  T 17,
  T 1,
  T 19,
  T 15,
  T 1,
  W 30 (N 1098140429 3 [(L 2,2),(L 7,1),(L 11,1),(L 23,1),(N 155017 10 [(L 2,3),(L 3,2),(L 2153,1)],1)]),
  T 2,
  T 3,
  T 12,
  W 42 (N 4398070853857 5 [(L 2,5),(L 3,1),(L 211,1),(N 217124351 11 [(L 2,1),(L 5,2),(N 4342487 5 [(L 2,1),(N 2171243 2 [(L 2,1),(L 43,1),(L 25247,1)],1)],1)],1)]),
  T 7,
  W 28 (N 292889977 5 [(L 2,3),(L 3,1),(L 103,1),(L 109,1),(L 1087,1)]),
  T 8,
  T 9,
  T 2,
  T 11,
  T 13,
  T 17,
  T 3,
  T 16,
  T 16,
  T 2,
  T 3,
  W 68 (N 295147905179377084951 6 [(L 2,1),(L 3,1),(L 5,2),(N 12856033 5 [(L 2,5),(L 3,2),(L 7,2),(L 911,1)],1),(N 153052866401 6 [(L 2,5),(L 5,2),(L 7,1),(N 27330869 2 [(L 2,2),(N 6832717 2 [(L 2,2),(L 3,1),(L 11,1),(L 37,1),(L 1399,1)],1)],1)],1)]),
  T 4,
  T 1,
  T 2,
  T 3,
  T 4,
  T 25,
  T 15,
  T 27]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def rs7042 : List Row := [
  W 29 (N 561465503 5 [(L 2,1),(L 13,1),(L 1567,1),(L 13781,1)]),
  T 18,
  T 2,
  T 12,
  T 12,
  T 1,
  T 7,
  T 3,
  T 16,
  T 2,
  T 2,
  T 3,
  T 16,
  T 6,
  W 51 (N 2251799838223763 2 [(L 2,1),(L 29,1),(N 557519 7 [(L 2,1),(L 13,1),(L 41,1),(L 523,1)],1),(N 69637331 2 [(L 2,1),(L 5,1),(L 7,2),(L 23,1),(L 37,1),(L 167,1)],1)]),
  T 23,
  T 8,
  T 1,
  W 30 (N 1098455789 2 [(L 2,2),(L 563,1),(N 487769 3 [(L 2,3),(L 19,1),(L 3209,1)],1)]),
  T 16,
  T 8,
  T 13,
  T 3,
  T 7,
  W 28 (N 293205697 10 [(L 2,6),(L 3,1),(L 7,1),(L 269,1),(L 811,1)]),
  T 17,
  T 3,
  T 7,
  T 8,
  T 1,
  T 10,
  T 16,
  T 8,
  W 110 (N 1298074214633706907132624106564119 3 [(L 2,1),(L 3,1),(L 113,1),(L 12263,1),(N 640153 5 [(L 2,3),(L 3,2),(L 17,1),(L 523,1)],1),(N 11674350811 3 [(L 2,1),(L 3,2),(L 5,1),(L 23,1),(L 53,1),(N 106411 2 [(L 2,1),(L 3,1),(L 5,1),(L 3547,1)],1)],1),(N 20890872389 2 [(L 2,2),(L 1187,1),(N 4399931 2 [(L 2,1),(L 5,1),(L 61,1),(L 7213,1)],1)],1)]),
  W 39 (N 549780577091 2 [(L 2,1),(L 5,1),(L 37951,1),(N 1448659 2 [(L 2,1),(L 3,3),(L 139,1),(L 193,1)],1)]),
  T 19,
  W 296 (N 127314748520905380391777855525586135065716774604121015664758778084648831235208544159463489 13 [(L 2,6),(L 3,3),(L 17,1),(N 1190898491 6 [(L 2,1),(L 5,1),(L 197,1),(N 604517 2 [(L 2,2),(L 11,2),(L 1249,1)],1)],1),(N 52592895653 2 [(L 2,2),(L 11,1),(L 1801,1),(N 663683 2 [(L 2,1),(N 331841 6 [(L 2,6),(L 5,1),(L 17,1),(L 61,1)],1)],1)],1),(N 580268521961 11 [(L 2,3),(L 5,1),(L 127,1),(N 114226087 17 [(L 2,1),(L 3,1),(L 13,2),(L 127,1),(L 887,1)],1)],1),(N 119249129483567595650236730394860110682869704302480221 10 [(L 2,2),(L 3,2),(L 5,1),(L 7,1),(L 11,1),(L 73,1),(N 2410897 5 [(L 2,4),(L 3,1),(L 50227,1)],1),(N 918209481846743201 3 [(L 2,5),(L 5,2),(L 35591,1),(N 32248654219 2 [(L 2,1),(L 3,2),(L 11,1),(L 727,1),(N 224033 3 [(L 2,5),(L 7001,1)],1)],1)],1),(N 53241305652261186668567 5 [(L 2,1),(N 26620652826130593334283 2 [(L 2,1),(L 29,1),(L 41,1),(L 107,1),(N 104622013417898467 3 [(L 2,1),(L 3,2),(L 7,1),(L 23,1),(L 31,1),(L 1129,1),(N 1031499583 3 [(L 2,1),(L 3,1),(L 17,1),(N 10112741 3 [(L 2,2),(L 5,1),(L 11,1),(L 43,1),(L 1069,1)],1)],1)],1)],1)],1)],1)]),
  W 29 (N 561725687 5 [(L 2,1),(N 280862843 2 [(L 2,1),(L 13,1),(L 43,1),(N 251219 2 [(L 2,1),(L 11,1),(L 19,1),(L 601,1)],1)],1)]),
  T 3,
  T 7,
  W 44 (N 17592210814657 10 [(L 2,6),(L 3,1),(L 23,1),(N 3983743391 11 [(L 2,1),(L 5,1),(L 11,1),(N 36215849 3 [(L 2,3),(L 17,1),(N 266293 2 [(L 2,2),(L 3,2),(L 13,1),(L 569,1)],1)],1)],1)]),
  T 25,
  T 19,
  T 15,
  T 8,
  T 18,
  T 11,
  T 20]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def rs7090 : List Row := [
  T 17,
  T 2,
  W 30 (N 1098681277 5 [(L 2,2),(L 3,1),(L 7,1),(L 11,1),(L 67,1),(L 17747,1)]),
  T 16,
  T 5,
  T 6,
  W 94 (N 19807040628566084398410505087 3 [(L 2,1),(L 3,1),(L 61,1),(N 133801 13 [(L 2,3),(L 3,1),(L 5,2),(L 223,1)],1),(N 10989137681 6 [(L 2,4),(L 5,1),(L 47,1),(L 499,1),(L 5857,1)],1),(N 36805738241 3 [(L 2,8),(L 5,1),(L 3803,1),(L 7561,1)],1)]),
  T 12,
  T 4,
  T 1,
  T 11,
  T 15,
  T 17,
  T 5,
  T 14,
  T 8,
  T 8,
  T 10,
  T 18,
  T 4,
  T 1,
  T 6,
  T 2,
  T 3,
  T 24,
  T 10,
  T 22,
  T 7,
  T 4,
  T 1,
  T 7,
  T 4,
  T 12,
  T 17,
  T 3,
  T 8,
  T 1,
  T 9,
  T 19,
  T 11,
  T 12,
  T 22,
  T 19,
  T 8,
  W 36 (N 68744671087 7 [(L 2,1),(L 3,1),(L 7,1),(L 13,1),(N 125905991 7 [(L 2,1),(L 5,1),(L 7,2),(L 263,1),(L 977,1)],1)]),
  T 17,
  T 15,
  T 12]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def rs7138 : List Row := [
  T 5,
  T 10,
  T 3,
  T 4,
  T 16,
  W 46 (N 70368769364917 2 [(L 2,2),(L 3,1),(L 11,2),(L 47,1),(N 1031134889 3 [(L 2,3),(L 7,1),(L 241,1),(N 76403 2 [(L 2,1),(L 38201,1)],1)],1)]),
  W 31 (N 2172784589 2 [(L 2,2),(L 13,1),(L 103,1),(L 509,1),(L 797,1)]),
  T 11,
  T 20,
  T 13,
  T 6,
  T 3,
  T 1,
  T 5,
  T 2,
  W 28 (N 293821831 3 [(L 2,1),(L 3,4),(L 5,1),(N 362743 6 [(L 2,1),(L 3,1),(L 60457,1)],1)]),
  T 12,
  T 9,
  T 7,
  T 15,
  T 13,
  T 1,
  T 6,
  T 7,
  T 1,
  T 18,
  W 54 (N 18014398534761589 14 [(L 2,2),(L 3,2),(L 89,1),(N 5622471452797 2 [(L 2,2),(L 3,1),(L 11,1),(L 257,1),(N 165737279 7 [(L 2,1),(L 7,1),(L 1259,1),(L 9403,1)],1)],1)]),
  T 4,
  W 65 (N 36893488147444318883 2 [(L 2,1),(L 107,1),(N 86287 11 [(L 2,1),(L 3,1),(L 73,1),(L 197,1)],1),(N 1997977416349 2 [(L 2,2),(L 3,1),(L 1103,1),(L 3119,1),(L 48397,1)],1)]),
  T 10,
  T 7,
  T 15,
  T 20,
  T 1,
  W 39 (N 549781257299 6 [(L 2,1),(L 7,1),(L 13,1),(L 23,1),(N 131338093 5 [(L 2,2),(L 3,1),(L 113,1),(N 96857 3 [(L 2,3),(L 12107,1)],1)],1)]),
  T 15,
  W 28 (N 293971687 7 [(L 2,1),(L 3,1),(L 19,2),(N 135721 7 [(L 2,3),(L 3,2),(L 5,1),(L 13,1),(L 29,1)],1)]),
  T 6,
  T 2,
  T 19,
  T 4,
  T 9,
  T 7,
  T 8,
  T 8,
  T 13,
  T 2,
  T 3]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def rs7186 : List Row := [
  T 12,
  T 10,
  .except,
  T 4,
  T 17,
  W 46 (N 70368769706749 2 [(L 2,2),(L 3,1),(L 43,1),(L 197,1),(N 692251699 3 [(L 2,1),(L 3,1),(L 541,1),(N 213263 5 [(L 2,1),(L 7,1),(L 15233,1)],1)],1)]),
  T 7,
  T 11,
  T 13,
  T 10,
  T 2,
  T 24,
  T 4,
  T 5,
  W 63 (N 9223372036880247761 3 [(L 2,4),(L 5,1),(L 19,1),(L 139,1),(N 43654733230217 3 [(L 2,3),(L 991,1),(L 60317,1),(N 91291 2 [(L 2,1),(L 3,1),(L 5,1),(L 17,1),(L 179,1)],1)],1)]),
  T 24,
  T 9,
  T 14,
  T 22,
  T 11,
  W 56 (N 72057594063492761 3 [(L 2,3),(L 5,1),(N 1801439851587319 3 [(L 2,1),(L 3,3),(L 37,1),(L 79,1),(N 11412930979 2 [(L 2,1),(L 3,2),(L 37,1),(N 17136533 2 [(L 2,2),(L 7,1),(L 43,2),(L 331,1)],1)],1)],1)]),
  T 10,
  T 26,
  T 4,
  T 12,
  T 26,
  T 3,
  T 24,
  T 5,
  W 57 (N 144115188101477933 2 [(L 2,2),(L 409,1),(N 230081 3 [(L 2,6),(L 5,1),(L 719,1)],1),(N 382865027 2 [(L 2,1),(L 337,1),(N 568049 3 [(L 2,4),(L 13,1),(L 2731,1)],1)],1)]),
  W 43 (N 8796118751759 11 [(L 2,1),(L 13,1),(N 2340241 11 [(L 2,4),(L 3,1),(L 5,1),(L 7,2),(L 199,1)],1),(N 144563 2 [(L 2,1),(L 11,1),(L 6571,1)],1)]),
  T 15,
  T 4,
  W 49 (N 562949979129347 2 [(L 2,1),(L 23,1),(N 12238043024551 3 [(L 2,1),(L 3,1),(L 5,2),(L 7,1),(L 193,1),(N 60390047 5 [(L 2,1),(L 31,1),(N 974033 3 [(L 2,4),(L 17,1),(L 3581,1)],1)],1)],1)]),
  T 15,
  T 7,
  T 4,
  T 9,
  T 14,
  T 19,
  T 12,
  T 1,
  T 6,
  T 12,
  T 1,
  T 22,
  T 22,
  T 8]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def rs7234 : List Row := [
  T 1,
  T 21,
  T 3,
  T 4,
  T 20,
  T 10,
  T 19,
  T 4,
  T 4,
  T 5,
  T 10,
  T 12,
  T 1,
  T 9,
  T 15,
  T 7,
  T 4,
  T 1,
  T 11,
  T 15,
  T 12,
  T 6,
  T 3,
  T 7,
  T 8,
  T 2,
  T 7,
  T 12,
  T 24,
  T 6,
  T 7,
  W 36 (N 68745609571 7 [(L 2,1),(L 3,1),(L 5,1),(L 11,1),(L 149,1),(N 1398121 23 [(L 2,3),(L 3,1),(L 5,1),(L 61,1),(L 191,1)],1)]),
  T 1,
  T 13,
  W 71 (N 2361183241434848508851 2 [(L 2,1),(L 5,2),(L 151,1),(L 191,1),(L 13099,1),(L 13309,1),(N 9392167 3 [(L 2,1),(L 3,3),(L 7,1),(L 24847,1)],1)]),
  T 4,
  T 5,
  T 22,
  T 15,
  T 7,
  T 8,
  T 9,
  T 2,
  T 4,
  T 24,
  T 1,
  T 11,
  T 3]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def rs7282 : List Row := [
  T 20,
  T 5,
  T 3,
  T 7,
  T 16,
  W 61 (N 2305843009239805103 5 [(L 2,1),(L 59,1),(L 1459,1),(L 59219,1),(N 226168109 2 [(L 2,2),(L 23,1),(N 2458349 2 [(L 2,2),(L 73,1),(L 8419,1)],1)],1)]),
  T 18,
  T 3,
  W 37 (N 137465260103 10 [(L 2,1),(L 41,1),(L 43,1),(L 163,1),(N 239179 2 [(L 2,1),(L 3,1),(L 39863,1)],1)]),
  T 6,
  T 23,
  T 15,
  T 12,
  T 26,
  T 15,
  T 7,
  T 5,
  T 2,
  T 7,
  T 11,
  T 9,
  T 17,
  T 10,
  T 3,
  T 1,
  W 57 (N 144115188102140747 2 [(L 2,1),(L 163,1),(L 23869,1),(N 18520722659 2 [(L 2,1),(L 17,1),(L 337,1),(N 1616401 7 [(L 2,4),(L 3,2),(L 5,2),(L 449,1)],1)],1)]),
  T 7,
  T 4,
  T 9,
  T 22,
  T 7,
  W 32 (N 4321477417 10 [(L 2,3),(L 3,1),(L 47,1),(N 3831097 5 [(L 2,3),(L 3,1),(N 159629 3 [(L 2,2),(L 7,1),(L 5701,1)],1)],1)]),
  T 1,
  T 6,
  T 2,
  T 7,
  T 13,
  T 5,
  T 27,
  T 7,
  T 20,
  T 9,
  T 2,
  T 12,
  T 12,
  T 1,
  T 14,
  T 3]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def rs7330 : List Row := [
  T 4,
  T 2,
  T 2,
  T 19,
  T 4,
  T 9,
  T 2,
  T 15,
  T 8,
  T 2,
  T 18,
  T 19,
  T 4,
  W 34 (N 17206583579 2 [(L 2,1),(L 19,1),(L 659,1),(N 687109 6 [(L 2,2),(L 3,1),(L 57259,1)],1)]),
  T 2,
  W 28 (N 295208359 12 [(L 2,1),(L 3,1),(L 19,1),(L 23,1),(N 112589 2 [(L 2,2),(L 7,1),(L 4021,1)],1)]),
  T 5,
  T 21,
  T 11,
  T 8,
  T 12,
  W 34 (N 17206642087 5 [(L 2,1),(L 3,1),(L 467,1),(N 6140843 2 [(L 2,1),(L 17,1),(L 109,1),(L 1657,1)],1)]),
  T 2,
  T 7,
  T 8,
  W 58 (N 288230376178338497 3 [(L 2,6),(L 7,1),(L 29,1),(N 22185219841313 3 [(L 2,5),(L 11,1),(N 63026192731 2 [(L 2,1),(L 3,1),(L 5,1),(N 2100873091 2 [(L 2,1),(L 3,1),(L 5,1),(L 17,1),(N 4119359 19 [(L 2,1),(L 37,1),(L 55667,1)],1)],1)],1)],1)]),
  W 39 (N 549782586791 7 [(L 2,1),(L 5,1),(L 23,1),(N 2390359073 3 [(L 2,5),(N 74698721 6 [(L 2,5),(L 5,1),(L 41,1),(L 59,1),(L 193,1)],1)],1)]),
  W 36 (N 68746278917 2 [(L 2,2),(L 7,2),(L 107,1),(L 157,1),(L 20879,1)]),
  T 4,
  T 9,
  T 11,
  T 3,
  T 12,
  T 5,
  T 27,
  T 3,
  T 13,
  T 2,
  T 6,
  T 11,
  T 12,
  T 1,
  T 10,
  T 11,
  T 1,
  T 17,
  T 11,
  T 8]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def rs7378 : List Row := [
  T 8,
  T 22,
  T 15,
  T 19,
  T 8,
  T 13,
  T 14,
  T 3,
  T 1,
  T 10,
  T 3,
  T 3,
  T 4,
  T 17,
  T 27,
  T 4,
  T 9,
  T 6,
  T 11,
  W 28 (N 295590221 2 [(L 2,2),(L 5,1),(L 17,1),(L 19,1),(L 45757,1)]),
  T 16,
  T 1,
  T 6,
  T 4,
  T 4,
  W 34 (N 17207023949 2 [(L 2,2),(L 23,1),(N 187032869 3 [(L 2,2),(L 11,1),(N 4250747 2 [(L 2,1),(N 2125373 2 [(L 2,2),(N 531343 3 [(L 2,1),(L 3,2),(L 7,1),(L 4217,1)],1)],1)],1)],1)]),
  T 15,
  T 7,
  T 8,
  T 9,
  W 46 (N 70368771280867 2 [(L 2,1),(L 3,1),(L 1259,1),(N 9315431729 3 [(L 2,4),(N 582214483 2 [(L 2,1),(L 3,2),(L 127,1),(L 257,1),(L 991,1)],1)],1)]),
  T 12,
  T 9,
  T 26,
  T 10,
  T 7,
  T 1,
  T 10,
  T 2,
  T 8,
  T 24,
  T 13,
  T 6,
  T 3,
  T 1,
  T 5,
  W 34 (N 17207178929 3 [(L 2,4),(L 31,1),(L 2731,1),(L 12703,1)]),
  T 15]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def rs7426 : List Row := [
  T 13,
  T 2,
  T 7,
  T 4,
  T 12,
  T 22,
  T 11,
  T 8,
  T 8,
  T 5,
  T 11,
  T 4,
  T 5,
  T 2,
  T 18,
  T 7,
  W 29 (N 564350903 5 [(L 2,1),(L 47,2),(N 127739 2 [(L 2,1),(L 13,1),(L 17,3)],1)]),
  W 37 (N 137466381593 3 [(L 2,3),(L 103,1),(N 166828133 2 [(L 2,2),(L 19,1),(L 43,1),(L 71,1),(L 719,1)],1)]),
  T 11,
  T 3,
  T 4,
  T 10,
  T 15,
  T 7,
  T 1,
  T 6,
  T 27,
  T 4,
  T 16,
  T 10,
  T 14,
  T 8,
  T 12,
  T 13,
  T 10,
  T 15,
  T 12,
  T 9,
  T 2,
  T 11,
  T 4,
  T 10,
  T 6,
  T 8,
  T 9,
  T 1,
  W 39 (N 549783442349 2 [(L 2,2),(L 7,2),(L 673,1),(N 4167931 2 [(L 2,1),(L 3,1),(L 5,1),(L 13,1),(L 10687,1)],1)]),
  T 3]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def rs7474 : List Row := [
  T 16,
  T 9,
  T 3,
  W 35 (N 34387433771 2 [(L 2,1),(L 5,1),(L 1171,1),(N 2936587 2 [(L 2,1),(L 3,1),(N 489431 13 [(L 2,1),(L 5,1),(L 17,1),(L 2879,1)],1)],1)]),
  W 28 (N 296190431 11 [(L 2,1),(L 5,1),(L 19,1),(L 31,1),(L 50287,1)]),
  T 2,
  T 7,
  T 15,
  T 9,
  T 6,
  T 10,
  T 7,
  T 24,
  T 9,
  T 7,
  T 12,
  T 4,
  T 6,
  T 11,
  T 24,
  T 13,
  T 26,
  T 14,
  T 8,
  T 13,
  T 2,
  T 15,
  T 8,
  T 12,
  T 13,
  T 2,
  T 4,
  T 8,
  T 1,
  W 83 (N 9671406556917033425218433 3 [(L 2,7),(L 23,1),(L 7753,1),(N 5534393 3 [(L 2,3),(N 691799 11 [(L 2,1),(L 17,1),(L 20347,1)],1)],1),(N 76561785857 3 [(L 2,10),(L 2467,1),(L 30307,1)],1)]),
  T 3,
  T 1,
  T 2,
  T 3,
  T 12,
  T 5,
  T 6,
  T 2,
  T 12,
  T 12,
  T 13,
  T 10,
  T 15]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def rs7522 : List Row := [
  T 8,
  T 26,
  T 10,
  T 8,
  T 24,
  T 1,
  T 6,
  T 4,
  T 16,
  T 5,
  T 11,
  T 3,
  T 1,
  T 6,
  T 22,
  T 11,
  T 9,
  T 1,
  T 6,
  W 39 (N 549783957641 3 [(L 2,3),(L 5,1),(L 191,1),(L 1993,1),(L 36107,1)]),
  T 1,
  T 13,
  T 2,
  T 12,
  T 13,
  W 29 (N 565134833 3 [(L 2,4),(L 29,1),(N 1217963 2 [(L 2,1),(L 461,1),(L 1321,1)],1)]),
  T 3,
  T 7,
  T 8,
  T 2,
  T 18,
  T 15,
  T 8,
  T 17,
  T 15,
  T 7,
  T 5,
  T 5,
  T 3,
  T 8,
  W 28 (N 296819801 6 [(L 2,3),(L 5,2),(L 131,1),(L 11329,1)]),
  T 18,
  W 30 (N 1102126169 3 [(L 2,3),(L 11,1),(L 13,1),(N 963397 5 [(L 2,2),(L 3,2),(L 7,1),(L 3823,1)],1)]),
  T 15,
  T 21,
  T 1,
  T 6,
  T 3]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def rs7570 : List Row := [
  T 12,
  T 6,
  T 7,
  T 8,
  W 29 (N 565338197 2 [(L 2,2),(L 17,1),(L 31,1),(L 373,1),(L 719,1)]),
  T 9,
  T 2,
  T 11,
  T 8,
  T 1,
  W 35 (N 34388205653 2 [(L 2,2),(L 113,1),(N 76080101 2 [(L 2,2),(L 5,2),(L 17,1),(L 44753,1)],1)]),
  T 3,
  T 13,
  T 17,
  T 19,
  T 4,
  T 5,
  T 10,
  T 7,
  T 3,
  T 12,
  T 5,
  T 3,
  T 3,
  T 12,
  T 9,
  T 15,
  T 7,
  T 5,
  T 1,
  T 6,
  T 16,
  T 1,
  W 37 (N 137467579433 3 [(L 2,3),(N 17183447429 2 [(L 2,2),(L 7,1),(L 619,1),(N 991429 6 [(L 2,2),(L 3,1),(N 82619 2 [(L 2,1),(L 101,1),(L 409,1)],1)],1)],1)]),
  T 2,
  T 3,
  T 1,
  T 10,
  T 7,
  T 4,
  T 4,
  T 25,
  T 19,
  T 8,
  T 1,
  T 1,
  T 2,
  T 19]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def rs7618 : List Row := [
  T 16,
  W 45 (N 35184400775357 2 [(L 2,2),(L 7,1),(L 19,1),(L 3919,1),(N 16875757 2 [(L 2,2),(L 3,3),(N 156257 3 [(L 2,5),(L 19,1),(L 257,1)],1)],1)]),
  T 7,
  T 19,
  T 9,
  W 37 (N 137467730963 2 [(L 2,1),(N 68733865481 3 [(L 2,3),(L 5,1),(L 7,1),(L 37,1),(L 61,2),(L 1783,1)],1)]),
  T 2,
  T 8,
  T 16,
  T 10,
  T 18,
  T 8,
  T 24,
  T 6,
  T 2,
  T 4,
  T 16,
  W 66 (N 73786976294866855129 11 [(L 2,3),(L 3,2),(L 19,1),(N 11617597 5 [(L 2,2),(L 3,2),(L 17,1),(L 41,1),(L 463,1)],1),(N 4642771493 2 [(L 2,2),(L 241,1),(N 4816153 7 [(L 2,3),(L 3,3),(L 11,1),(L 2027,1)],1)],1)]),
  T 19,
  T 16,
  W 28 (N 297395311 13 [(L 2,1),(L 3,1),(L 5,1),(L 43,1),(N 230539 10 [(L 2,1),(L 3,1),(L 7,1),(L 11,1),(L 499,1)],1)]),
  T 13,
  T 3,
  T 19,
  T 1,
  T 6,
  T 2,
  T 19,
  T 4,
  T 2,
  W 31 (N 2176496801 3 [(L 2,5),(L 5,2),(L 179,1),(L 15199,1)]),
  T 3,
  T 1,
  T 13,
  T 15,
  T 19,
  T 16,
  T 5,
  T 19,
  T 4,
  T 9,
  T 1,
  T 23,
  W 32 (N 4324071931 2 [(L 2,1),(L 3,1),(L 5,1),(N 144135731 6 [(L 2,1),(L 5,1),(L 181,1),(N 79633 13 [(L 2,4),(L 3,2),(L 7,1),(L 79,1)],1)],1)]),
  T 8,
  W 58 (N 288230376180633559 3 [(L 2,1),(L 3,1),(L 7,1),(L 31,1),(L 313,1),(N 707268680233 5 [(L 2,3),(L 3,1),(L 23,1),(L 37,1),(L 307,1),(N 112799 7 [(L 2,1),(L 7,2),(L 1151,1)],1)],1)]),
  T 14,
  T 15]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def rs7666 : List Row := [
  T 5,
  T 10,
  T 18,
  W 32 (N 4324132999 17 [(L 2,1),(L 3,5),(L 101,1),(N 88093 2 [(L 2,2),(L 3,2),(L 2447,1)],1)]),
  T 4,
  T 26,
  T 11,
  T 15,
  T 1,
  T 5,
  W 39 (N 549784979591 7 [(L 2,1),(L 5,1),(L 7,1),(L 11,1),(L 2131,1),(N 335057 3 [(L 2,4),(L 43,1),(L 487,1)],1)]),
  T 7,
  T 13,
  T 14,
  T 3,
  T 4,
  T 12,
  T 13,
  T 22,
  T 8,
  T 1,
  T 10,
  T 11,
  T 12,
  T 5,
  T 6,
  T 7,
  T 8,
  W 44 (N 17592215309491 2 [(L 2,1),(L 3,1),(L 5,1),(N 586407176983 3 [(L 2,1),(L 3,2),(L 11,1),(L 79,1),(N 37489271 14 [(L 2,1),(L 5,1),(L 7,1),(L 13,2),(L 3169,1)],1)],1)]),
  W 38 (N 274907225597 2 [(L 2,2),(N 68726806399 3 [(L 2,1),(L 3,3),(L 37,1),(L 283,1),(N 121547 2 [(L 2,1),(L 60773,1)],1)],1)]),
  T 7,
  T 20,
  T 12,
  W 61 (N 2305843009242867293 2 [(L 2,2),(L 11,1),(N 94723 2 [(L 2,1),(L 3,1),(L 15787,1)],1),(N 553250244791 19 [(L 2,1),(L 5,1),(L 31,1),(L 2591,1),(N 688799 11 [(L 2,1),(L 11,1),(L 131,1),(L 239,1)],1)],1)]),
  T 10,
  T 15,
  T 4,
  T 17,
  T 7,
  T 23,
  T 16,
  W 62 (N 4611686018456614739 2 [(L 2,1),(L 631,1),(N 5083342969 7 [(L 2,3),(L 3,1),(L 11,1),(L 83,1),(L 113,1),(L 2053,1)],1),(N 718871 29 [(L 2,1),(L 5,1),(N 71887 3 [(L 2,1),(L 3,1),(L 11981,1)],1)],1)]),
  T 18,
  T 8,
  T 1,
  T 5,
  T 10,
  T 12]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def rs7714 : List Row := [
  T 20,
  T 6,
  T 2,
  T 23,
  T 8,
  W 121 (N 2658455991569831745807614120589557753 3 [(L 2,3),(L 7,1),(N 7748879 13 [(L 2,1),(N 3874439 7 [(L 2,1),(L 311,1),(L 6229,1)],1)],1),(N 6126360783397166558376688423 3 [(L 2,1),(L 3,1),(L 17,1),(L 47,1),(L 193,1),(L 401,1),(L 739,1),(N 22343871200719669 2 [(L 2,2),(L 3,1),(N 1861989266726639 13 [(L 2,1),(L 7,1),(L 859,1),(N 154830306563 2 [(L 2,1),(N 77415153281 3 [(L 2,7),(L 5,1),(L 37,1),(L 317,1),(L 10313,1)],1)],1)],1)],1)],1)]),
  W 31 (N 2177047853 2 [(L 2,2),(L 7,2),(N 11107387 13 [(L 2,1),(L 3,2),(N 617077 6 [(L 2,2),(L 3,2),(L 61,1),(L 281,1)],1)],1)]),
  T 11,
  T 8,
  T 18,
  T 2,
  T 8,
  T 4,
  W 41 (N 2199052796693 2 [(L 2,2),(N 470131 3 [(L 2,1),(L 3,1),(L 5,1),(L 15671,1)],1),(N 1169383 3 [(L 2,1),(L 3,1),(L 31,1),(L 6287,1)],1)]),
  T 3,
  T 7,
  T 8,
  T 14,
  T 7,
  T 20,
  T 1,
  W 30 (N 1103429189 2 [(L 2,2),(L 2281,1),(N 120937 5 [(L 2,3),(L 3,1),(L 5039,1)],1)]),
  T 6,
  T 12,
  T 5,
  T 9,
  T 6,
  T 20,
  T 4,
  W 34 (N 17209587379 3 [(L 2,1),(L 3,1),(L 14411,1),(N 199033 11 [(L 2,3),(L 3,1),(L 8293,1)],1)]),
  T 2,
  T 4,
  T 8,
  T 13,
  T 15,
  T 8,
  T 4,
  W 42 (N 4398076229299 2 [(L 2,1),(L 3,1),(L 139,1),(L 601,1),(N 8774497 10 [(L 2,5),(L 3,2),(L 30467,1)],1)]),
  T 7,
  T 16,
  T 21,
  T 1,
  T 23,
  T 24,
  T 8,
  T 10,
  T 11,
  T 15]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def rs7762 : List Row := [
  T 8,
  W 29 (N 566782157 2 [(L 2,2),(L 8369,1),(L 16931,1)]),
  T 3,
  T 16,
  W 117 (N 166153499473114484112975882564300497 3 [(L 2,4),(L 31,1),(L 467,1),(N 20257111292527 3 [(L 2,1),(L 3,2),(L 227,1),(L 257,1),(N 19290613 2 [(L 2,2),(L 3,1),(L 11,1),(N 146141 2 [(L 2,2),(L 5,1),(L 7307,1)],1)],1)],1),(N 35410611086693039 7 [(L 2,1),(L 7,1),(L 31,1),(L 43,1),(L 101,1),(N 18786845449 17 [(L 2,3),(L 3,2),(L 7,1),(L 1009,1),(L 36943,1)],1)],1)]),
  T 21,
  T 7,
  T 8,
  T 9,
  T 2,
  T 2,
  T 16,
  T 20,
  W 45 (N 35184401969147 2 [(L 2,1),(N 17592200984573 2 [(L 2,2),(L 61,1),(L 109,1),(N 661460407 3 [(L 2,1),(L 3,1),(N 110243401 26 [(L 2,3),(L 3,1),(L 5,2),(L 43,1),(L 4273,1)],1)],1)],1)]),
  T 6,
  T 7,
  T 4,
  T 25,
  T 7,
  T 4,
  T 13,
  T 13,
  T 2,
  T 4,
  T 12,
  W 38 (N 274907934319 6 [(L 2,1),(L 3,1),(L 29,1),(N 1579930657 5 [(L 2,5),(L 3,1),(N 16457611 2 [(L 2,1),(L 3,1),(L 5,1),(L 13,1),(L 19,1),(L 2221,1)],1)],1)]),
  T 6,
  T 4,
  T 8,
  T 13,
  T 7,
  T 11,
  T 24,
  T 26,
  T 2,
  T 20,
  T 4,
  T 9,
  T 10,
  T 12,
  W 28 (N 298656881 3 [(L 2,4),(L 5,1),(N 3733211 2 [(L 2,1),(L 5,1),(L 13,2),(L 47,2)],1)]),
  T 14,
  W 55 (N 36028797048991343 5 [(L 2,1),(L 31,1),(N 581109629822441 3 [(L 2,3),(L 5,1),(L 17,1),(L 277,1),(L 311,1),(N 9919939 2 [(L 2,1),(L 3,1),(L 7,1),(L 19,1),(L 31,1),(L 401,1)],1)],1)]),
  T 15,
  T 8,
  T 1,
  T 11,
  T 8]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def rs7810 : List Row := [
  T 1,
  T 17,
  T 2,
  T 7,
  T 24,
  W 37 (N 137469206003 2 [(L 2,1),(L 37,1),(L 83,1),(N 22381831 6 [(L 2,1),(L 3,2),(L 5,1),(L 431,1),(L 577,1)],1)]),
  T 6,
  T 15,
  T 8,
  T 1,
  T 3,
  T 19,
  T 13,
  T 6,
  T 3,
  T 16,
  T 4,
  T 18,
  T 7,
  T 11,
  T 8,
  T 1,
  T 10,
  T 4,
  T 5,
  T 18,
  T 7,
  T 7,
  T 16,
  T 13,
  T 23,
  T 15,
  T 1,
  T 5,
  T 22,
  T 4,
  T 25,
  T 2,
  T 6,
  T 19,
  T 9,
  T 1,
  T 18,
  T 16,
  T 12,
  T 1,
  T 23,
  T 4]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def rs7858 : List Row := [
  T 4,
  T 14,
  T 7,
  W 28 (N 299117317 2 [(L 2,2),(L 3,1),(L 691,1),(L 36073,1)]),
  T 4,
  T 13,
  T 11,
  T 11,
  T 4,
  T 1,
  T 11,
  T 3,
  T 1,
  T 6,
  T 7,
  T 12,
  T 8,
  T 6,
  T 6,
  T 3,
  T 9,
  T 1,
  T 6,
  T 7,
  T 1,
  T 5,
  T 2,
  T 4,
  T 20,
  T 2,
  T 6,
  T 3,
  T 21,
  T 22,
  T 22,
  T 16,
  T 16,
  T 10,
  T 2,
  W 36 (N 68750378327 7 [(L 2,1),(L 7,1),(N 4910741309 2 [(L 2,2),(L 11,1),(L 199,1),(L 349,1),(L 1607,1)],1)]),
  T 8,
  T 9,
  T 11,
  T 24,
  T 4,
  T 6,
  T 2,
  T 3]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def rs7906 : List Row := [
  T 24,
  T 9,
  T 3,
  T 12,
  T 9,
  T 13,
  T 18,
  T 4,
  T 1,
  W 41 (N 2199054259427 2 [(L 2,1),(L 191,1),(N 5756686543 3 [(L 2,1),(L 3,2),(L 109,1),(N 2934091 10 [(L 2,1),(L 3,3),(L 5,1),(L 10867,1)],1)],1)]),
  T 6,
  T 3,
  W 40 (N 1099542663157 5 [(L 2,2),(L 3,1),(L 7,1),(L 47,1),(L 6833,1),(L 40759,1)]),
  T 22,
  T 15,
  T 4,
  T 16,
  T 13,
  T 23,
  T 23,
  T 24,
  W 38 (N 274909029049 11 [(L 2,3),(L 3,2),(L 127,1),(L 857,1),(L 35081,1)]),
  T 3,
  T 3,
  T 5,
  W 41 (N 2199054385547 2 [(L 2,1),(N 207671 14 [(L 2,1),(L 5,1),(L 19,1),(L 1093,1)],1),(N 5294563 3 [(L 2,1),(L 3,1),(L 7,1),(L 13,1),(L 9697,1)],1)]),
  T 10,
  T 4,
  T 9,
  T 1,
  T 7,
  T 15,
  T 9,
  T 1,
  T 10,
  W 87 (N 154742504910672534393237113 5 [(L 2,3),(L 7,1),(L 661,1),(L 24197,1),(N 172766132675454481 13 [(L 2,4),(L 3,1),(L 5,1),(L 17,2),(L 619,1),(L 1091,1),(N 3688367 5 [(L 2,1),(L 11,1),(L 359,1),(L 467,1)],1)],1)]),
  T 8,
  W 34 (N 17211149279 11 [(L 2,1),(L 19,1),(L 2531,1),(N 178951 12 [(L 2,1),(L 3,1),(L 5,2),(L 1193,1)],1)]),
  T 22,
  T 12,
  T 21,
  T 9,
  T 7,
  T 8,
  T 12,
  T 5,
  T 2,
  T 7]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def rs7954 : List Row := [
  T 12,
  T 5,
  T 3,
  T 12,
  T 12,
  T 1,
  T 18,
  T 3,
  T 9,
  T 5,
  T 2,
  T 12,
  T 16,
  T 2,
  T 3,
  T 11,
  T 4,
  T 2,
  T 19,
  T 4,
  T 1,
  W 38 (N 274909408897 10 [(L 2,7),(L 3,1),(L 409,1),(N 1750391 13 [(L 2,1),(L 5,1),(N 175039 3 [(L 2,1),(L 3,1),(L 29173,1)],1)],1)]),
  T 3,
  T 3,
  T 12,
  T 14,
  T 7,
  T 8,
  T 9,
  T 6,
  T 10,
  T 11,
  T 1,
  T 13,
  T 6,
  T 8,
  T 1,
  T 5,
  T 2,
  T 12,
  T 8,
  W 49 (N 562949984994743 5 [(L 2,1),(L 89,1),(N 3162640365139 2 [(L 2,1),(L 3,1),(N 527106727523 2 [(L 2,1),(L 977,1),(N 269757793 5 [(L 2,5),(L 3,2),(N 936659 2 [(L 2,1),(L 269,1),(L 1741,1)],1)],1)],1)],1)]),
  W 55 (N 36028797050497679 7 [(L 2,1),(L 7,1),(N 379853 2 [(L 2,2),(L 11,1),(L 89,1),(L 97,1)],1),(N 6774951109 2 [(L 2,2),(L 3,1),(N 564579259 2 [(L 2,1),(L 3,1),(L 397,1),(N 237019 2 [(L 2,1),(L 3,1),(L 39503,1)],1)],1)],1)]),
  T 11,
  T 12,
  T 1,
  T 18,
  T 15]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def rs8002 : List Row := [
  W 37 (N 137470678067 2 [(L 2,1),(L 2879,1),(N 23874727 3 [(L 2,1),(L 3,1),(L 379,1),(L 10499,1)],1)]),
  W 29 (N 568667237 2 [(L 2,2),(N 142166809 19 [(L 2,3),(L 3,2),(L 7,1),(L 311,1),(L 907,1)],1)]),
  T 2,
  T 7,
  T 12,
  T 9,
  T 14,
  T 3,
  T 12,
  .except,
  T 10,
  T 4,
  T 20,
  T 21,
  T 7,
  T 4,
  T 5,
  T 9,
  T 6,
  T 12,
  T 1,
  T 18,
  T 2,
  T 3,
  T 16,
  T 10,
  T 14,
  T 16,
  T 5,
  W 42 (N 4398078427159 6 [(L 2,1),(L 3,1),(L 13,1),(L 353,1),(N 159732637 2 [(L 2,2),(L 3,1),(L 7,1),(L 227,1),(L 8377,1)],1)]),
  W 55 (N 36028797050784221 2 [(L 2,2),(L 5,1),(L 773,1),(N 2330452590607 6 [(L 2,1),(L 3,2),(L 7,1),(N 18495655481 3 [(L 2,3),(L 5,1),(N 462391387 3 [(L 2,1),(L 3,1),(L 6961,1),(L 11071,1)],1)],1)],1)]),
  T 12,
  T 21,
  T 18,
  T 11,
  T 3,
  T 13,
  T 5,
  T 7,
  T 7,
  T 8,
  T 13,
  T 22,
  T 15,
  W 28 (N 300583627 2 [(L 2,1),(L 3,1),(L 7,1),(L 31,1),(N 230863 3 [(L 2,1),(L 3,1),(L 109,1),(L 353,1)],1)]),
  T 18,
  T 15,
  T 4]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def rs8050 : List Row := [
  T 8,
  T 21,
  W 39 (N 549787921979 2 [(L 2,1),(L 509,1),(L 3989,1),(N 135389 2 [(L 2,2),(L 11,1),(L 17,1),(L 181,1)],1)]),
  W 31 (N 2179663901 2 [(L 2,2),(L 5,2),(N 21796639 3 [(L 2,1),(L 3,1),(N 3632773 5 [(L 2,2),(L 3,1),(L 11,1),(L 13,1),(L 29,1),(L 73,1)],1)],1)]),
  T 4,
  T 1,
  T 19,
  T 23,
  T 9,
  T 1,
  T 6,
  T 3,
  T 1,
  W 34 (N 17212105619 2 [(L 2,1),(L 43,1),(L 353,1),(N 566971 2 [(L 2,1),(L 3,1),(L 5,1),(L 18899,1)],1)]),
  T 15,
  T 16,
  T 17,
  T 18,
  T 7,
  T 3,
  T 8,
  T 13,
  T 3,
  T 7,
  W 32 (N 4327308199 3 [(L 2,1),(L 3,4),(L 193,1),(N 138403 2 [(L 2,1),(L 3,3),(L 11,1),(L 233,1)],1)]),
  T 5,
  T 7,
  T 8,
  W 32 (N 4327340377 7 [(L 2,3),(L 3,1),(L 71,1),(N 2539519 3 [(L 2,1),(L 3,1),(L 151,1),(L 2803,1)],1)]),
  T 1,
  T 7,
  T 11,
  T 21,
  T 14,
  T 15,
  T 24,
  T 13,
  T 17,
  T 6,
  T 11,
  T 4,
  T 13,
  T 10,
  T 4,
  T 12,
  T 1,
  W 94 (N 19807040628566084398418007587 2 [(L 2,1),(L 181,1),(N 54715581846867636459718253 2 [(L 2,2),(L 13,1),(L 17,2),(N 3640909092817915654759 3 [(L 2,1),(L 3,2),(L 11,1),(L 7039,1),(N 2612363938301839 6 [(L 2,1),(L 3,1),(L 7,3),(L 41,1),(L 1301,1),(N 23797271 7 [(L 2,1),(L 5,1),(L 7,1),(L 73,1),(L 4657,1)],1)],1)],1)],1)]),
  T 3]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def rs8098 : List Row := [
  T 5,
  T 2,
  T 6,
  T 7,
  T 4,
  T 18,
  T 7,
  T 4,
  T 4,
  T 1,
  T 3,
  T 3,
  T 12,
  T 14,
  T 18,
  T 12,
  T 16,
  T 10,
  T 2,
  T 8,
  T 20,
  T 13,
  T 10,
  T 8,
  T 8,
  T 5,
  T 19,
  T 12,
  T 12,
  W 33 (N 8622695057 3 [(L 2,4),(L 43,1),(L 409,1),(L 30643,1)]),
  T 6,
  T 11,
  T 12,
  T 13,
  T 3,
  T 12,
  T 4,
  T 17,
  T 7,
  T 11,
  T 12,
  W 34 (N 17212718749 10 [(L 2,2),(L 3,1),(L 23,1),(N 62364923 2 [(L 2,1),(L 73,1),(L 347,1),(L 1231,1)],1)]),
  T 7,
  T 3,
  T 4,
  T 18,
  T 2,
  T 7]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def rs8146 : List Row := [
  T 12,
  T 9,
  T 19,
  T 8,
  T 12,
  T 1,
  T 10,
  T 4,
  T 1,
  W 58 (N 288230376184496497 5 [(L 2,4),(L 3,2),(L 557,1),(N 3593536507387 5 [(L 2,1),(L 3,3),(L 7,1),(N 9506710337 3 [(L 2,6),(L 23,1),(L 593,1),(L 10891,1)],1)],1)]),
  T 6,
  T 8,
  T 13,
  T 9,
  T 7,
  T 7,
  T 8,
  T 13,
  T 2,
  T 3,
  T 4,
  T 2,
  W 39 (N 549788858273 3 [(L 2,5),(N 17180901821 3 [(L 2,2),(L 5,1),(N 859045091 2 [(L 2,1),(L 5,1),(N 85904509 2 [(L 2,2),(L 3,1),(N 7158709 7 [(L 2,2),(L 3,2),(L 29,1),(L 6857,1)],1)],1)],1)],1)]),
  T 12,
  T 1,
  W 42 (N 4398079555489 17 [(L 2,5),(L 3,1),(L 31,1),(N 1477849313 3 [(L 2,5),(N 46182791 7 [(L 2,1),(L 5,1),(L 29,1),(L 163,1),(L 977,1)],1)],1)]),
  T 3,
  W 68 (N 295147905179385675421 2 [(L 2,2),(L 3,2),(L 5,1),(L 683,1),(N 2400747561244393 5 [(L 2,3),(L 3,1),(L 53,1),(N 1887380158211 2 [(L 2,1),(L 5,1),(L 31,1),(N 6088323091 2 [(L 2,1),(L 3,1),(L 5,1),(L 457,1),(N 444079 3 [(L 2,1),(L 3,2),(L 24671,1)],1)],1)],1)],1)]),
  T 5,
  T 6,
  T 2,
  T 8,
  T 4,
  T 13,
  T 3,
  T 4,
  W 208 (N 411376139330301510538742295639337626245683966408394965868948581 2 [(L 2,2),(L 3,1),(L 5,1),(L 109,1),(N 102031 3 [(L 2,1),(L 3,1),(L 5,1),(L 19,1),(L 179,1)],1),(N 3879797 2 [(L 2,2),(L 797,1),(L 1217,1)],1),(N 158898648631053221701099231715323698410413293161 3 [(L 2,3),(L 5,1),(N 8219881 11 [(L 2,3),(L 3,4),(L 5,1),(L 43,1),(L 59,1)],1),(N 645354293 2 [(L 2,2),(L 11,1),(N 14667143 5 [(L 2,1),(L 7,1),(N 1047653 2 [(L 2,2),(L 43,1),(L 6091,1)],1)],1)],1),(N 2001507865597 6 [(L 2,2),(L 3,3),(N 18532480237 2 [(L 2,2),(L 3,1),(N 1544373353 3 [(L 2,3),(L 19,1),(N 10160351 11 [(L 2,1),(L 5,2),(N 203207 5 [(L 2,1),(N 101603 2 [(L 2,1),(L 37,1),(L 1373,1)],1)],1)],1)],1)],1)],1),(N 374144338207157729 3 [(L 2,5),(L 7,1),(L 17,1),(N 98252189655241 21 [(L 2,3),(L 3,1),(L 5,1),(L 41,1),(L 4253,1),(N 4695499 2 [(L 2,1),(L 3,2),(N 260861 2 [(L 2,2),(L 5,1),(L 13043,1)],1)],1)],1)],1)],1)]),
  W 33 (N 8623149917 2 [(L 2,2),(N 2155787479 6 [(L 2,1),(L 3,2),(L 13,1),(N 9212767 3 [(L 2,1),(L 3,1),(L 31,1),(L 49531,1)],1)],1)]),
  T 15,
  T 8,
  T 4,
  T 1,
  T 6,
  T 8,
  T 9,
  T 1,
  T 3,
  T 3]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def rs8194 : List Row := [
  T 5,
  W 45 (N 35184405304157 2 [(L 2,2),(L 53,1),(L 101,1),(N 1643209663 5 [(L 2,1),(L 3,1),(L 109,1),(N 2512553 3 [(L 2,3),(L 7,1),(L 44867,1)],1)],1)]),
  T 15,
  T 4,
  T 8,
  T 1,
  T 18,
  T 4,
  T 13,
  T 5,
  W 30 (N 1107153049 11 [(L 2,3),(L 3,1),(N 46131377 3 [(L 2,4),(L 23,1),(L 67,1),(L 1871,1)],1)]),
  T 4,
  T 8,
  T 9,
  T 6,
  T 7,
  T 4,
  T 1,
  T 23,
  T 11,
  W 28 (N 301944847 3 [(L 2,1),(L 3,1),(L 7,1),(L 19,1),(L 367,1),(L 1031,1)]),
  T 1,
  T 2,
  T 12,
  T 4,
  T 5,
  T 7,
  T 11,
  T 4,
  T 13,
  T 7,
  T 4,
  T 13,
  T 1,
  T 14,
  T 8,
  T 12,
  T 22,
  T 7,
  T 19,
  T 4,
  T 10,
  T 26,
  T 12,
  T 8,
  T 1,
  T 15,
  T 8]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def rs8242 : List Row := [
  T 4,
  T 5,
  T 2,
  T 4,
  T 8,
  T 1,
  T 7,
  T 12,
  T 16,
  T 13,
  T 18,
  T 3,
  T 24,
  T 9,
  T 15,
  W 31 (N 2181321299 2 [(L 2,1),(L 13,1),(L 79,1),(L 109,1),(L 9743,1)]),
  T 4,
  T 14,
  T 7,
  T 15,
  T 1,
  T 13,
  W 54 (N 18014398543188139 11 [(L 2,1),(L 3,1),(L 7,1),(L 13,1),(N 32993403925253 2 [(L 2,2),(L 67,1),(L 5309,1),(L 4391,1),(L 5281,1)],1)]),
  T 4,
  T 1,
  T 22,
  T 3,
  T 4,
  T 5,
  T 1,
  T 11,
  T 16,
  T 9,
  T 18,
  T 2,
  T 4,
  T 4,
  T 10,
  T 15,
  T 7,
  T 4,
  T 18,
  T 11,
  T 3,
  T 12,
  W 41 (N 2199057257933 2 [(L 2,2),(N 549764314483 3 [(L 2,1),(L 3,1),(L 37,1),(L 53,1),(N 46724827 2 [(L 2,1),(L 3,1),(N 7787471 19 [(L 2,1),(L 5,1),(L 523,1),(L 1489,1)],1)],1)],1)]),
  W 34 (N 17213937569 3 [(L 2,5),(N 537935549 2 [(L 2,2),(L 21269,1),(L 6323,1)],1)]),
  T 7]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def rs8290 : List Row := [
  T 1,
  W 45 (N 35184406091213 3 [(L 2,2),(L 7,1),(L 31,1),(L 929,1),(L 1223,1),(L 35677,1)]),
  T 3,
  T 16,
  T 5,
  T 9,
  T 7,
  T 12,
  W 28 (N 302636041 23 [(L 2,3),(L 3,1),(L 5,1),(L 7,1),(L 17,1),(L 21193,1)]),
  T 1,
  T 26,
  T 12,
  T 8,
  W 45 (N 35184406190243 2 [(L 2,1),(L 19,1),(N 925905426059 2 [(L 2,1),(L 2399,1),(N 192977371 15 [(L 2,1),(L 3,3),(L 5,1),(L 17,1),(L 42043,1)],1)],1)]),
  T 3,
  T 23,
  T 17,
  T 1,
  T 14,
  T 15,
  T 8,
  T 1,
  T 10,
  T 3,
  T 4,
  T 6,
  T 2,
  T 8,
  T 9,
  T 22,
  T 6,
  T 23,
  T 12,
  T 6,
  T 3,
  T 4,
  T 17,
  T 21,
  T 6,
  T 7,
  T 12,
  T 21,
  T 2,
  T 4,
  T 1,
  T 10,
  T 22,
  T 3]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def rs8338 : List Row := [
  T 13,
  T 2,
  T 3,
  T 7,
  T 24,
  T 13,
  W 31 (N 2182040789 2 [(L 2,2),(L 19,1),(L 179,1),(N 160397 2 [(L 2,2),(L 40099,1)],1)]),
  T 23,
  T 1,
  T 1,
  T 6,
  T 7,
  T 4,
  T 6,
  T 3,
  T 12,
  W 28 (N 303100757 2 [(L 2,2),(L 7,1),(L 239,1),(L 45293,1)]),
  T 6,
  T 7,
  T 15,
  T 9,
  T 10,
  T 15,
  T 12,
  T 1,
  W 34 (N 17214559469 2 [(L 2,2),(L 37,1),(L 317,1),(N 366923 2 [(L 2,1),(N 183461 7 [(L 2,2),(L 5,1),(L 9173,1)],1)],1)]),
  T 19,
  T 19,
  T 8,
  T 10,
  T 11,
  T 8,
  T 12,
  T 13,
  T 3,
  T 27,
  T 1,
  W 106 (N 81129638414606681695789039336379 2 [(L 2,1),(L 11,1),(L 13763,1),(N 494304443 2 [(L 2,1),(N 247152221 2 [(L 2,2),(L 5,1),(L 7,1),(L 317,1),(L 5569,1)],1)],1),(N 542062340067551911 12 [(L 2,1),(L 3,1),(L 5,1),(N 18068744668918397 2 [(L 2,2),(L 17,1),(L 37,1),(L 3607,1),(L 38273,1),(L 52021,1)],1)],1)]),
  T 19,
  T 4,
  T 12,
  T 2,
  T 19,
  T 12,
  T 1,
  T 5,
  T 23,
  T 8]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def rs8386 : List Row := [
  T 1,
  T 17,
  W 31 (N 2182407551 7 [(L 2,1),(L 5,2),(N 43648151 14 [(L 2,1),(L 5,2),(L 7,1),(L 13,1),(L 53,1),(L 181,1)],1)]),
  T 7,
  T 5,
  T 2,
  T 19,
  T 11,
  T 1,
  W 37 (N 137473885733 2 [(L 2,2),(L 2851,1),(N 12054883 2 [(L 2,1),(L 3,1),(L 7,2),(L 131,1),(L 313,1)],1)]),
  T 3,
  T 8,
  T 4,
  T 10,
  T 10,
  T 16,
  T 21,
  T 9,
  T 7,
  T 4,
  T 12,
  W 90 (N 1237940039285380274933714627 2 [(L 2,1),(N 160403 2 [(L 2,1),(L 11,1),(L 23,1),(L 317,1)],1),(N 6347903431 3 [(L 2,1),(L 3,1),(L 5,1),(L 11,1),(L 139,1),(N 138389 2 [(L 2,2),(L 29,1),(L 1193,1)],1)],1),(N 607892543341 6 [(L 2,2),(L 3,1),(L 5,1),(L 23,1),(L 457,1),(N 963899 2 [(L 2,1),(L 13,1),(L 131,1),(L 283,1)],1)],1)]),
  T 3,
  T 12,
  W 32 (N 4330066927 5 [(L 2,1),(L 3,1),(L 131,1),(N 5508991 3 [(L 2,1),(L 3,2),(L 5,1),(L 61211,1)],1)]),
  T 6,
  T 2,
  T 4,
  T 21,
  T 25,
  T 23,
  T 12,
  T 13,
  W 65 (N 36893488147454002067 2 [(L 2,1),(L 109,1),(L 127,1),(L 3037,1),(L 32713,1),(N 13412951 13 [(L 2,1),(L 5,2),(L 457,1),(L 587,1)],1)]),
  T 18,
  T 3,
  T 8,
  T 18,
  T 3,
  T 4,
  T 24,
  T 13,
  T 7,
  T 15,
  T 1,
  T 2,
  T 3,
  T 3]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def rs8434 : List Row := [
  T 8,
  T 6,
  T 6,
  T 11,
  T 12,
  W 42 (N 4398081770107 3 [(L 2,1),(L 3,2),(L 1361,1),(L 2837,1),(L 63281,1)]),
  T 11,
  W 35 (N 34395072989 2 [(L 2,2),(L 23,1),(L 6091,1),(L 61379,1)]),
  T 9,
  T 6,
  T 15,
  T 16,
  T 17,
  T 2,
  T 14,
  T 11,
  T 4,
  T 13,
  T 2,
  T 16,
  T 12,
  T 5,
  T 3,
  T 3,
  T 12,
  T 9,
  T 3,
  T 12,
  T 16,
  W 37 (N 137474456423 5 [(L 2,1),(N 68737228211 2 [(L 2,1),(L 5,1),(L 7,1),(N 981960403 3 [(L 2,1),(L 3,1),(L 31,1),(N 5279357 2 [(L 2,2),(N 1319839 6 [(L 2,1),(L 3,1),(L 13,1),(L 16921,1)],1)],1)],1)],1)]),
  T 2,
  T 23,
  T 12,
  T 1,
  T 3,
  T 7,
  T 24,
  T 5,
  T 18,
  T 11,
  T 5,
  T 1,
  W 34 (N 17215507087 3 [(L 2,1),(L 3,1),(L 29009,1),(N 98909 2 [(L 2,2),(L 79,1),(L 313,1)],1)]),
  T 12,
  T 13,
  T 2,
  W 107 (N 162259276829213363391578045345879 13 [(L 2,1),(L 4021,1),(L 4271,1),(N 2367923 2 [(L 2,1),(N 1183961 3 [(L 2,3),(L 5,1),(L 29599,1)],1)],1),(N 3727313 3 [(L 2,4),(L 29,2),(L 277,1)],1),(N 535244798971 2 [(L 2,1),(L 3,2),(L 5,1),(L 7,1),(L 1109,1),(N 766091 6 [(L 2,1),(L 5,1),(L 13,1),(L 71,1),(L 83,1)],1)],1)]),
  T 8]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def rs8482 : List Row := [
  T 16,
  T 9,
  T 14,
  T 8,
  T 4,
  T 9,
  T 19,
  T 3,
  T 1,
  T 1,
  T 2,
  T 8,
  T 12,
  T 9,
  T 2,
  T 7,
  T 9,
  T 2,
  W 30 (N 1109616509 2 [(L 2,2),(L 7,1),(L 11,1),(L 13,1),(L 23,1),(L 12049,1)]),
  T 11,
  T 8,
  T 6,
  T 14,
  T 3,
  T 16,
  T 10,
  T 7,
  T 4,
  T 21,
  T 13,
  T 2,
  T 15,
  T 8,
  T 5,
  W 46 (N 70368780052349 2 [(L 2,2),(N 17592195013087 3 [(L 2,1),(L 3,1),(L 73,1),(N 225037 2 [(L 2,2),(L 3,2),(L 7,1),(L 19,1),(L 47,1)],1),(N 178481 3 [(L 2,4),(L 5,1),(L 23,1),(L 97,1)],1)],1)]),
  T 4,
  T 8,
  T 22,
  T 27,
  T 8,
  W 32 (N 4331011591 3 [(L 2,1),(L 3,2),(L 5,1),(L 61,1),(N 788891 2 [(L 2,1),(L 5,1),(N 78889 11 [(L 2,3),(L 3,1),(L 19,1),(L 173,1)],1)],1)]),
  T 9,
  T 2,
  T 8,
  W 32 (N 4331045561 3 [(L 2,3),(L 5,1),(N 108276139 2 [(L 2,1),(L 3,2),(L 53,1),(N 113497 5 [(L 2,3),(L 3,1),(L 4729,1)],1)],1)]),
  T 13,
  T 15,
  T 12]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def rs8530 : List Row := [
  T 4,
  W 33 (N 8626046843 2 [(L 2,1),(L 7,1),(N 616146203 5 [(L 2,1),(L 7,1),(L 569,1),(N 77347 3 [(L 2,1),(L 3,2),(L 4297,1)],1)],1)]),
  T 10,
  T 7,
  T 21,
  W 58 (N 288230376187645747 3 [(L 2,1),(L 3,1),(L 64333,1),(N 6934121 3 [(L 2,3),(L 5,1),(L 229,1),(L 757,1)],1),(N 107687 5 [(L 2,1),(L 23,1),(L 2341,1)],1)]),
  T 14,
  T 3,
  T 4,
  T 14,
  T 11,
  W 52 (N 4503599663406301 2 [(L 2,2),(L 3,2),(L 5,2),(L 727,1),(L 8081,1),(N 851761 29 [(L 2,4),(L 3,2),(L 5,1),(L 7,1),(L 13,2)],1)]),
  T 8,
  T 18,
  T 22,
  T 7,
  T 12,
  T 1,
  T 23,
  T 8,
  W 28 (N 304751959 3 [(L 2,1),(L 3,1),(L 7,1),(N 7255999 3 [(L 2,1),(L 3,2),(L 491,1),(L 821,1)],1)]),
  T 1,
  T 2,
  T 12,
  T 8,
  T 6,
  T 3,
  T 24,
  T 8,
  T 2,
  T 10,
  T 27,
  T 1,
  T 17,
  T 2,
  T 8,
  T 12,
  T 9,
  T 3,
  T 8,
  T 8,
  T 1,
  T 7,
  T 3,
  T 4,
  W 30 (N 1110254609 3 [(L 2,4),(N 69390913 5 [(L 2,6),(L 3,1),(N 361411 2 [(L 2,1),(L 3,1),(L 5,1),(L 7,1),(L 1721,1)],1)],1)]),
  T 6,
  T 24]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def rs8578 : List Row := [
  T 13,
  T 5,
  T 18,
  T 16,
  T 12,
  W 38 (N 274914419729 3 [(L 2,4),(L 13,1),(L 31,1),(N 42635611 2 [(L 2,1),(L 3,2),(L 5,1),(N 473729 3 [(L 2,7),(L 3701,1)],1)],1)]),
  T 19,
  T 11,
  T 4,
  T 1,
  T 18,
  T 3,
  T 25,
  W 122 (N 5316911983139663491615228241157244519 3 [(L 2,1),(L 3,1),(N 101197 2 [(L 2,2),(L 3,3),(L 937,1)],1),(N 14232187 2 [(L 2,1),(L 3,4),(N 87853 2 [(L 2,2),(L 3,1),(L 7321,1)],1)],1),(N 66481916021 2 [(L 2,2),(L 5,1),(L 13,1),(L 83,1),(L 113,1),(L 137,1),(L 199,1)],1),(N 9254765391187 2 [(L 2,1),(L 3,1),(L 7,1),(L 241,1),(L 25889,1),(L 35317,1)],1)]),
  T 2,
  T 4,
  W 53 (N 9007199291219603 2 [(L 2,1),(L 11,1),(L 41,1),(L 30181,1),(N 330864071 17 [(L 2,1),(L 5,1),(L 937,1),(L 35311,1)],1)]),
  W 46 (N 70368780724639 3 [(L 2,1),(L 3,1),(L 11,2),(L 43,1),(L 641,1),(N 3516551 11 [(L 2,1),(L 5,2),(L 53,1),(L 1327,1)],1)]),
  T 6,
  T 3,
  T 20,
  W 30 (N 1110459989 2 [(L 2,2),(L 11,1),(L 83,1),(N 304069 2 [(L 2,2),(L 3,1),(L 25339,1)],1)]),
  T 3,
  T 16,
  T 8,
  T 6,
  W 39 (N 549792497783 5 [(L 2,1),(L 11,1),(L 233,1),(L 5557,1),(L 19301,1)]),
  T 8,
  T 4,
  T 13,
  T 6,
  T 16,
  T 20,
  T 25,
  T 2,
  T 12,
  T 20,
  T 26,
  T 7,
  T 7,
  T 16,
  T 9,
  T 6,
  T 3,
  T 4,
  T 5,
  T 23,
  T 3]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def rs8626 : List Row := [
  T 1,
  T 9,
  T 6,
  T 7,
  T 4,
  W 33 (N 8626901693 2 [(L 2,2),(L 16823,1),(N 128201 3 [(L 2,3),(L 5,2),(L 641,1)],1)]),
  T 2,
  T 4,
  T 12,
  W 30 (N 1110769139 2 [(L 2,1),(L 331,1),(N 1677899 2 [(L 2,1),(N 838949 2 [(L 2,2),(L 11,1),(L 23,1),(L 829,1)],1)],1)]),
  T 15,
  T 4,
  T 12,
  W 30 (N 1110803569 11 [(L 2,4),(L 3,1),(L 7,1),(N 3305963 2 [(L 2,1),(L 11,2),(L 19,1),(L 719,1)],1)]),
  T 19,
  T 16,
  T 21,
  T 13,
  T 19,
  T 15,
  T 8,
  T 2,
  T 3,
  T 19,
  T 1,
  T 5,
  T 19,
  T 23,
  T 8,
  T 10,
  W 31 (N 2184683273 3 [(L 2,3),(N 273085409 3 [(L 2,5),(L 73,1),(N 116903 5 [(L 2,1),(L 58451,1)],1)],1)]),
  T 12,
  T 12,
  T 13,
  T 15,
  T 3,
  T 1,
  T 6,
  T 7,
  W 40 (N 1099548827401 7 [(L 2,3),(L 3,1),(L 5,2),(L 181,1),(N 10124759 7 [(L 2,1),(L 7,1),(L 17,1),(L 19,1),(L 2239,1)],1)]),
  W 108 (N 324518553658426726783156057200217 13 [(L 2,3),(L 3,3),(L 101,1),(N 1260396499 2 [(L 2,1),(L 3,1),(L 41,1),(L 53,1),(N 96671 7 [(L 2,1),(L 5,1),(L 7,1),(L 1381,1)],1)],1),(N 11802043706037543599 7 [(L 2,1),(N 5901021853018771799 11 [(L 2,1),(L 11,3),(L 37,1),(L 463,1),(L 62219,1),(N 2079761 6 [(L 2,4),(L 5,1),(L 25997,1)],1)],1)],1)]),
  T 2,
  T 18,
  T 3,
  T 1,
  T 1,
  T 10,
  T 8]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def rs8674 : List Row := [
  T 1,
  T 18,
  T 2,
  T 7,
  T 12,
  T 1,
  T 11,
  T 4,
  T 4,
  T 6,
  W 34 (N 17217284759 11 [(L 2,1),(L 19,1),(L 233,1),(N 1944577 5 [(L 2,10),(L 3,2),(L 211,1)],1)]),
  T 4,
  T 13,
  T 2,
  W 51 (N 2251799850988451 6 [(L 2,1),(L 5,2),(L 7,1),(N 6433713859967 5 [(L 2,1),(N 3216856929983 5 [(L 2,1),(L 16661,1),(N 96538531 3 [(L 2,1),(L 3,1),(L 5,1),(L 11,1),(N 292541 2 [(L 2,2),(L 5,1),(L 14627,1)],1)],1)],1)],1)]),
  T 23,
  T 16,
  T 1,
  T 2,
  T 4,
  T 24,
  T 25,
  T 2,
  T 3,
  T 13,
  T 2,
  T 26,
  T 8,
  T 8,
  W 74 (N 18889465931478618088919 11 [(L 2,1),(N 39240933107 2 [(L 2,1),(L 337,1),(L 683,1),(N 85243 3 [(L 2,1),(L 3,1),(L 14207,1)],1)],1),(N 240685738537 5 [(L 2,3),(L 3,1),(L 12011,1),(N 834949 6 [(L 2,2),(L 3,5),(L 859,1)],1)],1)]),
  T 2,
  T 11,
  T 12,
  T 1,
  T 14,
  T 8,
  T 4,
  T 5,
  T 7,
  T 19,
  T 16,
  T 1,
  W 139 (N 696898287454081973172991196020261333848641 3 [(L 2,6),(L 5,1),(L 13,1),(L 19,1),(L 53,1),(L 9463,1),(N 17579954876977781144016026262769 22 [(L 2,4),(L 3,3),(L 17,1),(L 733,1),(N 3265736296685990130692209 7 [(L 2,4),(L 3,2),(L 13,1),(L 19,1),(L 23,1),(L 1621,1),(N 2462696067917507 2 [(L 2,1),(L 19,1),(N 2028401 3 [(L 2,4),(L 5,2),(L 11,1),(L 461,1)],1),(N 31950187 5 [(L 2,1),(L 3,1),(L 83,1),(L 64157,1)],1)],1)],1)],1)]),
  T 8,
  T 12,
  T 10,
  T 3,
  T 7]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def rs8722 : List Row := [
  T 8,
  W 274 (N 30354201441027016733116592294117482916287606860189680019559568902170379456367079809 3 [(L 2,7),(L 37,2),(L 97,1),(L 179,1),(L 64109,1),(N 204728357731 2 [(L 2,1),(L 3,1),(L 5,1),(L 13,1),(L 313,1),(L 499,1),(L 3361,1)],1),(N 27645057749 2 [(L 2,2),(L 7,3),(L 11,1),(L 61,1),(L 30029,1)],1),(N 27495784929755698497999622367715838448194052803 2 [(L 2,1),(L 3,1),(L 439,1),(L 613,1),(N 72900349663 3 [(L 2,1),(L 3,1),(L 7,2),(L 4261,1),(L 58193,1)],1),(N 281084150455907 5 [(L 2,1),(L 7,2),(L 19,1),(L 23,1),(L 107,1),(L 983,1),(L 62401,1)],1),(N 831043788772541 2 [(L 2,2),(L 5,1),(L 7,1),(N 5936027062661 2 [(L 2,2),(L 5,1),(L 61,1),(L 739,1),(N 6584027 2 [(L 2,1),(L 23,1),(L 41,1),(L 3491,1)],1)],1)],1)],1)]),
  T 2,
  T 11,
  T 16,
  T 22,
  T 6,
  T 3,
  T 9,
  T 25,
  T 2,
  T 16,
  T 13,
  T 18,
  T 3,
  T 19,
  T 16,
  W 94 (N 19807040628566084398423359919 3 [(L 2,1),(L 3,1),(L 73,1),(L 389,1),(L 52489,1),(N 781603507 2 [(L 2,1),(L 3,4),(L 443,1),(L 10891,1)],1),(N 2833616563 5 [(L 2,1),(L 3,1),(L 7,1),(N 67467061 2 [(L 2,2),(L 3,3),(L 5,1),(L 103,1),(L 1213,1)],1)],1)]),
  T 10,
  T 3,
  T 1,
  W 29 (N 574842167 5 [(L 2,1),(L 5023,1),(L 57221,1)]),
  T 15,
  T 7,
  T 5,
  W 29 (N 574877033 3 [(L 2,3),(L 17,1),(N 4227037 5 [(L 2,2),(L 3,1),(L 11,1),(L 31,1),(L 1033,1)],1)]),
  T 6,
  T 4,
  T 4,
  T 22,
  T 19,
  T 3,
  T 1,
  T 25,
  T 14,
  T 19,
  T 8,
  T 9,
  T 10,
  T 8,
  T 24,
  T 6,
  T 2,
  T 15,
  T 8,
  T 2,
  W 39 (N 549793915973 2 [(L 2,2),(L 7,1),(L 31,2),(L 83,1),(N 246173 2 [(L 2,2),(L 61543,1)],1)]),
  T 3]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def rs8770 : List Row := [
  T 16,
  T 2,
  T 2,
  T 4,
  T 5,
  W 30 (N 1111983709 6 [(L 2,2),(L 3,1),(L 11,2),(L 347,1),(L 2207,1)]),
  T 14,
  T 12,
  T 9,
  T 10,
  T 23,
  T 15,
  T 17,
  T 5,
  T 7,
  T 8,
  T 4,
  T 2,
  W 43 (N 8796131264093 2 [(L 2,2),(N 145267 2 [(L 2,1),(L 3,1),(L 11,1),(L 31,1),(L 71,1)],1),(N 15137869 2 [(L 2,2),(L 3,1),(N 1261489 13 [(L 2,4),(L 3,1),(L 41,1),(L 641,1)],1)],1)]),
  T 20,
  T 1,
  T 6,
  T 2,
  T 3,
  T 8,
  W 65 (N 36893488147457214047 5 [(L 2,1),(L 73,1),(L 137,1),(L 1213,1),(N 3022963 2 [(L 2,1),(L 3,1),(N 503827 2 [(L 2,1),(L 3,1),(L 131,1),(L 641,1)],1)],1),(N 503017 5 [(L 2,3),(L 3,1),(L 20959,1)],1)]),
  T 7,
  T 16,
  T 8,
  T 2,
  W 30 (N 1112202659 7 [(L 2,1),(L 7,1),(L 19,1),(N 4181213 2 [(L 2,2),(L 7,1),(L 59,1),(L 2531,1)],1)]),
  T 4,
  T 9,
  T 6,
  W 62 (N 4611686018465603557 2 [(L 2,2),(L 3,3),(N 42700796467274107 2 [(L 2,1),(L 3,2),(L 7,1),(L 367,1),(N 923420190893 2 [(L 2,2),(L 29,1),(L 3251,1),(N 2448637 14 [(L 2,2),(L 3,1),(L 419,1),(L 487,1)],1)],1)],1)]),
  T 16,
  T 4,
  T 2,
  T 3,
  T 7,
  T 4,
  T 22,
  T 10,
  T 23,
  T 1,
  T 10,
  T 27,
  T 8]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def rs8818 : List Row := [
  T 5,
  T 9,
  T 15,
  T 4,
  T 12,
  T 26,
  T 10,
  T 15,
  T 8,
  W 61 (N 2305843009252119713 3 [(L 2,5),(L 23,1),(L 53,1),(N 101879 7 [(L 2,1),(L 7,1),(L 19,1),(L 383,1)],1),(L 7253,1),(N 79997 2 [(L 2,2),(L 7,1),(L 2857,1)],1)]),
  T 15,
  T 7,
  T 25,
  T 26,
  T 3,
  T 8,
  T 12,
  T 18,
  T 2,
  T 15,
  W 37 (N 137477686673 5 [(L 2,4),(L 43,1),(L 3673,1),(L 54403,1)]),
  T 13,
  T 6,
  T 12,
  T 8,
  W 38 (N 274916675359 12 [(L 2,1),(L 3,2),(L 13,1),(N 244813 5 [(L 2,2),(L 3,1),(L 23,1),(L 887,1)],1),(L 4799,1)]),
  T 2,
  T 8,
  T 21,
  T 1,
  T 7,
  T 4,
  T 4,
  T 1,
  T 18,
  T 15,
  T 8,
  T 6,
  T 2,
  T 4,
  T 16,
  W 61 (N 2305843009252400753 3 [(L 2,4),(L 14639,1),(N 1090459 3 [(L 2,1),(L 3,2),(L 29,1),(L 2089,1)],1),(N 9027947 2 [(L 2,1),(N 4513973 2 [(L 2,2),(L 31,1),(L 59,1),(L 617,1)],1)],1)]),
  T 19,
  T 16,
  T 8,
  T 6,
  T 2,
  T 3]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def rs8866 : List Row := [
  T 12,
  T 2,
  T 7,
  T 7,
  T 4,
  T 21,
  T 10,
  T 24,
  T 12,
  T 18,
  T 3,
  W 28 (N 307592281 19 [(L 2,3),(L 3,2),(L 5,1),(N 854423 5 [(L 2,1),(L 31,1),(L 13781,1)],1)]),
  T 12,
  T 2,
  T 19,
  T 7,
  T 4,
  T 25,
  T 14,
  T 3,
  T 13,
  T 1,
  T 23,
  T 8,
  T 1,
  T 2,
  T 15,
  T 23,
  T 12,
  W 46 (N 70368783334489 7 [(L 2,3),(L 3,2),(L 9697,1),(N 100788307 2 [(L 2,1),(L 3,1),(L 479,1),(L 35069,1)],1)]),
  T 22,
  T 4,
  T 8,
  T 1,
  T 11,
  T 4,
  T 4,
  W 29 (N 576249287 5 [(L 2,1),(N 288124643 2 [(L 2,1),(L 13,1),(L 53,1),(N 209089 7 [(L 2,6),(L 3,3),(L 11,2)],1)],1)]),
  T 14,
  W 43 (N 8796132294161 3 [(L 2,4),(L 5,1),(L 83,1),(N 1324718719 3 [(L 2,1),(L 3,1),(L 23,1),(L 97,1),(N 98963 2 [(L 2,1),(L 49481,1)],1)],1)]),
  T 17,
  W 49 (N 562949992657823 5 [(L 2,1),(L 7,1),(L 11,1),(L 15629,1),(N 233893367 5 [(L 2,1),(L 7,2),(N 2386667 2 [(L 2,1),(L 19,1),(L 181,1),(L 347,1)],1)],1)]),
  T 6,
  T 4,
  T 1,
  T 6,
  T 2,
  T 3]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def rs8914 : List Row := [
  T 16,
  T 9,
  T 7,
  T 8,
  T 4,
  T 2,
  T 7,
  T 16,
  T 21,
  T 5,
  W 34 (N 17219389679 7 [(L 2,1),(N 67289 3 [(L 2,3),(L 13,1),(L 647,1)],1),(N 127951 3 [(L 2,1),(L 3,1),(L 5,2),(L 853,1)],1)]),
  T 7,
  T 13,
  T 9,
  T 6,
  T 4,
  T 5,
  W 34 (N 17219451937 5 [(L 2,5),(L 3,1),(L 19,1),(L 419,1),(L 22531,1)]),
  T 10,
  T 15,
  T 9,
  T 1,
  W 42 (N 4398086067169 13 [(L 2,5),(L 3,1),(L 173,1),(N 264817321 13 [(L 2,3),(L 3,1),(L 5,1),(N 2206811 2 [(L 2,1),(L 5,1),(N 220681 7 [(L 2,3),(L 3,2),(L 5,1),(L 613,1)],1)],1)],1)]),
  T 7,
  T 4,
  T 21,
  T 10,
  T 4,
  T 17,
  T 9,
  T 2,
  T 12,
  T 16,
  T 1,
  T 23,
  T 3,
  T 1,
  T 14,
  T 27,
  T 11,
  T 8,
  T 9,
  T 6,
  T 8,
  T 4,
  T 1,
  T 10,
  T 15]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def rs8962 : List Row := [
  T 1,
  T 9,
  T 3,
  T 7,
  T 12,
  T 1,
  T 7,
  T 15,
  T 1,
  T 22,
  T 10,
  T 12,
  T 8,
  T 5,
  W 34 (N 17219853337 5 [(L 2,3),(L 3,1),(L 7,1),(L 163,1),(L 431,1),(L 1459,1)]),
  T 12,
  T 12,
  T 21,
  T 19,
  T 8,
  T 8,
  T 17,
  T 2,
  W 43 (N 8796133006361 3 [(L 2,3),(L 5,1),(L 7,1),(N 31414760737 7 [(L 2,5),(L 3,1),(N 327237091 2 [(L 2,1),(L 3,1),(L 5,1),(L 127,1),(N 85889 3 [(L 2,7),(L 11,1),(L 61,1)],1)],1)],1)]),
  T 1,
  T 18,
  W 127 (N 170141183460469231731687303715923368819 2 [(L 2,1),(L 157,2),(L 4493,1),(N 768145923723311806698552930037 2 [(L 2,2),(L 3,1),(L 677,1),(N 80929 19 [(L 2,5),(L 3,2),(L 281,1)],1),(N 443761 17 [(L 2,4),(L 3,1),(L 5,1),(L 43,2)],1),(N 497689 7 [(L 2,3),(L 3,1),(L 89,1),(L 233,1)],1),(N 5290082779 2 [(L 2,1),(L 3,1),(L 829,1),(N 1063547 2 [(L 2,1),(L 11,1),(L 29,1),(L 1667,1)],1)],1)],1)]),
  T 16,
  T 12,
  T 1,
  W 30 (N 1113905027 2 [(L 2,1),(L 13,2),(L 313,1),(L 10529,1)]),
  T 3,
  T 1,
  W 49 (N 562949993441243 5 [(L 2,1),(L 11,1),(L 31,1),(L 179,1),(N 4611395939 2 [(L 2,1),(L 43,1),(N 53620883 2 [(L 2,1),(L 7,1),(L 179,1),(L 21397,1)],1)],1)]),
  T 2,
  T 3,
  T 5,
  T 10,
  T 10,
  T 12,
  T 16,
  T 13,
  T 10,
  T 11,
  W 117 (N 166153499473114484112975882574554677 5 [(L 2,2),(L 7,1),(L 31,1),(N 191421082342297792756884657343957 2 [(L 2,2),(L 3,1),(N 14283169 7 [(L 2,5),(L 3,1),(N 148783 3 [(L 2,1),(L 3,1),(L 137,1),(L 181,1)],1)],1),(N 684107491 7 [(L 2,1),(L 3,1),(L 5,1),(L 11,1),(L 331,1),(L 6263,1)],1),(N 1632524097736397 2 [(L 2,2),(L 31,1),(N 4811717 2 [(L 2,2),(L 7,1),(L 13,1),(L 13219,1)],1),(N 2736137 3 [(L 2,3),(L 13,1),(L 26309,1)],1)],1)],1)]),
  T 1,
  T 6,
  T 12]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def rs9010 : List Row := [
  T 5,
  T 2,
  T 3,
  T 7,
  T 4,
  T 6,
  T 23,
  T 16,
  T 4,
  T 25,
  T 6,
  T 15,
  T 16,
  W 74 (N 18889465931478620901559 3 [(L 2,1),(L 3,5),(L 73,1),(L 211,1),(L 25097,1),(N 100544028883 2 [(L 2,1),(L 3,1),(L 11,1),(L 37,1),(L 283,1),(N 145487 5 [(L 2,1),(L 11,1),(L 17,1),(L 389,1)],1)],1)]),
  T 19,
  T 7,
  T 16,
  T 9,
  T 7,
  T 20,
  T 12,
  T 5,
  T 11,
  T 3,
  T 8,
  T 10,
  W 31 (N 2188033163 2 [(L 2,1),(L 7,2),(N 22326869 2 [(L 2,2),(L 29,2),(L 6637,1)],1)]),
  T 7,
  W 40 (N 1099552114277 2 [(L 2,2),(L 7,1),(L 11,2),(L 313,1),(L 349,1),(L 2971,1)]),
  W 30 (N 1114327369 41 [(L 2,3),(L 3,4),(L 7,1),(L 11,1),(L 23,1),(L 971,1)]),
  W 46 (N 70368784628179 2 [(L 2,1),(L 3,1),(L 43,1),(L 587,1),(N 464646043 2 [(L 2,1),(L 3,2),(L 7,1),(L 31,1),(L 47,1),(L 2531,1)],1)]),
  T 11,
  T 21,
  T 14,
  T 2,
  T 15,
  T 12,
  W 30 (N 1114399477 2 [(L 2,2),(L 3,2),(L 19,1),(L 67,1),(L 24317,1)]),
  T 26,
  T 12,
  W 36 (N 68760107341 6 [(L 2,2),(L 3,1),(L 5,1),(L 3371,1),(N 339959 7 [(L 2,1),(L 43,1),(L 59,1),(L 67,1)],1)]),
  T 21,
  T 23,
  T 8,
  T 4,
  T 5,
  T 11,
  T 19]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def rs9058 : List Row := [
  T 4,
  W 29 (N 577645877 2 [(L 2,2),(N 144411469 2 [(L 2,2),(L 3,1),(L 59,1),(N 203971 3 [(L 2,1),(L 3,1),(L 5,1),(L 13,1),(L 523,1)],1)],1)]),
  T 18,
  T 7,
  T 8,
  W 33 (N 8630709557 2 [(L 2,2),(L 7,1),(L 13781,1),(L 22367,1)]),
  T 22,
  T 4,
  W 28 (N 309282697 5 [(L 2,3),(L 3,2),(N 4295593 5 [(L 2,3),(L 3,4),(L 7,1),(L 947,1)],1)]),
  T 2,
  T 26,
  T 7,
  T 12,
  T 22,
  T 15,
  W 36 (N 68760314939 2 [(L 2,1),(L 7,1),(N 4911451067 2 [(L 2,1),(L 151,1),(L 1297,1),(L 12539,1)],1)]),
  T 16,
  W 37 (N 137479800713 3 [(L 2,3),(L 53,1),(L 1451,1),(N 223463 5 [(L 2,1),(N 111731 2 [(L 2,1),(L 5,1),(L 11173,1)],1)],1)]),
  W 82 (N 4835703278458516739275219 2 [(L 2,1),(L 3,1),(L 41,1),(L 131,1),(N 300427 2 [(L 2,1),(L 3,1),(L 7,1),(L 23,1),(L 311,1)],1),(N 499475603902859 2 [(L 2,1),(L 11,1),(L 193,1),(N 75659 2 [(L 2,1),(L 11,1),(L 19,1),(L 181,1)],1),(N 1554797 2 [(L 2,2),(N 388699 2 [(L 2,1),(L 3,1),(L 64783,1)],1)],1)],1)]),
  T 3,
  T 4,
  T 2,
  T 6,
  T 3,
  T 1,
  W 38 (N 274918817479 11 [(L 2,1),(L 3,1),(L 10223,1),(N 4482031 3 [(L 2,1),(L 3,1),(L 5,1),(L 7,2),(L 3049,1)],1)]),
  T 3,
  W 28 (N 309454609 11 [(L 2,4),(L 3,1),(N 6446971 3 [(L 2,1),(L 3,2),(L 5,1),(N 71633 3 [(L 2,4),(L 11,2),(L 37,1)],1)],1)]),
  T 12,
  T 2,
  T 18,
  T 3,
  T 4,
  T 13,
  T 18,
  T 7,
  T 24,
  W 46 (N 70368785124389 2 [(L 2,2),(L 60589,1),(N 290352973 2 [(L 2,2),(L 3,1),(L 7,1),(L 13,1),(N 265891 2 [(L 2,1),(L 3,1),(L 5,1),(L 8863,1)],1)],1)]),
  T 2,
  T 11,
  T 4,
  T 21,
  T 6,
  T 4,
  T 12,
  T 13,
  W 30 (N 1114915099 12 [(L 2,1),(L 3,1),(L 11,1),(L 19,1),(N 889087 5 [(L 2,1),(L 3,1),(L 11,1),(L 19,1),(L 709,1)],1)]),
  T 15]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def rs9106 : List Row := [
  T 4,
  T 2,
  T 6,
  T 12,
  T 4,
  T 21,
  W 83 (N 9671406556917033438415343 5 [(L 2,1),(L 1279,1),(N 3780846972993367255049 3 [(L 2,3),(L 7,1),(L 43,1),(L 32309,1),(N 48596959820209 7 [(L 2,4),(L 3,1),(L 31,1),(N 32659247191 7 [(L 2,1),(L 3,1),(L 5,1),(L 97,1),(N 11223109 10 [(L 2,2),(L 3,2),(L 13,1),(L 23981,1)],1)],1)],1)],1)]),
  T 27,
  T 1,
  T 26,
  T 23,
  T 3,
  T 5,
  T 21,
  T 15,
  T 11,
  T 8,
  T 9,
  T 2,
  T 24,
  T 1,
  T 1,
  T 14,
  T 4,
  T 1,
  T 5,
  T 19,
  T 12,
  T 8,
  T 6,
  T 6,
  T 11,
  T 9,
  T 13,
  T 10,
  T 15,
  T 1,
  T 5,
  T 7,
  T 11,
  T 4,
  T 1,
  T 6,
  T 15,
  T 4,
  T 2,
  T 10,
  W 40 (N 1099553155717 2 [(L 2,2),(L 3,1),(L 31,1),(L 643,1),(L 751,1),(L 6121,1)])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def rs9154 : List Row := [
  T 1,
  T 6,
  W 31 (N 2189121023 5 [(L 2,1),(L 11,1),(L 157,1),(N 633793 7 [(L 2,6),(L 3,1),(L 3301,1)],1)]),
  T 4,
  T 8,
  T 14,
  T 19,
  T 3,
  T 4,
  W 46 (N 70368785742067 7 [(L 2,1),(L 3,1),(L 7,1),(L 19,1),(L 47,1),(L 619,1),(N 3031019 2 [(L 2,1),(N 1515509 2 [(L 2,2),(L 223,1),(L 1699,1)],1)],1)]),
  T 3,
  T 3,
  T 4,
  T 10,
  T 7,
  T 4,
  T 9,
  T 2,
  T 7,
  T 23,
  W 220 (N 1684996666696914987166688442938726917102321526408785780069015732111 6 [(L 2,1),(L 3,1),(L 5,1),(L 11,2),(L 1171,1),(N 396401716104507928559727021697150117062791926659370456384907 2 [(L 2,1),(L 31,1),(L 601,1),(N 384561087073 5 [(L 2,5),(L 3,1),(L 17,1),(L 23,1),(L 2659,1),(L 3853,1)],1),(N 1524435917591299 11 [(L 2,1),(L 3,1),(L 89,1),(N 2854748909347 2 [(L 2,1),(L 3,1),(L 4133,1),(N 115120127 5 [(L 2,1),(L 11,2),(L 19,1),(L 25037,1)],1)],1)],1),(N 18146582811692820317015545169 3 [(L 2,4),(N 177239 17 [(L 2,1),(L 23,1),(L 3853,1)],1),(N 926899 2 [(L 2,1),(L 3,1),(L 7,1),(L 29,1),(L 761,1)],1),(N 6903719978238593 3 [(L 2,7),(N 483719 11 [(L 2,1),(L 17,1),(L 41,1),(L 347,1)],1),(N 111501331 2 [(L 2,1),(L 3,1),(L 5,1),(L 1373,1),(L 2707,1)],1)],1)],1)],1)]),
  T 10,
  T 26,
  T 8,
  W 28 (N 310301281 14 [(L 2,5),(L 3,5),(L 5,1),(L 23,1),(L 347,1)]),
  W 30 (N 1115598499 7 [(L 2,1),(L 3,1),(L 7,1),(L 1511,1),(L 17579,1)]),
  T 3,
  T 7,
  T 16,
  T 6,
  W 31 (N 2189376929 3 [(L 2,5),(L 79,1),(N 866051 7 [(L 2,1),(L 5,2),(L 17321,1)],1)]),
  T 15,
  T 21,
  T 17,
  T 18,
  T 4,
  T 5,
  T 21,
  W 39 (N 549797707169 3 [(L 2,5),(L 157,1),(L 487,1),(N 224711 7 [(L 2,1),(L 5,1),(L 23,1),(L 977,1)],1)]),
  T 7,
  T 16,
  T 9,
  T 7,
  T 20,
  T 4,
  T 1,
  T 3,
  T 4]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def rs9202 : List Row := [
  T 13,
  T 5,
  T 7,
  W 48 (N 281475018640559 7 [(L 2,1),(L 61,1),(L 83,1),(L 241,1),(N 115341313 5 [(L 2,11),(L 3,1),(L 18773,1)],1)]),
  T 4,
  T 9,
  T 19,
  T 4,
  T 24,
  T 14,
  T 23,
  T 4,
  T 1,
  T 5,
  T 19,
  T 7,
  T 5,
  T 2,
  T 10,
  T 8,
  T 12,
  W 58 (N 288230376193714939 15 [(L 2,1),(L 3,1),(L 31,1),(L 18503,1),(N 83749969111 3 [(L 2,1),(L 3,1),(L 5,1),(L 40867,1),(N 68311 6 [(L 2,1),(L 3,3),(L 5,1),(L 11,1),(L 23,1)],1)],1)]),
  T 3,
  T 8,
  T 4,
  T 2,
  T 3,
  T 11,
  T 4,
  T 13,
  W 42 (N 4398088743749 2 [(L 2,2),(L 7,1),(L 103,1),(L 5081,1),(N 300137 3 [(L 2,3),(L 37517,1)],1)]),
  T 3,
  T 1,
  T 1,
  T 3,
  T 4,
  T 5,
  T 5,
  W 30 (N 1116158479 3 [(L 2,1),(L 3,1),(L 151,1),(L 389,1),(L 3167,1)]),
  T 4,
  T 24,
  T 9,
  W 43 (N 8796135356009 6 [(L 2,3),(L 7,1),(L 11,1),(L 13,1),(L 17,1),(N 64612853 2 [(L 2,2),(L 17,1),(L 727,1),(L 1307,1)],1)]),
  W 32 (N 4337411587 2 [(L 2,1),(L 3,1),(L 17,1),(N 42523643 6 [(L 2,1),(L 7,1),(L 23,1),(L 41,1),(L 3221,1)],1)]),
  T 4,
  T 13,
  T 23,
  T 3]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def rs9250 : List Row := [
  T 24,
  T 5,
  T 3,
  T 8,
  T 21,
  T 18,
  T 11,
  T 3,
  W 37 (N 137481471503 5 [(L 2,1),(L 37,1),(L 41,1),(L 11071,1),(L 4093,1)]),
  T 2,
  T 18,
  T 3,
  T 16,
  W 33 (N 8632535657 3 [(L 2,3),(L 1039,1),(N 1038563 2 [(L 2,1),(L 7,1),(L 31,1),(L 2393,1)],1)]),
  T 2,
  T 11,
  T 21,
  T 1,
  T 23,
  T 8,
  T 1,
  T 22,
  T 10,
  T 20,
  W 41 (N 2199065884313 3 [(L 2,3),(L 11,1),(L 461,1),(N 54206909 2 [(L 2,2),(L 7,1),(N 1935961 7 [(L 2,3),(L 3,1),(L 5,1),(L 13,1),(L 17,1),(L 73,1)],1)],1)]),
  W 50 (N 1125899949397549 2 [(L 2,2),(L 3,1),(L 13,3),(L 691,1),(N 61803127 3 [(L 2,1),(L 3,2),(L 7,1),(L 11,1),(L 17,1),(L 43,1),(L 61,1)],1)]),
  T 14,
  T 7,
  W 28 (N 311221331 7 [(L 2,1),(L 5,1),(L 7,1),(L 19,1),(L 29,1),(L 8069,1)]),
  T 21,
  T 10,
  T 12,
  T 1,
  T 17,
  W 39 (N 549798553523 2 [(L 2,1),(L 149,1),(N 1844961589 2 [(L 2,2),(L 3,2),(L 53,1),(N 966961 11 [(L 2,4),(L 3,2),(L 5,1),(L 17,1),(L 79,1)],1)],1)]),
  T 3,
  T 4,
  T 21,
  W 146 (N 89202980794122492566142873090593446065714317 2 [(L 2,2),(L 59,1),(L 419,1),(L 28027,1),(N 40779257 3 [(L 2,3),(L 7,1),(L 41,1),(L 17761,1)],1),(N 32611123 2 [(L 2,1),(L 3,2),(L 113,1),(L 16033,1)],1),(N 24203137293173173067 2 [(L 2,1),(L 89,1),(N 135972681422321197 2 [(L 2,2),(L 3,4),(N 151687 3 [(L 2,1),(L 3,3),(L 53,2)],1),(N 2766675917 2 [(L 2,2),(L 2663,1),(N 259733 2 [(L 2,2),(L 11,1),(L 5903,1)],1)],1)],1)],1)]),
  T 4,
  T 8,
  T 2,
  T 2,
  T 3,
  T 24,
  T 26,
  T 23,
  T 19]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def rs9298 : List Row := [
  W 32 (N 4337901307 3 [(L 2,1),(L 3,2),(L 8513,1),(L 28309,1)]),
  T 2,
  T 6,
  T 11,
  T 17,
  T 14,
  T 7,
  T 4,
  T 12,
  T 1,
  T 3,
  T 8,
  T 4,
  T 26,
  T 15,
  T 7,
  T 4,
  T 1,
  W 31 (N 2190593903 7 [(L 2,1),(L 7,2),(L 197,1),(N 113467 3 [(L 2,1),(L 3,1),(L 18911,1)],1)]),
  T 8,
  W 48 (N 281475019681741 2 [(L 2,2),(L 3,2),(L 5,1),(N 1563750109343 5 [(L 2,1),(L 3593,1),(N 217610647 3 [(L 2,1),(L 3,1),(L 11,1),(L 277,1),(L 11903,1)],1)],1)]),
  T 10,
  T 3,
  T 7,
  T 12,
  T 26,
  T 2,
  T 16,
  T 8,
  T 1,
  T 26,
  T 27,
  T 1,
  T 6,
  T 2,
  T 19,
  T 1,
  T 6,
  T 3,
  T 8,
  T 8,
  T 2,
  T 19,
  T 4,
  T 21,
  T 5,
  W 102 (N 5070602400912917605986855533407 3 [(L 2,1),(L 3,3),(L 15383,1),(L 32957,1),(N 12892357067 2 [(L 2,1),(L 31,1),(N 207941243 2 [(L 2,1),(L 31,1),(N 3353891 13 [(L 2,1),(L 5,1),(L 31,2),(L 349,1)],1)],1)],1),(N 14366294357 2 [(L 2,2),(L 127,1),(N 28280107 2 [(L 2,1),(L 3,2),(L 89,1),(L 127,1),(L 139,1)],1)],1)]),
  T 4]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def rs9346 : List Row := [
  W 101 (N 2535301200456458802993449150387 2 [(L 2,1),(L 17,1),(N 41586318523 2 [(L 2,1),(L 3,2),(L 7,2),(L 109,1),(N 432569 3 [(L 2,3),(L 139,1),(L 389,1)],1)],1),(N 1793082076383499723 2 [(L 2,1),(L 3,2),(N 486095021 2 [(L 2,2),(L 5,1),(L 421,1),(L 57731,1)],1),(N 204930449 3 [(L 2,4),(L 103,1),(N 124351 6 [(L 2,1),(L 3,1),(L 5,2),(L 829,1)],1)],1)],1)]),
  T 10,
  T 14,
  T 19,
  T 5,
  T 1,
  T 2,
  W 63 (N 9223372036897932503 5 [(L 2,1),(L 233,1),(L 33391,1),(N 592753851517 2 [(L 2,2),(L 3,1),(L 71,1),(N 695720483 2 [(L 2,1),(L 16963,1),(L 20507,1)],1)],1)]),
  T 12,
  T 18,
  T 6,
  T 3,
  T 5,
  T 2,
  T 6,
  T 12,
  T 16,
  T 13,
  T 19,
  T 12,
  T 4,
  T 2,
  T 23,
  T 24,
  T 4,
  T 5,
  T 19,
  T 8,
  T 24,
  T 1,
  T 6,
  T 4,
  T 4,
  T 25,
  T 15,
  T 27,
  T 1,
  T 14,
  T 10,
  T 16,
  T 8,
  T 10,
  T 14,
  T 15,
  T 12,
  T 26,
  T 11,
  T 4]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def rs9394 : List Row := [
  T 1,
  T 5,
  T 7,
  T 7,
  W 33 (N 8633790887 5 [(L 2,1),(L 7,3),(N 12585701 2 [(L 2,2),(L 5,2),(L 127,1),(L 991,1)],1)]),
  T 2,
  T 18,
  T 3,
  T 8,
  T 18,
  T 10,
  T 7,
  T 1,
  .except,
  T 3,
  T 4,
  T 8,
  T 2,
  W 47 (N 140737532211623 5 [(L 2,1),(L 4957,1),(N 14195837423 5 [(L 2,1),(L 13,2),(L 19,1),(L 43,1),(L 51407,1)],1)]),
  T 4,
  T 4,
  T 25,
  T 2,
  T 20,
  T 4,
  T 9,
  T 15,
  T 8,
  W 32 (N 4339058041 11 [(L 2,3),(L 3,2),(L 5,1),(L 541,1),(L 22279,1)]),
  T 25,
  T 11,
  T 3,
  T 4,
  T 22,
  W 39 (N 549799895243 2 [(L 2,1),(L 13,2),(L 181,1),(L 397,1),(L 22637,1)]),
  T 3,
  T 8,
  W 94 (N 19807040628566084398429582037 2 [(L 2,2),(L 37,1),(L 4493,1),(N 29786636011221787041749 2 [(L 2,2),(L 43,1),(L 971,1),(N 178350274298983229 3 [(L 2,2),(L 13,1),(N 1184741 3 [(L 2,2),(L 5,1),(L 37,1),(L 1601,1)],1),(N 2894989679 7 [(L 2,1),(L 7,2),(N 29540711 7 [(L 2,1),(L 5,1),(L 59,1),(L 50069,1)],1)],1)],1)],1)]),
  T 27,
  T 11,
  T 16,
  T 6,
  W 34 (N 17224072687 3 [(L 2,1),(L 3,3),(L 37,1),(L 113,1),(N 76289 3 [(L 2,9),(L 149,1)],1)]),
  T 3,
  T 13,
  T 5,
  T 3,
  T 15]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def rs9442 : List Row := [
  T 4,
  T 9,
  T 3,
  T 19,
  T 24,
  W 30 (N 1118086477 2 [(L 2,2),(L 3,1),(L 13,1),(N 7167221 2 [(L 2,2),(L 5,1),(L 223,1),(L 1607,1)],1)]),
  T 18,
  T 15,
  T 12,
  T 13,
  W 71 (N 2361183241434866613119 11 [(L 2,1),(L 19,1),(L 113,1),(N 549879655667178997 2 [(L 2,2),(L 3,2),(L 103,1),(L 3733,1),(L 28901,1),(N 1374539 2 [(L 2,1),(L 11,1),(L 43,1),(L 1453,1)],1)],1)]),
  T 3,
  T 5,
  T 26,
  T 15,
  T 8,
  T 4,
  T 1,
  T 10,
  T 4,
  T 1,
  T 6,
  T 2,
  W 84 (N 19342813113834066839305087 3 [(L 2,1),(L 3,1),(N 3223802185639011139884181 2 [(L 2,2),(L 3,1),(L 5,1),(L 83,1),(N 402529 11 [(L 2,5),(L 3,1),(L 7,1),(L 599,1)],1),(N 1608206704296329 3 [(L 2,3),(L 991,1),(L 3373,1),(N 60139787 2 [(L 2,1),(L 7,1),(N 4295699 2 [(L 2,1),(L 11,1),(N 195259 11 [(L 2,1),(L 3,1),(L 7,1),(L 4649,1)],1)],1)],1)],1)],1)]),
  T 1,
  W 33 (N 8634439487 5 [(L 2,1),(L 31,1),(L 89,1),(N 1564777 10 [(L 2,3),(L 3,2),(L 103,1),(L 211,1)],1)]),
  T 26,
  T 12,
  T 16,
  W 121 (N 2658455991569831745807614120604405077 2 [(L 2,2),(N 664613997892457936451903530151101269 6 [(L 2,2),(L 3,1),(L 41,1),(L 1847,1),(N 83071 14 [(L 2,1),(L 3,2),(L 5,1),(L 13,1),(L 71,1)],1),(N 621821 2 [(L 2,2),(L 5,1),(L 31091,1)],1),(N 19298803 2 [(L 2,1),(L 3,1),(L 31,2),(L 3347,1)],1),(N 733655689009 7 [(L 2,4),(L 3,1),(L 11,1),(N 1389499411 3 [(L 2,1),(L 3,1),(L 5,1),(L 13,2),(L 53,1),(L 5171,1)],1)],1)],1)]),
  W 71 (N 2361183241434866800949 2 [(L 2,2),(L 23,1),(L 173,1),(L 1217,1),(N 1008773 2 [(L 2,2),(N 252193 11 [(L 2,5),(L 3,1),(L 37,1),(L 71,1)],1)],1),(N 120840283 2 [(L 2,1),(L 3,3),(N 2237783 5 [(L 2,1),(L 19,1),(L 58889,1)],1)],1)]),
  T 8,
  T 1,
  T 5,
  T 26,
  T 12,
  T 8,
  T 5,
  T 7,
  T 7,
  T 16,
  T 14,
  T 7,
  T 3,
  T 1,
  T 1,
  T 3,
  T 3]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def rs9490 : List Row := [
  T 4,
  W 34 (N 17224591337 3 [(L 2,3),(N 2153073917 2 [(L 2,2),(L 7,2),(L 137,1),(L 181,1),(L 443,1)],1)]),
  T 2,
  T 16,
  T 4,
  T 26,
  T 6,
  T 3,
  T 9,
  T 1,
  T 10,
  T 3,
  T 1,
  T 6,
  T 15,
  T 16,
  T 12,
  T 1,
  T 11,
  W 32 (N 4339878799 3 [(L 2,1),(L 3,1),(L 127,1),(N 5695379 2 [(L 2,1),(L 13,1),(N 219053 2 [(L 2,2),(L 23,1),(L 2381,1)],1)],1)]),
  T 1,
  T 14,
  T 10,
  T 3,
  T 5,
  T 18,
  T 2,
  T 19,
  T 4,
  T 1,
  T 7,
  T 4,
  T 12,
  T 18,
  T 11,
  T 15,
  T 12,
  T 10,
  W 34 (N 17224941949 6 [(L 2,2),(L 3,1),(L 19,1),(L 467,1),(N 161773 5 [(L 2,2),(L 3,1),(L 13,1),(L 17,1),(L 61,1)],1)]),
  T 16,
  T 9,
  T 25,
  T 7,
  T 15,
  T 8,
  T 17,
  T 23,
  T 16]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def rs9538 : List Row := [
  T 8,
  T 10,
  T 7,
  W 52 (N 4503599672395801 11 [(L 2,3),(L 3,1),(L 5,2),(N 121697 3 [(L 2,5),(L 3803,1)],1),(N 61677769 7 [(L 2,3),(L 3,1),(L 17,1),(N 151171 10 [(L 2,1),(L 3,1),(L 5,1),(L 5039,1)],1)],1)]),
  T 21,
  T 9,
  T 2,
  T 12,
  T 1,
  T 10,
  T 6,
  T 8,
  W 28 (N 313774459 3 [(L 2,1),(L 3,1),(L 1327,1),(L 39409,1)]),
  W 33 (N 8635235513 3 [(L 2,3),(N 1079404439 7 [(L 2,1),(L 7,2),(L 31,1),(L 67,1),(L 5303,1)],1)]),
  T 10,
  T 11,
  T 12,
  T 6,
  T 19,
  T 16,
  T 16,
  T 1,
  T 6,
  T 4,
  T 12,
  T 17,
  T 19,
  T 4,
  W 33 (N 8635378403 2 [(L 2,1),(L 7,1),(N 616812743 5 [(L 2,1),(L 7,1),(L 13,1),(N 3389081 3 [(L 2,3),(L 5,1),(L 193,1),(L 439,1)],1)],1)]),
  T 13,
  T 14,
  T 4,
  T 1,
  T 1,
  T 10,
  T 16,
  T 4,
  T 5,
  T 7,
  T 7,
  T 12,
  T 13,
  T 6,
  T 24,
  T 1,
  T 13,
  T 15,
  T 4]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def rs9586 : List Row := [
  T 1,
  T 9,
  T 7,
  T 7,
  T 8,
  T 1,
  T 2,
  T 12,
  T 4,
  T 6,
  T 6,
  T 20,
  T 4,
  T 9,
  T 3,
  T 8,
  T 16,
  T 14,
  T 11,
  T 23,
  W 37 (N 137484741137 3 [(L 2,4),(L 103,1),(L 317,1),(N 263171 2 [(L 2,1),(L 5,1),(L 26317,1)],1)]),
  T 1,
  T 6,
  W 31 (N 2193357479 11 [(L 2,1),(L 13,1),(N 84359903 5 [(L 2,1),(L 11,1),(N 3834541 6 [(L 2,2),(L 3,6),(L 5,1),(L 263,1)],1)],1)]),
  T 1,
  .except,
  T 3,
  T 4,
  W 32 (N 4340879449 38 [(L 2,3),(L 3,1),(N 180869977 5 [(L 2,3),(L 3,3),(L 7,2),(L 23,1),(L 743,1)],1)]),
  T 6,
  T 2,
  T 12,
  T 8,
  T 1,
  T 3,
  T 3,
  T 1,
  T 6,
  T 15,
  T 19,
  T 17,
  T 1,
  T 7,
  T 3,
  T 21,
  T 6,
  T 2,
  T 15]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def rs9634 : List Row := [
  T 13,
  T 17,
  T 6,
  T 4,
  T 4,
  T 13,
  T 18,
  T 12,
  T 24,
  W 37 (N 137485095893 2 [(L 2,2),(L 11801,1),(N 2912573 2 [(L 2,2),(L 13,1),(L 79,1),(L 709,1)],1)]),
  T 2,
  T 15,
  T 8,
  T 2,
  T 15,
  T 7,
  T 8,
  T 22,
  W 30 (N 1120038077 2 [(L 2,2),(L 1223,1),(N 228953 3 [(L 2,3),(L 28619,1)],1)]),
  T 20,
  T 8,
  T 17,
  T 3,
  T 4,
  T 5,
  T 21,
  T 10,
  T 16,
  T 4,
  T 13,
  T 19,
  T 24,
  T 13,
  T 10,
  T 15,
  T 16,
  T 5,
  T 6,
  T 3,
  T 12,
  T 4,
  T 1,
  T 2,
  T 3,
  T 8,
  T 2,
  T 6,
  T 12]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def rs9682 : List Row := [
  T 8,
  T 9,
  T 15,
  T 8,
  T 24,
  T 18,
  T 19,
  T 8,
  T 8,
  T 1,
  T 22,
  T 12,
  T 4,
  W 58 (N 288230376198152447 5 [(L 2,1),(N 15492713 3 [(L 2,3),(L 17,2),(L 6701,1)],1),(N 9302127271 6 [(L 2,1),(L 3,1),(L 5,1),(L 101,1),(N 3070009 7 [(L 2,3),(L 3,3),(L 61,1),(L 233,1)],1)],1)]),
  T 2,
  T 16,
  T 16,
  T 22,
  T 7,
  W 40 (N 1099558300067 2 [(L 2,1),(L 97,1),(L 487,1),(L 751,1),(L 15497,1)]),
  T 9,
  T 13,
  T 3,
  T 3,
  T 5,
  T 18,
  T 6,
  T 7,
  T 16,
  T 21,
  T 22,
  T 16,
  T 1,
  T 5,
  T 15,
  T 3,
  T 4,
  T 2,
  T 10,
  T 4,
  T 4,
  T 9,
  T 7,
  T 12,
  T 1,
  T 13,
  T 3,
  T 8]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def rs9730 : List Row := [
  T 4,
  T 21,
  T 2,
  T 7,
  T 8,
  T 1,
  T 14,
  T 11,
  T 8,
  T 2,
  T 11,
  T 3,
  W 77 (N 151115727451828693549217 3 [(L 2,5),(L 13,1),(L 43,1),(L 197,1),(N 99223 3 [(L 2,1),(L 3,1),(L 23,1),(L 719,1)],1),(N 432184612297 10 [(L 2,3),(L 3,1),(L 461,1),(L 1213,1),(L 32203,1)],1)]),
  T 5,
  T 2,
  T 16,
  T 12,
  W 121 (N 2658455991569831745807614120607023903 5 [(L 2,1),(N 1329227995784915872903807060303511951 11 [(L 2,1),(L 5,2),(L 7,1),(L 11,1),(L 79,1),(L 197,1),(N 22184284834491995632394967089 3 [(L 2,4),(L 11,1),(L 17,2),(L 109,1),(L 2749,1),(N 1455571971982873937 3 [(L 2,4),(N 90973248248929621 10 [(L 2,2),(L 3,1),(L 5,1),(L 7,2),(L 37,1),(N 836304911279 13 [(L 2,1),(L 19,1),(L 353,1),(N 62345677 5 [(L 2,2),(L 3,1),(L 1613,1),(L 3221,1)],1)],1)],1)],1)],1)],1)]),
  T 6,
  T 12,
  T 1,
  T 1,
  T 10,
  T 7,
  T 13,
  T 17,
  T 19,
  T 7,
  T 12,
  T 9,
  T 18,
  T 11,
  T 1,
  T 18,
  W 62 (N 4611686018474457157 2 [(L 2,2),(L 3,1),(L 13,1),(L 3583,1),(N 8250653045497 10 [(L 2,3),(L 3,1),(L 17,1),(L 9011,1),(N 2244167 5 [(L 2,1),(L 19,1),(L 73,1),(L 809,1)],1)],1)]),
  T 3,
  T 8,
  T 2,
  T 6,
  T 12,
  T 4,
  T 1,
  T 10,
  W 39 (N 549803194133 2 [(L 2,2),(L 59167,1),(N 2323099 2 [(L 2,1),(L 3,2),(N 129061 10 [(L 2,2),(L 3,3),(L 5,1),(L 239,1)],1)],1)]),
  T 1,
  T 6,
  T 6,
  T 16]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def rs9778 : List Row := [
  T 5,
  T 10,
  T 10,
  T 4,
  T 4,
  T 9,
  T 19,
  T 4,
  T 13,
  T 2,
  W 39 (N 549803340263 5 [(L 2,1),(L 11,1),(N 24991060921 11 [(L 2,3),(L 3,1),(L 5,1),(L 7,1),(N 29751263 5 [(L 2,1),(N 14875631 7 [(L 2,1),(L 5,1),(L 7,1),(L 11,1),(L 19319,1)],1)],1)],1)]),
  T 3,
  T 1,
  T 5,
  T 19,
  T 4,
  T 21,
  T 1,
  T 2,
  T 12,
  T 13,
  T 1,
  T 10,
  W 43 (N 8796140636369 3 [(L 2,4),(L 131,1),(L 139,1),(N 30191597 2 [(L 2,2),(L 167,1),(L 45197,1)],1)]),
  T 1,
  T 6,
  T 3,
  T 7,
  T 5,
  T 13,
  T 14,
  T 20,
  T 12,
  T 17,
  T 2,
  T 4,
  T 16,
  T 17,
  T 3,
  T 11,
  T 4,
  T 14,
  W 38 (N 274925755597 5 [(L 2,2),(L 3,1),(N 22910479633 7 [(L 2,4),(L 3,2),(L 101,1),(N 1575253 5 [(L 2,2),(L 3,2),(L 7,2),(L 19,1),(L 47,1)],1)],1)]),
  T 3,
  T 4,
  W 134 (N 21778071482940061661655974875633212476389 2 [(L 2,2),(L 3,2),(L 13,1),(N 1158611 2 [(L 2,1),(L 5,1),(N 115861 2 [(L 2,2),(L 3,1),(L 5,1),(L 1931,1)],1)],1),(N 40163903825799126944673987051031 3 [(L 2,1),(L 3,1),(L 5,1),(L 251,1),(N 5333851769694439169279413951 6 [(L 2,1),(L 3,1),(L 5,2),(L 11,1),(L 151,1),(L 919,1),(N 23295097868965316327 5 [(L 2,1),(L 257,1),(N 45321202079699059 3 [(L 2,1),(L 3,5),(N 176051 2 [(L 2,1),(L 5,2),(L 7,1),(L 503,1)],1),(N 529695953 3 [(L 2,4),(N 33105997 5 [(L 2,2),(L 3,4),(L 7,1),(L 11,1),(L 1327,1)],1)],1)],1)],1)],1)],1)]),
  T 2,
  T 8]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def rs9826 : List Row := [
  T 20,
  W 90 (N 1237940039285380274946533677 6 [(L 2,2),(L 3,2),(L 7,1),(L 47,1),(N 104520435603291141079579 2 [(L 2,1),(L 3,1),(L 19,1),(L 229,1),(N 131711 13 [(L 2,1),(L 5,1),(L 13171,1)],1),(N 30397567412783 5 [(L 2,1),(N 15198783706391 23 [(L 2,1),(L 5,1),(N 1519878370639 13 [(L 2,1),(L 3,1),(L 953,1),(N 265805941 2 [(L 2,2),(L 3,1),(L 5,1),(L 23,1),(N 192613 2 [(L 2,2),(L 3,1),(L 7,1),(L 2293,1)],1)],1)],1)],1)],1)],1)]),
  T 14,
  W 31 (N 2195488949 2 [(L 2,2),(L 337,1),(N 1628701 2 [(L 2,2),(L 3,1),(L 5,2),(L 61,1),(L 89,1)],1)]),
  T 16,
  T 2,
  T 10,
  T 4,
  T 9,
  W 58 (N 288230376199511497 5 [(L 2,3),(L 3,1),(L 139,1),(L 1747,1),(N 49456206563 2 [(L 2,1),(L 7,2),(L 31,1),(N 16279199 23 [(L 2,1),(L 13,1),(L 43,1),(L 14561,1)],1)],1)]),
  T 22,
  T 4,
  T 16,
  T 21,
  T 6,
  T 12,
  W 28 (N 316597661 2 [(L 2,2),(L 5,1),(N 15829883 2 [(L 2,1),(L 29,1),(L 47,1),(L 5807,1)],1)]),
  W 34 (N 17227982329 11 [(L 2,3),(L 3,1),(L 19,1),(L 37,1),(L 601,1),(L 1699,1)]),
  T 10,
  T 15,
  T 12,
  T 1,
  T 18,
  T 15,
  T 4,
  T 2,
  .except,
  T 8,
  T 21,
  T 25,
  T 2,
  T 23,
  T 4,
  T 13,
  T 10,
  T 7,
  T 1,
  T 6,
  T 27,
  T 7,
  T 12,
  T 21,
  T 6,
  T 12,
  T 8,
  T 2,
  T 2,
  T 19]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def rs9874 : List Row := [
  T 5,
  T 26,
  T 22,
  T 8,
  T 5,
  T 9,
  T 11,
  T 3,
  T 1,
  T 13,
  T 11,
  T 19,
  T 12,
  W 82 (N 4835703278458516746898619 2 [(L 2,1),(L 149,1),(N 17361313709 2 [(L 2,2),(L 233,1),(N 18628019 2 [(L 2,1),(L 19,1),(L 331,1),(L 1481,1)],1)],1),(N 934675363949 2 [(L 2,2),(L 857,1),(N 272659091 2 [(L 2,1),(L 5,1),(L 11,1),(L 17,1),(N 145807 3 [(L 2,1),(L 3,1),(L 19,1),(L 1279,1)],1)],1)],1)]),
  T 3,
  T 24,
  W 29 (N 585495503 5 [(L 2,1),(N 292747751 7 [(L 2,1),(L 5,3),(L 29,1),(L 149,1),(L 271,1)],1)]),
  T 6,
  T 18,
  W 32 (N 4343591887 3 [(L 2,1),(L 3,1),(L 20533,1),(L 35257,1)]),
  T 4,
  T 1,
  T 2,
  T 4,
  T 8,
  T 2,
  T 15,
  T 19,
  T 4,
  T 14,
  T 7,
  T 11,
  T 4,
  T 2,
  T 26,
  T 3,
  T 12,
  T 5,
  T 3,
  T 7,
  T 12,
  T 1,
  T 6,
  T 15,
  T 8,
  T 2,
  T 6,
  T 4]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def rs9922 : List Row := [
  T 24,
  T 5,
  T 14,
  T 12,
  W 28 (N 317425607 5 [(L 2,1),(L 103,1),(N 1540901 3 [(L 2,2),(L 5,2),(L 19,1),(L 811,1)],1)]),
  T 2,
  W 38 (N 274926817939 3 [(L 2,1),(L 3,1),(L 127,1),(N 360796349 2 [(L 2,2),(L 11,2),(L 149,1),(L 5003,1)],1)]),
  T 12,
  T 9,
  T 1,
  T 15,
  T 12,
  T 13,
  T 9,
  T 3,
  T 8,
  W 32 (N 4344036667 2 [(L 2,1),(L 3,1),(L 193,1),(L 1063,1),(L 3529,1)]),
  W 34 (N 17228928649 23 [(L 2,3),(L 3,1),(N 717872027 2 [(L 2,1),(N 358936013 2 [(L 2,2),(N 89734003 2 [(L 2,1),(L 3,1),(N 14955667 2 [(L 2,1),(L 3,1),(L 11,1),(N 226601 3 [(L 2,3),(L 5,2),(L 11,1),(L 103,1)],1)],1)],1)],1)],1)]),
  T 7,
  T 3,
  T 12,
  T 17,
  W 42 (N 4398095540857 5 [(L 2,3),(L 3,1),(L 211,1),(N 868502279 7 [(L 2,1),(L 7,1),(L 3877,1),(L 16001,1)],1)]),
  T 4,
  T 5,
  T 2,
  T 6,
  T 7,
  T 9,
  T 21,
  T 18,
  T 8,
  T 1,
  T 10,
  T 2,
  T 12,
  T 4,
  T 2,
  T 6,
  T 4,
  T 16,
  T 13,
  T 2,
  T 3,
  T 16,
  T 10,
  T 23,
  T 7]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def rs9970 : List Row := [
  T 1,
  T 6,
  T 27,
  T 11,
  T 4,
  T 1,
  T 2,
  T 8,
  T 13,
  T 1,
  T 3,
  T 15,
  T 1,
  T 6,
  T 2,
  T 4,
  T 12,
  T 1,
  T 7,
  T 27,
  T 8,
  W 86 (N 77371252455336267230254729 17 [(L 2,3),(L 3,4),(N 15391200127 3 [(L 2,1),(L 3,1),(N 2565200021 2 [(L 2,2),(L 5,1),(L 101,1),(N 1269901 2 [(L 2,2),(L 3,2),(L 5,2),(L 17,1),(L 83,1)],1)],1)],1),(N 7757684908543 3 [(L 2,1),(L 3,2),(L 1931,1),(L 2903,1),(N 76883 2 [(L 2,1),(L 13,1),(L 2957,1)],1)],1)]),
  T 2,
  W 55 (N 36028797068350859 2 [(L 2,1),(N 1625836651 2 [(L 2,1),(L 3,1),(L 5,2),(L 17,1),(L 19,1),(L 23,1),(L 1459,1)],1),(N 11080079 17 [(L 2,1),(L 19,1),(L 151,1),(L 1931,1)],1)]),
  T 1,
  T 26,
  T 2,
  T 4,
  T 9,
  T 10,
  T 11,
  T 11,
  T 8,
  W 78 (N 302231454903657342934319 7 [(L 2,1),(L 7,1),(L 59,1),(N 3698419 2 [(L 2,1),(L 3,1),(L 17,1),(L 101,1),(L 359,1)],1),(N 98933529478897 10 [(L 2,4),(L 3,2),(L 7,1),(N 112153 7 [(L 2,3),(L 3,1),(L 4673,1)],1),(N 875129 3 [(L 2,3),(N 109391 7 [(L 2,1),(L 5,1),(L 10939,1)],1)],1)],1)]),
  T 23,
  T 7,
  T 5,
  T 9,
  T 7,
  T 16,
  T 8,
  T 1,
  T 7,
  T 4,
  T 1,
  W 121 (N 2658455991569831745807614120609639717 2 [(L 2,2),(L 7,1),(N 94944856841779705207414790021772847 3 [(L 2,1),(L 3,1),(L 7,1),(L 13,1),(L 227,1),(L 4591,1),(N 10302576132917 2 [(L 2,2),(L 577,1),(L 56663,1),(N 78779 2 [(L 2,1),(L 7,1),(L 17,1),(L 331,1)],1)],1),(N 16195703553079 3 [(L 2,1),(L 3,1),(L 7,1),(L 19,1),(N 20295367861 2 [(L 2,2),(L 3,1),(L 5,1),(N 338256131 2 [(L 2,1),(L 5,1),(L 1489,1),(L 22717,1)],1)],1)],1)],1)]),
  T 6,
  T 3]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def rs10018 : List Row := [
  T 5,
  T 10,
  T 7,
  T 8,
  T 12,
  T 6,
  T 19,
  T 15,
  T 1,
  W 133 (N 10889035741470030830827987437816631717157 2 [(L 2,2),(L 7,1),(L 11,1),(L 41,1),(L 103,1),(N 8371776497189194939607150882010259 2 [(L 2,1),(L 3,1),(L 11,1),(L 17,1),(L 23,1),(L 599,1),(L 16249,1),(N 33330626071286640922193 3 [(L 2,4),(N 574321219 2 [(L 2,1),(L 3,1),(L 109,1),(N 878167 3 [(L 2,1),(L 3,2),(L 48787,1)],1)],1),(N 3627175978423 3 [(L 2,1),(L 3,2),(L 1427,1),(L 3079,1),(L 45863,1)],1)],1)],1)]),
  T 11,
  T 4,
  T 5,
  T 6,
  T 15,
  T 8,
  T 4,
  T 9,
  T 2,
  T 12,
  T 8,
  T 1,
  T 18,
  T 4,
  T 20,
  W 58 (N 288230376201566849 3 [(L 2,7),(L 7,1),(N 321685687724963 2 [(L 2,1),(L 11,1),(N 14622076714771 10 [(L 2,1),(L 3,2),(L 5,1),(L 7,1),(L 191,1),(N 121516469 2 [(L 2,2),(L 911,1),(L 33347,1)],1)],1)],1)]),
  T 15,
  T 4,
  T 4,
  T 10,
  T 19,
  T 8,
  W 45 (N 35184422143847 5 [(L 2,1),(L 53,1),(L 167,1),(N 1987595873 3 [(L 2,5),(L 113,1),(N 549667 5 [(L 2,1),(L 3,6),(L 13,1),(L 29,1)],1)],1)]),
  T 25,
  T 2,
  T 8,
  T 12,
  T 5,
  T 3,
  T 11,
  T 5,
  W 30 (N 1124037259 2 [(L 2,1),(L 3,1),(L 613,1),(N 305611 2 [(L 2,1),(L 3,1),(L 5,1),(L 61,1),(L 167,1)],1)]),
  T 6,
  T 8,
  T 12,
  T 17,
  T 3,
  T 19]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def rs10066 : List Row := [
  T 24,
  T 22,
  T 7,
  T 7,
  T 9,
  T 2,
  T 19,
  T 11,
  T 1,
  T 18,
  T 2,
  T 4,
  T 25,
  T 14,
  T 10,
  T 7,
  T 4,
  T 13,
  W 31 (N 2198020079 13 [(L 2,1),(L 43,1),(N 25558373 3 [(L 2,2),(L 7,1),(N 912799 6 [(L 2,1),(L 3,2),(L 17,1),(L 19,1),(L 157,1)],1)],1)]),
  W 56 (N 72057594088223371 2 [(L 2,1),(L 3,3),(L 5,1),(L 11,1),(L 17,1),(L 61,1),(N 23396158333 6 [(L 2,2),(L 3,2),(L 101,1),(L 2179,1),(L 2953,1)],1)]),
  T 1,
  T 2,
  T 6,
  T 4,
  T 12,
  T 5,
  W 43 (N 8796143518433 3 [(L 2,5),(N 320213 2 [(L 2,2),(L 17,2),(L 277,1)],1),(N 858427 5 [(L 2,1),(L 3,1),(L 173,1),(L 827,1)],1)]),
  T 4,
  T 24,
  T 25,
  W 42 (N 4398097057589 2 [(L 2,2),(L 13,1),(N 84578789569 11 [(L 2,6),(L 3,1),(L 7,1),(L 13,1),(N 4840819 2 [(L 2,1),(L 3,1),(L 17,1),(L 47459,1)],1)],1)]),
  T 3,
  T 12,
  T 1,
  W 39 (N 549806430779 2 [(L 2,1),(L 11,1),(L 557,1),(N 44867507 2 [(L 2,1),(L 337,1),(N 66569 3 [(L 2,3),(L 53,1),(L 157,1)],1)],1)]),
  T 12,
  T 1,
  W 53 (N 9007199305247267 2 [(L 2,1),(N 4503599652623633 3 [(L 2,4),(L 11,1),(L 137,1),(N 186778353211 7 [(L 2,1),(L 3,1),(L 5,1),(L 103,1),(N 60446069 2 [(L 2,2),(L 19,1),(N 795343 3 [(L 2,1),(L 3,1),(L 71,1),(L 1867,1)],1)],1)],1)],1)]),
  T 7,
  T 8,
  T 4,
  W 38 (N 274928604359 13 [(L 2,1),(L 29,1),(L 137,1),(L 631,1),(L 54833,1)]),
  W 46 (N 70368794804617 5 [(L 2,3),(L 3,1),(L 7,1),(L 11,1),(L 23,1),(L 263,1),(N 6294983 5 [(L 2,1),(L 811,1),(L 3881,1)],1)]),
  T 15,
  T 8,
  T 2,
  T 3,
  W 60 (N 1152921504657383407 3 [(L 2,1),(L 3,3),(L 11,1),(L 17417,1),(N 111439702247 5 [(L 2,1),(L 67,1),(L 9323,1),(N 89203 2 [(L 2,1),(L 3,1),(L 14867,1)],1)],1)])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def rs10114 : List Row := [
  T 8,
  W 65 (N 36893488147469609507 2 [(L 2,1),(N 90833 3 [(L 2,4),(L 7,1),(L 811,1)],1),(N 141365137 5 [(L 2,4),(L 3,1),(L 11,1),(N 267737 3 [(L 2,3),(L 7,2),(L 683,1)],1)],1),(N 1436593 10 [(L 2,4),(L 3,1),(L 173,2)],1)]),
  T 26,
  T 7,
  T 4,
  T 9,
  T 26,
  T 15,
  T 1,
  T 13,
  T 3,
  T 4,
  T 1,
  T 10,
  T 15,
  T 7,
  T 4,
  T 1,
  T 11,
  T 11,
  T 12,
  T 1,
  W 35 (N 34410758519 7 [(L 2,1),(L 107,1),(L 151,1),(L 263,1),(L 4049,1)]),
  T 3,
  T 13,
  T 5,
  T 6,
  T 16,
  T 8,
  T 6,
  T 10,
  T 3,
  T 1,
  T 1,
  T 3,
  T 15,
  T 12,
  T 2,
  T 15,
  T 12,
  T 8,
  T 6,
  T 22,
  T 3,
  T 4,
  T 1,
  T 15,
  T 20]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def rs10162 : List Row := [
  T 4,
  T 17,
  T 14,
  T 19,
  T 8,
  T 9,
  T 6,
  T 11,
  T 1,
  T 13,
  W 38 (N 274929260989 10 [(L 2,2),(L 3,1),(L 787,1),(N 29111527 6 [(L 2,1),(L 3,2),(L 37,1),(L 43711,1)],1)]),
  T 3,
  W 60 (N 1152921504657998531 2 [(L 2,1),(L 5,1),(L 7,1),(L 13,1),(L 23,2),(L 103,1),(L 27883,1),(N 833923 2 [(L 2,1),(L 3,3),(L 15443,1)],1)]),
  T 5,
  T 3,
  T 12,
  T 8,
  T 14,
  T 18,
  T 12,
  T 24,
  T 5,
  T 15,
  T 7,
  W 37 (N 137490459647 5 [(L 2,1),(L 83,1),(N 828255781 2 [(L 2,2),(L 3,5),(L 5,1),(L 11,1),(L 15493,1)],1)]),
  T 17,
  T 7,
  T 24,
  W 44 (N 17592237520147 2 [(L 2,1),(L 3,3),(L 41,1),(L 89,1),(N 89279851 12 [(L 2,1),(L 3,1),(L 5,2),(L 11,2),(L 4919,1)],1)]),
  T 1,
  T 2,
  T 3,
  T 1,
  T 5,
  T 3,
  T 7,
  T 13,
  T 9,
  T 3,
  T 8,
  T 12,
  T 6,
  T 2,
  T 12,
  T 4,
  T 1,
  T 23,
  T 12]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def rs10210 : List Row := [
  T 5,
  T 2,
  T 7,
  T 20,
  T 4,
  T 18,
  W 79 (N 604462909807314638737541 2 [(L 2,2),(L 5,1),(L 13,2),(L 29,1),(L 47,1),(N 132043697 3 [(L 2,4),(L 1097,1),(L 7523,1)],1),(N 993663703 3 [(L 2,1),(L 3,2),(L 17,1),(N 3247267 7 [(L 2,1),(L 3,1),(L 11,1),(L 49201,1)],1)],1)]),
  T 27,
  T 12,
  T 5,
  T 6,
  T 8,
  T 1,
  T 9,
  W 30 (N 1125705739 2 [(L 2,1),(L 3,1),(N 187617623 5 [(L 2,1),(L 829,1),(N 113159 7 [(L 2,1),(L 29,1),(L 1951,1)],1)],1)]),
  T 4,
  T 8,
  T 2,
  T 7,
  T 3,
  T 9,
  T 13,
  T 2,
  T 4,
  W 28 (N 320521777 5 [(L 2,4),(L 3,1),(N 6677537 3 [(L 2,5),(N 208673 3 [(L 2,5),(L 6521,1)],1)],1)]),
  T 17,
  T 15,
  T 11,
  T 9,
  T 1,
  T 10,
  T 8,
  T 9,
  T 17,
  T 14,
  T 4,
  W 68 (N 295147905179404626787 2 [(L 2,1),(L 3,1),(L 31,1),(L 44711,1),(N 302767 3 [(L 2,1),(L 3,1),(L 50461,1)],1),(N 117220573 13 [(L 2,2),(L 3,2),(L 7,1),(N 465161 3 [(L 2,3),(L 5,1),(L 29,1),(L 401,1)],1)],1)]),
  T 9,
  T 15,
  T 8,
  T 4,
  T 1,
  T 18,
  T 3,
  T 4,
  T 1,
  T 22,
  T 4]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def rs10258 : List Row := [
  W 28 (N 320767021 6 [(L 2,2),(L 3,3),(L 5,1),(L 7,1),(N 84859 2 [(L 2,1),(L 3,1),(L 14143,1)],1)]),
  W 42 (N 4398098709757 2 [(L 2,2),(L 3,1),(L 49123,1),(N 7461031 3 [(L 2,1),(L 3,1),(L 5,1),(N 248701 2 [(L 2,2),(L 3,1),(L 5,2),(L 829,1)],1)],1)]),
  T 3,
  T 16,
  T 20,
  T 13,
  W 42 (N 4398098760857 3 [(L 2,3),(L 31,1),(N 17734269197 2 [(L 2,2),(L 7,1),(L 29,1),(L 1181,1),(L 18493,1)],1)]),
  T 3,
  T 12,
  T 18,
  T 14,
  T 12,
  T 1,
  W 45 (N 35184424379483 2 [(L 2,1),(L 7,1),(L 401,1),(L 29173,1),(N 214831 12 [(L 2,1),(L 3,2),(L 5,1),(L 7,1),(L 11,1),(L 31,1)],1)]),
  T 2,
  T 8,
  T 12,
  T 10,
  T 6,
  T 4,
  T 9,
  T 13,
  T 11,
  T 3,
  T 1,
  W 58 (N 288230376203992169 3 [(L 2,3),(L 37,1),(L 97,1),(L 419,1),(L 31481,1),(N 761051 7 [(L 2,1),(L 5,2),(L 31,1),(L 491,1)],1)]),
  W 30 (N 1126319209 26 [(L 2,3),(L 3,1),(L 7,1),(L 89,1),(N 75329 3 [(L 2,6),(L 11,1),(L 107,1)],1)]),
  T 23,
  W 40 (N 1099564123157 2 [(L 2,2),(L 71,1),(N 3871704659 2 [(L 2,1),(L 2801,1),(N 691129 7 [(L 2,3),(L 3,2),(L 29,1),(L 331,1)],1)],1)]),
  T 10,
  T 7,
  T 12,
  T 12,
  T 6,
  T 22,
  T 3,
  T 4,
  T 5,
  W 31 (N 2200173893 2 [(L 2,2),(L 7,2),(L 227,1),(L 49451,1)]),
  T 20,
  T 17,
  W 42 (N 4398099119257 5 [(L 2,3),(L 3,1),(N 85363 3 [(L 2,1),(L 3,1),(L 41,1),(L 347,1)],1),(N 2146763 2 [(L 2,1),(N 1073381 2 [(L 2,2),(L 5,1),(L 7,1),(L 11,1),(L 17,1),(L 41,1)],1)],1)]),
  W 67 (N 147573952589728775189 2 [(L 2,2),(L 13,1),(L 199,1),(N 14261108677012831 3 [(L 2,1),(L 3,1),(L 5,1),(L 71,1),(N 6695356186391 11 [(L 2,1),(L 5,1),(L 4657,1),(N 143769727 3 [(L 2,1),(L 3,2),(L 43,1),(N 185749 6 [(L 2,2),(L 3,1),(L 23,1),(L 673,1)],1)],1)],1)],1)]),
  T 12,
  T 4,
  T 13,
  T 10,
  T 4]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def rs10306 : List Row := [
  T 8,
  T 2,
  T 3,
  T 24,
  T 4,
  T 2,
  T 2,
  T 4,
  T 13,
  T 10,
  T 3,
  T 12,
  T 12,
  T 2,
  T 7,
  W 28 (N 321413527 6 [(L 2,1),(L 3,2),(L 7,1),(L 17,1),(N 150053 2 [(L 2,2),(L 7,1),(L 23,1),(L 233,1)],1)]),
  W 53 (N 9007199307472307 2 [(L 2,1),(L 131,1),(L 211,1),(L 263,1),(N 619512791 7 [(L 2,1),(L 5,1),(L 13,1),(L 29,1),(L 101,1),(L 1627,1)],1)]),
  T 6,
  T 22,
  T 11,
  T 4,
  T 2,
  W 94 (N 19807040628566084398438360079 7 [(L 2,1),(N 9903520314283042199219180039 7 [(L 2,1),(L 13,1),(L 167,1),(N 2280866032769010179460889 7 [(L 2,3),(L 3,1),(L 59,1),(N 21486599 7 [(L 2,1),(L 7,2),(N 219251 2 [(L 2,1),(L 5,3),(L 877,1)],1)],1),(N 74966777971157 2 [(L 2,2),(N 1155223 6 [(L 2,1),(L 3,5),(L 2377,1)],1),(N 16223443 2 [(L 2,1),(L 3,1),(N 2703907 2 [(L 2,1),(L 3,2),(N 150217 10 [(L 2,3),(L 3,1),(L 11,1),(L 569,1)],1)],1)],1)],1)],1)],1)]),
  T 19,
  T 12,
  T 5,
  T 3,
  T 7,
  T 8,
  T 1,
  T 6,
  T 12,
  W 40 (N 1099564657327 5 [(L 2,1),(L 3,3),(N 20362308469 6 [(L 2,2),(L 3,1),(N 1696859039 7 [(L 2,1),(L 7,1),(N 121204217 3 [(L 2,3),(L 7,1),(L 53,1),(L 97,1),(L 421,1)],1)],1)],1)]),
  T 2,
  T 15,
  T 12,
  T 12,
  T 26,
  T 3,
  T 8,
  T 21,
  T 2,
  T 11,
  T 4,
  T 8,
  T 5,
  T 27,
  T 4]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def rs10354 : List Row := [
  T 8,
  T 21,
  W 31 (N 2200791623 5 [(L 2,1),(L 19,1),(L 107,1),(N 541267 3 [(L 2,1),(L 3,1),(L 11,1),(L 59,1),(L 139,1)],1)]),
  T 11,
  T 12,
  T 9,
  W 58 (N 288230376204782497 5 [(L 2,5),(L 3,3),(L 31,1),(L 10429,1),(N 1031862061 2 [(L 2,2),(L 3,2),(L 5,1),(L 1013,1),(L 5659,1)],1)]),
  T 3,
  T 24,
  W 34 (N 17233218469 2 [(L 2,2),(L 3,2),(L 1307,1),(N 366259 2 [(L 2,1),(L 3,1),(L 61043,1)],1)]),
  W 34 (N 17233228799 13 [(L 2,1),(L 19,1),(N 453506021 2 [(L 2,2),(L 5,1),(L 11,1),(N 2061391 6 [(L 2,1),(L 3,1),(L 5,1),(N 68713 5 [(L 2,3),(L 3,1),(L 7,1),(L 409,1)],1)],1)],1)]),
  T 16,
  T 16,
  T 21,
  T 15,
  T 11,
  T 9,
  T 1,
  T 7,
  T 8,
  T 4,
  T 1,
  T 11,
  T 3,
  T 8,
  W 62 (N 4611686018480613307 3 [(L 2,1),(L 3,2),(L 13,1),(N 51823579 2 [(L 2,1),(L 3,1),(N 8637263 5 [(L 2,1),(L 409,1),(L 10559,1)],1)],1),(N 380291371 2 [(L 2,1),(L 3,1),(L 5,1),(N 12676379 2 [(L 2,1),(L 11,1),(L 13,1),(L 127,1),(L 349,1)],1)],1)]),
  T 7,
  T 4,
  W 29 (N 590468393 3 [(L 2,3),(L 113,1),(L 409,1),(L 1597,1)]),
  W 33 (N 8643501017 3 [(L 2,3),(L 23,1),(N 46975549 2 [(L 2,2),(L 3,1),(L 97,1),(L 40357,1)],1)]),
  T 11,
  T 3,
  T 13,
  T 1,
  T 14,
  T 8,
  T 4,
  T 2,
  T 22,
  T 12,
  T 8,
  T 25,
  T 6,
  T 4,
  T 4,
  T 22,
  W 47 (N 140737541952809 3 [(L 2,3),(L 83,1),(N 6098171 6 [(L 2,1),(L 5,1),(L 13,1),(L 61,1),(L 769,1)],1),(L 34757,1)]),
  T 4]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def rs10402 : List Row := [
  T 20,
  T 14,
  T 19,
  T 7,
  T 5,
  T 2,
  T 26,
  T 24,
  T 21,
  T 1,
  T 3,
  T 7,
  T 1,
  T 21,
  T 2,
  T 8,
  T 12,
  T 1,
  T 18,
  T 11,
  T 1,
  T 13,
  T 2,
  T 8,
  T 13,
  T 9,
  T 15,
  T 8,
  T 8,
  T 1,
  T 10,
  T 12,
  T 9,
  T 1,
  T 6,
  T 7,
  W 28 (N 322624711 6 [(L 2,1),(L 3,2),(L 5,1),(L 29,1),(L 71,1),(L 1741,1)]),
  T 2,
  T 15,
  T 24,
  T 4,
  T 18,
  T 23,
  T 8,
  T 1,
  T 2,
  T 6,
  T 7]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def rs10450 : List Row := [
  T 5,
  T 14,
  T 7,
  T 4,
  T 12,
  T 1,
  T 2,
  W 36 (N 68773780567 3 [(L 2,1),(L 3,3),(L 433,1),(N 2941313 5 [(L 2,7),(L 11,1),(L 2089,1)],1)]),
  T 4,
  W 161 (N 2923003274661805836407369665432566039311918115503 5 [(L 2,1),(L 149,1),(L 2689,1),(N 964969 7 [(L 2,3),(L 3,1),(L 31,1),(L 1297,1)],1),(N 3780148611757707479849701059697419139 3 [(L 2,1),(L 3,1),(L 19,1),(N 26845542532939777 5 [(L 2,15),(L 3,1),(N 273086980519 3 [(L 2,1),(L 3,1),(L 11,1),(L 241,1),(N 17168803 2 [(L 2,1),(L 3,1),(L 7,1),(L 337,1),(L 1213,1)],1)],1)],1),(N 1235184511844568521 3 [(L 2,3),(L 5,1),(L 43,1),(L 179,1),(L 277,1),(N 14483402177 3 [(L 2,6),(L 197,1),(N 1148747 2 [(L 2,1),(N 574373 2 [(L 2,2),(N 143593 5 [(L 2,3),(L 3,1),(L 31,1),(L 193,1)],1)],1)],1)],1)],1)],1)]),
  T 3,
  T 15,
  T 24,
  T 14,
  T 15,
  W 32 (N 4349396257 5 [(L 2,5),(L 3,1),(N 45306211 10 [(L 2,1),(L 3,1),(L 5,1),(N 1510207 17 [(L 2,1),(L 3,1),(N 251701 6 [(L 2,2),(L 3,1),(L 5,2),(L 839,1)],1)],1)],1)]),
  W 36 (N 68773874401 13 [(L 2,5),(L 3,2),(L 5,2),(L 7,1),(L 11,1),(L 19,1),(L 6529,1)]),
  T 13,
  T 11,
  T 3,
  T 21,
  T 1,
  T 2,
  W 31 (N 2202006551 23 [(L 2,1),(L 5,2),(L 211,1),(N 208721 3 [(L 2,4),(L 5,1),(L 2609,1)],1)]),
  W 28 (N 323000137 7 [(L 2,3),(L 3,4),(L 17,1),(L 109,1),(L 269,1)]),
  T 6,
  T 26,
  T 12,
  T 4,
  T 1,
  T 6,
  T 15,
  T 24,
  T 5,
  T 10,
  T 4,
  T 1,
  T 10,
  T 18,
  T 24,
  T 5,
  T 2,
  T 19,
  T 4,
  T 1,
  T 17,
  T 2,
  T 12]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def rs10498 : List Row := [
  W 53 (N 9007199309295227 2 [(L 2,1),(L 13,1),(L 19,2),(N 270097 5 [(L 2,4),(L 3,1),(L 17,1),(L 331,1)],1),(N 3552953 3 [(L 2,3),(L 13,1),(L 127,1),(L 269,1)],1)]),
  T 5,
  T 6,
  T 7,
  T 21,
  T 14,
  T 7,
  T 16,
  T 13,
  T 2,
  T 14,
  T 3,
  T 4,
  W 66 (N 73786976294892760699 2 [(L 2,1),(L 3,1),(N 577846561 13 [(L 2,5),(L 3,1),(L 5,1),(L 331,1),(L 3637,1)],1),(N 21282171103 3 [(L 2,1),(L 3,2),(L 89,1),(N 13284751 3 [(L 2,1),(L 3,1),(L 5,3),(L 17713,1)],1)],1)]),
  T 2,
  T 12,
  T 12,
  T 18,
  T 11,
  T 3,
  T 9,
  T 2,
  T 15,
  T 4,
  T 1,
  T 17,
  T 2,
  T 11,
  T 12,
  T 10,
  W 67 (N 147573952589731134419 2 [(L 2,1),(L 7,1),(L 127,1),(L 2357,1),(L 34939,1),(N 1007877847 5 [(L 2,1),(L 3,1),(L 461,1),(L 463,1),(L 787,1)],1)]),
  T 3,
  T 1,
  T 1,
  T 11,
  T 3,
  T 1,
  T 10,
  T 27,
  T 4,
  W 45 (N 35184427145603 5 [(L 2,1),(L 7,1),(N 2513173367543 5 [(L 2,1),(N 1256586683771 10 [(L 2,1),(L 5,1),(L 11,1),(N 11423515307 2 [(L 2,1),(L 7,1),(L 5197,1),(N 157007 10 [(L 2,1),(L 29,1),(L 2707,1)],1)],1)],1)],1)]),
  T 1,
  T 6,
  W 39 (N 549810965141 3 [(L 2,2),(L 5,1),(L 41,1),(L 787,1),(N 851971 2 [(L 2,1),(L 3,1),(L 5,1),(L 7,1),(L 4057,1)],1)]),
  T 9,
  T 25,
  T 3,
  T 24]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def rs10546 : List Row := [
  T 13,
  T 10,
  T 6,
  T 8,
  W 88 (N 309485009821345068779513009 3 [(L 2,4),(L 947,1),(N 20425357036783597464329 3 [(L 2,3),(L 7,1),(L 15439,1),(L 12583,1),(L 5387,1),(N 348522877 5 [(L 2,2),(L 3,2),(L 13,1),(N 744707 2 [(L 2,1),(N 372353 3 [(L 2,7),(L 2909,1)],1)],1)],1)],1)]),
  T 21,
  T 22,
  T 11,
  T 12,
  T 1,
  T 2,
  T 4,
  T 4,
  T 2,
  T 7,
  T 4,
  T 8,
  T 9,
  T 7,
  T 8,
  T 13,
  T 1,
  T 15,
  T 8,
  T 1,
  T 6,
  T 15,
  T 4,
  T 4,
  W 37 (N 137494483463 5 [(L 2,1),(L 7,1),(L 421,1),(N 23327873 3 [(L 2,7),(L 31,1),(L 5879,1)],1)]),
  T 19,
  T 8,
  T 16,
  T 13,
  T 11,
  T 12,
  T 12,
  T 5,
  W 43 (N 8796148583819 2 [(L 2,1),(L 19,1),(L 761,1),(N 304175551 3 [(L 2,1),(L 3,1),(L 5,2),(L 7,1),(L 43,1),(L 6737,1)],1)]),
  T 7,
  T 4,
  T 2,
  T 11,
  T 3,
  T 21,
  T 1,
  T 10,
  T 12]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def rs10594 : List Row := [
  T 5,
  T 5,
  T 6,
  T 7,
  T 4,
  T 9,
  T 10,
  T 4,
  T 1,
  T 18,
  T 15,
  T 12,
  T 1,
  W 29 (N 592823243 2 [(L 2,1),(L 11,1),(L 883,1),(L 30517,1)]),
  T 3,
  T 4,
  T 12,
  T 6,
  T 11,
  T 3,
  T 9,
  T 5,
  T 3,
  T 4,
  T 8,
  T 9,
  T 19,
  W 32 (N 4351036051 2 [(L 2,1),(L 3,2),(L 5,2),(N 9668969 3 [(L 2,3),(L 79,1),(L 15299,1)],1)]),
  T 12,
  T 6,
  T 11,
  T 4,
  T 8,
  T 1,
  W 38 (N 274933986289 11 [(L 2,4),(L 3,1),(L 13,1),(N 440599337 3 [(L 2,3),(L 17,1),(L 293,1),(L 11057,1)],1)]),
  T 24,
  T 5,
  T 2,
  T 10,
  T 11,
  T 21,
  T 9,
  W 31 (N 2203721963 2 [(L 2,1),(L 13,1),(N 84758537 3 [(L 2,3),(N 10594817 3 [(L 2,9),(L 20693,1)],1)],1)]),
  T 8,
  T 13,
  T 1,
  T 6,
  T 3]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def rs10642 : List Row := [
  T 1,
  W 78 (N 302231454903657349491439 3 [(L 2,1),(L 3,2),(N 16790636383536519416191 11 [(L 2,1),(L 3,1),(L 5,1),(N 559687879451217313873 5 [(L 2,4),(L 3,2),(L 17,1),(L 19,1),(L 449,1),(L 31231,1),(L 6959,1),(N 123311 11 [(L 2,1),(L 5,1),(L 11,1),(L 19,1),(L 59,1)],1)],1)],1)]),
  T 3,
  T 4,
  T 5,
  T 22,
  W 58 (N 288230376207791089 13 [(L 2,4),(L 3,2),(N 2001599834776327 3 [(L 2,1),(L 3,3),(L 1531,1),(N 24210753499 2 [(L 2,1),(L 3,3),(N 448347287 5 [(L 2,1),(N 224173643 2 [(L 2,1),(L 7,1),(L 11,1),(N 1455673 13 [(L 2,3),(L 3,1),(L 131,1),(L 463,1)],1)],1)],1)],1)],1)]),
  T 11,
  T 4,
  T 13,
  T 15,
  T 7,
  T 4,
  T 6,
  W 79 (N 604462909807314643294841 3 [(L 2,3),(L 5,1),(L 947,1),(N 1390471 12 [(L 2,1),(L 3,1),(L 5,1),(L 46349,1)],1),(N 11476190574983 5 [(L 2,1),(L 7,2),(L 599,1),(N 195499141 2 [(L 2,2),(L 3,1),(L 5,1),(L 577,1),(L 5647,1)],1)],1)]),
  T 7,
  T 12,
  T 1,
  T 6,
  T 3,
  T 1,
  W 29 (N 593417207 5 [(L 2,1),(L 47,1),(N 6312949 2 [(L 2,2),(L 3,1),(L 23,1),(L 89,1),(L 257,1)],1)]),
  W 30 (N 1130288119 3 [(L 2,1),(L 3,1),(N 188381353 5 [(L 2,3),(L 3,1),(L 17,1),(L 19,2),(L 1279,1)],1)]),
  T 12,
  T 24,
  T 18,
  T 7,
  T 8,
  T 12,
  T 2,
  W 67 (N 147573952589732651243 2 [(L 2,1),(L 13,1),(L 38543,1),(N 2061907 5 [(L 2,1),(L 3,1),(L 7,1),(L 11,1),(L 4463,1)],1),(N 71420317 2 [(L 2,2),(L 3,1),(L 11,1),(L 19,1),(L 28477,1)],1)]),
  T 3,
  T 9,
  T 25,
  T 15,
  T 7,
  T 24,
  W 33 (N 8646608573 2 [(L 2,2),(L 7,1),(L 41,1),(L 2689,1),(L 2801,1)]),
  W 90 (N 1237940039285380274955203569 37 [(L 2,4),(L 3,1),(L 7,1),(N 39831959 13 [(L 2,1),(L 79,1),(N 252101 2 [(L 2,2),(L 5,2),(L 2521,1)],1)],1),(N 92497216996432757 2 [(L 2,2),(L 2731,1),(N 355499 2 [(L 2,1),(L 11,2),(L 13,1),(L 113,1)],1),(N 23818181 2 [(L 2,2),(L 5,1),(L 89,1),(L 13381,1)],1)],1)]),
  T 7,
  T 4,
  T 25,
  T 2,
  T 12,
  T 4,
  T 10,
  T 27,
  T 3]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def rs10690 : List Row := [
  T 5,
  T 17,
  T 15,
  T 12,
  T 5,
  T 18,
  T 6,
  T 4,
  T 13,
  T 10,
  W 30 (N 1130671609 13 [(L 2,3),(L 3,1),(L 11,1),(L 19,1),(L 431,1),(L 523,1)]),
  T 15,
  T 8,
  W 197 (N 200867255532373784442745261542645325315275374222849159605943 5 [(L 2,1),(L 1367,1),(N 1759129 13 [(L 2,3),(L 3,1),(L 7,1),(L 37,1),(L 283,1)],1),(N 14357113 10 [(L 2,3),(L 3,1),(L 7,1),(L 11,1),(L 17,1),(L 457,1)],1),(N 2909014116842204862487178653626589240227469 6 [(L 2,2),(L 3,2),(L 31,1),(L 877,1),(N 32315123006396723 2 [(L 2,1),(L 43,1),(L 181,1),(L 14071,1),(N 147537977 3 [(L 2,3),(N 18442247 5 [(L 2,1),(L 17,2),(L 31907,1)],1)],1)],1),(N 91976361954923214163 2 [(L 2,1),(L 3,2),(L 1439,1),(N 792689 3 [(L 2,4),(L 13,1),(L 37,1),(L 103,1)],1),(N 4479608879 7 [(L 2,1),(L 67,1),(L 139,1),(N 240503 5 [(L 2,1),(L 19,1),(L 6329,1)],1)],1)],1)],1)]),
  T 10,
  T 7,
  T 4,
  T 21,
  W 35 (N 34416700169 3 [(L 2,3),(L 19,1),(L 43,1),(L 433,1),(L 12161,1)]),
  T 4,
  T 20,
  T 2,
  T 15,
  T 3,
  T 1,
  T 6,
  T 19,
  T 8,
  T 5,
  T 2,
  T 10,
  T 11,
  T 13,
  T 14,
  T 11,
  W 28 (N 325653709 2 [(L 2,2),(L 3,1),(N 27137809 7 [(L 2,4),(L 3,3),(L 62819,1)],1)]),
  T 4,
  T 22,
  T 3,
  T 12,
  T 5,
  T 21,
  T 2,
  T 8,
  W 88 (N 309485009821345068781455037 2 [(L 2,2),(L 3,1),(N 4571996672147 2 [(L 2,1),(L 71,1),(N 32197159663 6 [(L 2,1),(L 3,1),(L 71,1),(N 75580187 5 [(L 2,1),(L 11,1),(N 3435463 10 [(L 2,1),(L 3,2),(L 17,1),(L 103,1),(L 109,1)],1)],1)],1)],1),(N 5640952812199 6 [(L 2,1),(L 3,1),(L 11,1),(N 85468982003 2 [(L 2,1),(L 5281,1),(N 8092121 3 [(L 2,3),(L 5,1),(L 101,1),(L 2003,1)],1)],1)],1)]),
  T 5,
  T 14,
  T 16]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def rs10738 : List Row := [
  T 12,
  T 9,
  T 10,
  W 31 (N 2204841053 2 [(L 2,2),(N 551210263 3 [(L 2,1),(L 3,1),(L 8161,1),(L 11257,1)],1)]),
  T 4,
  T 25,
  T 7,
  T 3,
  T 16,
  T 10,
  T 3,
  T 8,
  T 20,
  T 5,
  T 19,
  T 4,
  T 9,
  T 25,
  T 7,
  T 20,
  T 13,
  T 2,
  T 3,
  T 4,
  T 1,
  T 5,
  T 3,
  T 8,
  T 21,
  W 198 (N 401734511064747568885490523085290650630550748445698264682509 6 [(L 2,2),(L 3,1),(L 7,1),(N 7045418323 2 [(L 2,1),(L 3,2),(N 391412129 3 [(L 2,5),(N 12231629 2 [(L 2,2),(L 719,1),(L 4253,1)],1)],1)],1),(N 678817563967628834925365971205988940460950608269 2 [(L 2,2),(L 47,1),(N 2278786901 3 [(L 2,2),(L 5,2),(L 13,1),(N 1752913 5 [(L 2,4),(L 3,2),(L 7,1),(L 37,1),(L 47,1)],1)],1),(N 1663487594922347 2 [(L 2,1),(L 181,1),(L 461,1),(L 701,1),(N 14219753 3 [(L 2,3),(L 17,1),(L 19,1),(L 5503,1)],1)],1),(N 952515256850524546763 2 [(L 2,1),(L 11,1),(L 41,1),(L 673,1),(L 677,1),(L 2657,1),(N 872308523 2 [(L 2,1),(L 17,1),(L 37,1),(N 693409 7 [(L 2,5),(L 3,1),(L 31,1),(L 233,1)],1)],1)],1)],1)]),
  T 7,
  T 16,
  T 1,
  T 22,
  T 18,
  T 7,
  T 1,
  T 17,
  T 15,
  T 7,
  T 12,
  T 10,
  T 10,
  T 16,
  T 4,
  W 34 (N 17237645059 2 [(L 2,1),(L 3,1),(L 53,1),(L 4051,1),(L 13381,1)]),
  T 22,
  T 19]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def rs10786 : List Row := [
  T 17,
  W 29 (N 594743573 2 [(L 2,2),(L 17,1),(N 8746229 2 [(L 2,2),(L 17,1),(N 128621 2 [(L 2,2),(L 5,1),(L 59,1),(L 109,1)],1)],1)]),
  T 7,
  T 8,
  T 5,
  T 6,
  T 2,
  T 12,
  T 9,
  T 1,
  T 2,
  T 19,
  T 5,
  T 5,
  T 7,
  T 8,
  W 29 (N 594905063 5 [(L 2,1),(L 61,1),(N 4876271 7 [(L 2,1),(L 5,1),(L 7,1),(N 69661 6 [(L 2,2),(L 3,4),(L 5,1),(L 43,1)],1)],1)]),
  T 9,
  T 10,
  T 8,
  T 12,
  W 30 (N 1131819077 2 [(L 2,2),(L 29,1),(N 9757061 2 [(L 2,2),(L 5,1),(L 23,1),(L 21211,1)],1)]),
  T 15,
  T 3,
  T 1,
  T 2,
  W 30 (N 1131872977 10 [(L 2,4),(L 3,2),(L 13,1),(L 373,1),(L 1621,1)]),
  T 12,
  T 5,
  W 30 (N 1131905329 17 [(L 2,4),(L 3,1),(L 6317,1),(L 3733,1)]),
  T 7,
  T 23,
  T 4,
  T 10,
  T 3,
  T 4,
  T 8,
  W 58 (N 288230376209659739 2 [(L 2,1),(L 541,1),(L 15919,1),(L 26107,1),(N 640973 2 [(L 2,2),(N 160243 14 [(L 2,1),(L 3,1),(L 17,1),(L 1571,1)],1)],1)]),
  W 31 (N 2205733469 2 [(L 2,2),(L 503,1),(N 1096289 3 [(L 2,5),(L 34259,1)],1)]),
  T 4,
  T 8,
  W 33 (N 8648195207 5 [(L 2,1),(L 7,1),(N 617728229 2 [(L 2,2),(L 13,1),(L 19,1),(N 625231 3 [(L 2,1),(L 3,2),(L 5,1),(L 6947,1)],1)],1)]),
  W 71 (N 2361183241434880468751 13 [(L 2,1),(L 5,8),(L 12611,1),(N 284509 6 [(L 2,2),(L 3,2),(L 7,1),(L 1129,1)],1),(N 842353 10 [(L 2,4),(L 3,1),(L 7,1),(L 23,1),(L 109,1)],1)]),
  T 4,
  T 4,
  T 1,
  T 11,
  T 4]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def rs10834 : List Row := [
  T 5,
  T 9,
  T 19,
  T 8,
  T 9,
  T 2,
  T 7,
  T 12,
  T 9,
  T 14,
  T 2,
  T 3,
  T 13,
  T 22,
  T 6,
  T 4,
  T 12,
  T 2,
  T 22,
  T 15,
  T 8,
  T 1,
  T 15,
  T 8,
  T 5,
  W 74 (N 18889465931478639018289 7 [(L 2,4),(L 3,3),(L 13,1),(L 43,1),(N 217439 29 [(L 2,1),(L 13,1),(L 8363,1)],1),(N 359738303609 3 [(L 2,3),(N 44967287951 11 [(L 2,1),(L 5,2),(L 13,1),(L 1597,1),(L 43319,1)],1)],1)]),
  T 3,
  T 16,
  T 12,
  T 6,
  T 23,
  T 8,
  T 8,
  T 17,
  T 6,
  T 15,
  T 1,
  T 14,
  T 15,
  T 7,
  W 32 (N 4353747199 3 [(L 2,1),(L 3,1),(L 31,1),(L 127,1),(N 184309 7 [(L 2,2),(L 3,1),(L 15359,1)],1)]),
  T 26,
  T 2,
  T 15,
  T 4,
  T 5,
  T 15,
  T 3]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def rs10882 : List Row := [
  T 1,
  W 54 (N 18014398568121019 2 [(L 2,1),(L 3,1),(L 7,1),(L 19,1),(N 22574434295891 6 [(L 2,1),(L 5,1),(L 307,1),(L 4783,1),(N 1537369 13 [(L 2,3),(L 3,1),(L 7,1),(L 9151,1)],1)],1)]),
  T 14,
  T 7,
  T 5,
  T 1,
  T 14,
  T 8,
  T 25,
  T 13,
  T 10,
  W 28 (N 327465001 7 [(L 2,3),(L 3,2),(L 5,4),(L 19,1),(L 383,1)]),
  T 8,
  T 26,
  T 3,
  T 16,
  W 29 (N 595943927 5 [(L 2,1),(L 47,1),(L 79,1),(N 80251 2 [(L 2,1),(L 3,1),(L 5,3),(L 107,1)],1)]),
  T 9,
  T 7,
  T 12,
  T 1,
  W 37 (N 137497993883 2 [(L 2,1),(N 68748996941 2 [(L 2,2),(L 5,1),(L 13,1),(L 19,1),(N 13916801 3 [(L 2,7),(L 5,2),(L 4349,1)],1)],1)]),
  T 3,
  T 8,
  T 12,
  T 2,
  T 3,
  T 23,
  T 9,
  T 2,
  T 19,
  T 8,
  T 4,
  W 38 (N 274937066947 2 [(L 2,1),(L 3,2),(N 15274281497 3 [(L 2,3),(L 1031,1),(N 1851877 2 [(L 2,2),(L 3,3),(L 13,1),(L 1319,1)],1)],1)]),
  T 3,
  T 7,
  W 32 (N 4354225237 5 [(L 2,2),(L 3,2),(L 43,1),(L 71,1),(L 173,1),(L 229,1)]),
  W 30 (N 1133032429 2 [(L 2,2),(L 3,3),(L 11,1),(N 953731 2 [(L 2,1),(L 3,2),(L 5,1),(L 10597,1)],1)]),
  T 3,
  W 31 (N 2206785143 5 [(L 2,1),(L 59,1),(N 18701569 11 [(L 2,8),(L 3,2),(L 8117,1)],1)]),
  T 8,
  T 13,
  T 11,
  T 16,
  T 8,
  T 22,
  T 26,
  W 32 (N 4354345049 3 [(L 2,3),(L 17,1),(L 653,1),(L 49031,1)])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def rs10930 : List Row := [
  T 25,
  T 17,
  T 15,
  T 7,
  W 45 (N 35184431379437 2 [(L 2,2),(L 277,1),(L 9277,1),(N 3422971 3 [(L 2,1),(L 3,2),(L 5,1),(L 73,1),(L 521,1)],1)]),
  T 10,
  T 23,
  T 4,
  T 24,
  T 2,
  T 18,
  T 7,
  T 13,
  W 66 (N 73786976294897366467 3 [(L 2,1),(L 3,1),(L 7,1),(L 1777,1),(N 988650967319149 2 [(L 2,2),(L 3,1),(L 7,2),(L 577,1),(L 3257,1),(N 894689 3 [(L 2,5),(L 73,1),(L 383,1)],1)],1)]),
  T 2,
  T 19,
  T 4,
  T 9,
  W 31 (N 2207079551 53 [(L 2,1),(L 5,2),(L 13,1),(L 353,1),(L 9619,1)]),
  T 23,
  T 12,
  T 22,
  T 3,
  T 7,
  T 5,
  T 6,
  T 6,
  T 24,
  W 28 (N 328173371 2 [(L 2,1),(L 5,1),(L 7,1),(L 67,1),(L 167,1),(L 419,1)]),
  T 21,
  T 19,
  T 8,
  T 20,
  T 13,
  T 2,
  T 3,
  T 4,
  T 2,
  T 6,
  T 19,
  W 28 (N 328304609 3 [(L 2,5),(L 137,1),(N 74887 3 [(L 2,1),(L 3,1),(L 7,1),(L 1783,1)],1)]),
  T 2,
  T 18,
  T 12,
  T 13,
  T 5,
  T 11,
  T 8]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def rs10978 : List Row := [
  T 13,
  W 53 (N 9007199314435193 5 [(L 2,3),(L 13,1),(L 431,1),(N 76091 2 [(L 2,1),(L 5,1),(L 7,1),(L 1087,1)],1),(N 2640863 5 [(L 2,1),(L 7,1),(N 188633 3 [(L 2,3),(L 17,1),(L 19,1),(L 73,1)],1)],1)]),
  T 6,
  T 7,
  T 12,
  T 6,
  T 22,
  T 11,
  T 16,
  T 1,
  T 3,
  T 7,
  T 1,
  T 5,
  T 2,
  T 19,
  T 4,
  T 1,
  W 31 (N 2207604743 5 [(L 2,1),(L 7,2),(L 2239,1),(L 10061,1)]),
  T 3,
  T 9,
  W 29 (N 597046847 5 [(L 2,1),(L 11,1),(L 109,1),(L 307,1),(L 811,1)]),
  T 6,
  T 3,
  T 16,
  T 6,
  T 3,
  T 19,
  T 16,
  T 9,
  W 71 (N 2361183241434882421301 2 [(L 2,2),(L 5,2),(L 47,1),(L 739,1),(N 679809760583561 3 [(L 2,3),(L 5,1),(L 139,1),(L 163,1),(N 750110077 6 [(L 2,2),(L 3,2),(N 20836391 7 [(L 2,1),(L 5,1),(L 17,1),(L 23,1),(L 73,2)],1)],1)],1)]),
  T 11,
  T 16,
  T 2,
  T 2,
  T 3,
  T 24,
  T 9,
  T 14,
  T 4,
  T 8,
  T 10,
  T 10,
  T 12,
  T 9,
  T 18,
  T 10,
  T 12]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def rs11026 : List Row := [
  W 40 (N 1099571979367 5 [(L 2,1),(L 3,2),(L 7,1),(N 8726761741 2 [(L 2,2),(L 3,1),(L 5,1),(L 113,1),(N 1287133 2 [(L 2,2),(L 3,1),(L 7,2),(L 11,1),(L 199,1)],1)],1)]),
  W 42 (N 4398106851709 10 [(L 2,2),(L 3,1),(N 366508904309 2 [(L 2,2),(L 19,1),(L 109,1),(L 839,1),(L 52733,1)],1)]),
  T 3,
  T 7,
  T 4,
  T 14,
  T 19,
  T 15,
  T 13,
  W 46 (N 70368804562219 2 [(L 2,1),(L 3,1),(L 647,1),(L 28867,1),(N 627947 2 [(L 2,1),(L 11,1),(L 17,1),(L 23,1),(L 73,1)],1)]),
  T 11,
  W 31 (N 2208055169 3 [(L 2,7),(L 11,1),(N 1568221 6 [(L 2,2),(L 3,1),(L 5,1),(L 59,1),(L 443,1)],1)]),
  T 5,
  T 2,
  T 6,
  T 7,
  T 4,
  W 114 (N 20769187434139310514121985376607369 13 [(L 2,3),(L 3,1),(L 5021,1),(N 726923 5 [(L 2,1),(L 7,1),(L 137,1),(L 379,1)],1),(N 237098950909867285027429 6 [(L 2,2),(L 3,1),(N 19758245909155607085619 2 [(L 2,1),(L 3,1),(L 29,1),(L 1949,1),(L 6689,1),(N 8710159401787 2 [(L 2,1),(L 3,1),(L 251,1),(L 37277,1),(N 155153 3 [(L 2,4),(L 9697,1)],1)],1)],1)],1)]),
  T 2,
  T 15,
  T 4,
  W 149 (N 713623846352979940529142984724747568250761963 5 [(L 2,1),(L 23,1),(N 6423763 2 [(L 2,1),(L 3,1),(L 23,1),(L 46549,1)],1),(N 10274538133 2 [(L 2,2),(L 3,2),(L 17,1),(N 16788461 2 [(L 2,2),(L 5,1),(L 13,2),(L 4967,1)],1)],1),(N 14779101583 6 [(L 2,1),(L 3,2),(L 7,2),(L 23,1),(N 728537 3 [(L 2,3),(L 19,1),(L 4793,1)],1)],1),(N 15904194200288371 2 [(L 2,1),(L 3,4),(L 5,1),(L 167,1),(L 613,1),(L 5659,1),(L 33893,1)],1)]),
  T 11,
  T 27,
  T 8,
  T 6,
  T 10,
  T 4,
  T 8,
  T 18,
  T 2,
  T 12,
  T 13,
  W 162 (N 5846006549323611672814739330865132078623789549657 3 [(L 2,3),(L 103,1),(N 866409683 2 [(L 2,1),(L 1373,1),(N 315517 2 [(L 2,2),(L 3,1),(L 26293,1)],1)],1),(N 25582376918851 2 [(L 2,1),(L 3,1),(L 5,2),(N 145543 3 [(L 2,1),(L 3,1),(L 127,1),(L 191,1)],1),(N 1171813 2 [(L 2,2),(L 3,1),(N 97651 2 [(L 2,1),(L 3,2),(L 5,2),(L 7,1),(L 31,1)],1)],1)],1),(N 320086896168605559824293 6 [(L 2,2),(L 3,1),(L 7,1),(L 11,1),(N 15063561521 3 [(L 2,4),(L 5,1),(L 7,1),(N 26899217 3 [(L 2,4),(N 1681201 13 [(L 2,4),(L 3,2),(L 5,2),(L 467,1)],1)],1)],1),(N 22996845023 5 [(L 2,1),(N 11498422511 11 [(L 2,1),(L 5,1),(L 103,1),(L 173,2),(L 373,1)],1)],1)],1)]),
  T 23,
  W 36 (N 68780257561 13 [(L 2,3),(L 3,2),(L 5,1),(L 7,1),(L 37,2),(L 19937,1)]),
  T 12,
  T 9,
  T 19,
  T 11,
  T 8,
  T 2,
  T 14,
  T 8,
  T 4,
  T 5,
  T 3,
  T 7]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def rs11074 : List Row := [
  T 20,
  T 6,
  W 34 (N 17240837587 5 [(L 2,1),(L 3,1),(L 7,1),(N 410496133 2 [(L 2,2),(L 3,1),(N 34208011 2 [(L 2,1),(L 3,2),(L 5,1),(L 47,1),(L 8087,1)],1)],1)]),
  W 32 (N 4355968831 6 [(L 2,1),(L 3,1),(L 5,1),(L 89,1),(L 227,1),(L 7187,1)]),
  T 8,
  T 13,
  W 55 (N 36028797079744793 5 [(L 2,3),(L 29,1),(N 155296539136831 7 [(L 2,1),(L 3,1),(L 5,1),(L 7,1),(L 13,1),(L 1249,1),(N 45544579 2 [(L 2,1),(L 3,1),(L 59,1),(N 128657 6 [(L 2,4),(L 11,1),(L 17,1),(L 43,1)],1)],1)],1)]),
  T 3,
  T 1,
  T 13,
  T 10,
  T 3,
  T 5,
  T 10,
  T 14,
  T 16,
  T 9,
  T 6,
  T 7,
  T 11,
  T 1,
  T 1,
  T 3,
  T 8,
  T 12,
  T 9,
  T 26,
  T 16,
  T 8,
  T 14,
  W 167 (N 187072209578355573530071658587684226515959425315381 2 [(L 2,2),(L 5,1),(N 6044573 2 [(L 2,2),(N 1511143 3 [(L 2,1),(L 3,1),(N 251857 13 [(L 2,4),(L 3,3),(L 11,1),(L 53,1)],1)],1)],1),(N 104664959437321067 2 [(L 2,1),(L 7,1),(N 7476068531237219 2 [(L 2,1),(L 11,1),(N 339821296874419 2 [(L 2,1),(L 3,1),(N 111317 2 [(L 2,2),(L 17,1),(L 1637,1)],1),(N 508789159 3 [(L 2,1),(L 3,1),(L 17,1),(L 43,1),(L 311,1),(L 373,1)],1)],1)],1)],1),(N 14784694119844580348528759 7 [(L 2,1),(N 73859 2 [(L 2,1),(L 36929,1)],1),(N 5607233 3 [(L 2,6),(N 87613 2 [(L 2,2),(L 3,1),(L 7,2),(L 149,1)],1)],1),(N 17849675366057 3 [(L 2,3),(L 227,1),(L 17293,1),(N 568387 2 [(L 2,1),(L 3,2),(L 7,1),(L 13,1),(L 347,1)],1)],1)],1)]),
  T 4,
  T 1,
  T 10,
  T 6,
  T 8,
  T 5,
  W 41 (N 2199084533537 5 [(L 2,5),(L 11,1),(L 56167,1),(N 111229 2 [(L 2,2),(L 3,1),(L 13,1),(L 23,1),(L 31,1)],1)]),
  W 39 (N 549817125089 3 [(L 2,5),(L 7,1),(L 11,1),(L 47,1),(N 4747661 2 [(L 2,2),(L 5,1),(L 23,1),(L 10321,1)],1)]),
  T 4,
  T 21,
  T 26,
  T 2,
  T 23,
  T 12,
  T 5,
  T 3,
  T 7]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def rs11122 : List Row := [
  T 4,
  T 14,
  W 31 (N 2209016519 13 [(L 2,1),(L 13757,1),(N 80287 3 [(L 2,1),(L 3,1),(L 13381,1)],1)]),
  W 40 (N 1099573071931 2 [(L 2,1),(L 3,3),(L 5,1),(L 827,1),(N 4924417 5 [(L 2,10),(L 3,1),(L 7,1),(L 229,1)],1)]),
  T 12,
  T 1,
  T 26,
  W 52 (N 4503599688725999 7 [(L 2,1),(L 7,2),(L 53,1),(N 867077337067 2 [(L 2,1),(L 3,1),(L 499,1),(N 289604989 10 [(L 2,2),(L 3,2),(L 113,1),(N 71191 3 [(L 2,1),(L 3,2),(L 5,1),(L 7,1),(L 113,1)],1)],1)],1)]),
  T 25,
  T 1,
  T 11,
  T 4,
  T 5,
  T 21,
  T 6,
  T 7,
  T 17,
  T 2,
  T 26,
  W 32 (N 4356677791 7 [(L 2,1),(L 3,2),(L 5,1),(L 677,1),(N 71503 3 [(L 2,1),(L 3,1),(L 17,1),(L 701,1)],1)]),
  T 20,
  T 14,
  T 2,
  T 24,
  T 4,
  T 10,
  W 31 (N 2209283051 2 [(L 2,1),(L 5,2),(L 13,1),(L 103,1),(L 32999,1)]),
  T 7,
  T 5,
  T 2,
  T 2,
  T 8,
  T 24,
  T 1,
  T 2,
  T 12,
  T 12,
  W 29 (N 598814927 5 [(L 2,1),(N 299407463 5 [(L 2,1),(L 193,2),(L 4019,1)],1)]),
  T 15,
  T 12,
  T 9,
  T 26,
  T 7,
  T 20,
  T 13,
  T 1,
  W 46 (N 70368806032667 2 [(L 2,1),(N 741121 7 [(L 2,8),(L 3,1),(L 5,1),(L 193,1)],1),(N 47474573 2 [(L 2,2),(N 11868643 3 [(L 2,1),(L 3,2),(L 773,1),(L 853,1)],1)],1)]),
  W 28 (N 330501967 3 [(L 2,1),(L 3,1),(L 149,1),(L 337,1),(L 1097,1)])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def rs11170 : List Row := [
  T 1,
  T 22,
  T 2,
  T 8,
  T 12,
  W 37 (N 137500986563 2 [(L 2,1),(N 68750493281 11 [(L 2,5),(L 5,1),(L 7,1),(L 37,1),(L 151,1),(L 10987,1)],1)]),
  W 82 (N 4835703278458516760368669 6 [(L 2,2),(L 3,4),(L 227,1),(L 373,1),(L 10099,1),(N 17454265308083 2 [(L 2,1),(L 41,2),(L 733,1),(L 1663,1),(L 4259,1)],1)]),
  T 27,
  T 13,
  T 13,
  T 10,
  T 8,
  T 1,
  W 33 (N 8652101417 3 [(L 2,3),(L 7,1),(N 154501811 2 [(L 2,1),(L 5,1),(L 23,1),(L 191,1),(L 3517,1)],1)]),
  T 2,
  T 12,
  T 8,
  T 1,
  T 18,
  T 3,
  T 4,
  T 1,
  T 27,
  T 3,
  T 13,
  T 18,
  T 2,
  T 11,
  T 12,
  W 94 (N 19807040628566084398447653649 29 [(L 2,4),(L 3,1),(L 7,2),(L 23,1),(L 47,1),(L 199,1),(L 463,1),(L 1471,1),(N 57479084317877 2 [(L 2,2),(L 13,1),(L 37,1),(L 607,1),(N 49217107 2 [(L 2,1),(L 3,1),(L 19,1),(N 431729 3 [(L 2,4),(L 11,2),(L 223,1)],1)],1)],1)]),
  T 7,
  T 3,
  T 9,
  T 25,
  T 27,
  T 12,
  T 4,
  T 22,
  T 3,
  T 16,
  T 5,
  T 1,
  T 19,
  T 15,
  T 1,
  W 37 (N 137501432903 5 [(L 2,1),(N 152231 14 [(L 2,1),(L 5,1),(L 13,1),(L 1171,1)],1),(N 451621 2 [(L 2,2),(L 3,2),(L 5,1),(L 13,1),(L 193,1)],1)]),
  T 3,
  T 3]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def rs11218 : List Row := [
  T 13,
  T 5,
  W 30 (N 1136355469 2 [(L 2,2),(L 3,1),(L 31,1),(L 503,1),(L 6073,1)]),
  T 12,
  W 101 (N 2535301200456458802993468254633 3 [(L 2,3),(L 13,1),(L 1193,1),(L 2683,1),(L 3851,1),(L 11299,1),(N 175033662039443 2 [(L 2,1),(L 17,1),(N 5148048883513 5 [(L 2,3),(L 3,1),(L 61,1),(N 3516426833 3 [(L 2,4),(N 219776677 2 [(L 2,2),(L 3,1),(L 7,1),(L 167,1),(L 15667,1)],1)],1)],1)],1)]),
  T 13,
  T 2,
  W 48 (N 281475039178909 2 [(L 2,2),(L 3,2),(L 83,1),(L 2333,1),(N 40377977 3 [(L 2,3),(L 29,1),(L 269,1),(L 647,1)],1)]),
  T 12,
  W 37 (N 137501567117 2 [(L 2,2),(N 34375391779 3 [(L 2,1),(L 3,1),(L 7,1),(L 13,1),(N 62958593 3 [(L 2,10),(L 61483,1)],1)],1)]),
  T 3,
  T 15,
  T 1,
  T 5,
  T 18,
  T 4,
  T 4,
  T 10,
  T 14,
  T 8,
  T 25,
  T 5,
  T 3,
  T 4,
  T 16,
  T 9,
  W 42 (N 4398109259107 2 [(L 2,1),(L 3,1),(L 83,1),(N 8831544697 10 [(L 2,3),(L 3,4),(L 13,1),(L 29,1),(L 36151,1)],1)]),
  T 7,
  T 17,
  T 2,
  T 7,
  T 3,
  T 16,
  T 1,
  T 3,
  T 7,
  T 12,
  T 6,
  W 34 (N 17242841437 7 [(L 2,2),(L 3,1),(N 1436903453 2 [(L 2,2),(N 359225863 3 [(L 2,1),(L 3,1),(L 257,1),(N 232961 12 [(L 2,9),(L 5,1),(L 7,1),(L 13,1)],1)],1)],1)]),
  T 8,
  T 17,
  T 9,
  T 11,
  T 4,
  T 8,
  T 25,
  W 30 (N 1136848819 3 [(L 2,1),(L 3,1),(L 7,1),(N 27067829 2 [(L 2,2),(L 1153,1),(L 5869,1)],1)]),
  T 3]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def rs11266 : List Row := [
  T 12,
  W 33 (N 8653041587 2 [(L 2,1),(L 7,1),(L 857,1),(N 721207 3 [(L 2,1),(L 3,2),(L 103,1),(L 389,1)],1)]),
  T 7,
  T 8,
  T 9,
  T 2,
  T 10,
  T 12,
  T 1,
  T 18,
  T 14,
  T 4,
  T 4,
  T 22,
  T 6,
  T 19,
  W 41 (N 2199086441213 2 [(L 2,2),(L 53,1),(L 83,1),(N 124976497 11 [(L 2,4),(L 3,1),(N 2603677 2 [(L 2,2),(L 3,1),(N 216973 6 [(L 2,2),(L 3,3),(L 7,2),(L 41,1)],1)],1)],1)]),
  T 13,
  T 2,
  T 3,
  T 1,
  T 13,
  T 27,
  W 28 (N 331846147 2 [(L 2,1),(L 3,5),(N 682811 2 [(L 2,1),(L 5,1),(N 68281 7 [(L 2,3),(L 3,1),(L 5,1),(L 569,1)],1)],1)]),
  T 12,
  W 34 (N 17243234837 2 [(L 2,2),(L 137,1),(N 31465757 2 [(L 2,2),(L 7,1),(N 1123777 5 [(L 2,6),(L 3,2),(L 1951,1)],1)],1)]),
  T 2,
  T 8,
  T 12,
  T 18,
  T 2,
  T 12,
  T 20,
  T 1,
  T 3,
  T 7,
  T 4,
  T 26,
  T 15,
  T 8,
  T 16,
  W 38 (N 274941407759 7 [(L 2,1),(N 128857 5 [(L 2,3),(L 3,1),(L 7,1),(L 13,1),(L 59,1)],1),(N 1066847 5 [(L 2,1),(L 11,1),(L 71,1),(L 683,1)],1)]),
  T 26,
  T 8,
  W 28 (N 332082859 3 [(L 2,1),(L 3,1),(L 271,1),(N 204233 3 [(L 2,3),(L 7,2),(L 521,1)],1)]),
  T 6,
  T 10,
  T 7]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def rs11314 : List Row := [
  T 13,
  T 5,
  T 3,
  T 19,
  T 8,
  T 13,
  T 10,
  W 39 (N 549819461291 2 [(L 2,1),(L 5,1),(L 11,2),(L 2087,1),(N 217727 5 [(L 2,1),(N 108863 5 [(L 2,1),(L 13,1),(L 53,1),(L 79,1)],1)],1)]),
  T 9,
  T 5,
  W 47 (N 140737551946331 2 [(L 2,1),(L 5,1),(N 577957 2 [(L 2,2),(L 3,1),(L 48163,1)],1),(N 24350869 2 [(L 2,2),(L 3,4),(L 17,1),(L 4421,1)],1)]),
  T 15,
  T 1,
  T 2,
  W 38 (N 274941644639 7 [(L 2,1),(N 137470822319 19 [(L 2,1),(L 61,1),(N 1126810019 2 [(L 2,1),(L 151,1),(L 349,1),(L 10691,1)],1)],1)]),
  T 11,
  T 12,
  T 14,
  W 47 (N 140737552036583 5 [(L 2,1),(L 73,1),(L 2143,1),(N 449816069 2 [(L 2,2),(L 13,1),(N 8650309 6 [(L 2,2),(L 3,1),(L 107,1),(L 6737,1)],1)],1)]),
  T 4,
  T 8,
  W 30 (N 1137648989 2 [(L 2,2),(L 7,1),(L 3323,1),(L 12227,1)]),
  T 6,
  W 31 (N 2211402119 11 [(L 2,1),(L 8053,1),(N 137303 5 [(L 2,1),(L 11,1),(L 79,2)],1)]),
  T 4,
  T 10,
  T 7,
  T 19,
  T 21,
  T 18,
  T 19,
  T 3,
  T 4,
  T 1,
  T 6,
  T 24,
  T 4,
  W 33 (N 8653988813 2 [(L 2,2),(L 7,1),(N 309071029 2 [(L 2,2),(L 3,1),(L 7,2),(L 59,2),(L 151,1)],1)]),
  T 10,
  W 35 (N 34423792589 2 [(L 2,2),(L 43,1),(N 200138329 7 [(L 2,3),(L 3,2),(L 13,1),(L 37,1),(L 5779,1)],1)]),
  T 8,
  T 1,
  T 2,
  T 23,
  T 9,
  T 2,
  W 75 (N 37778931862957225390823 5 [(L 2,1),(L 1667,1),(N 14857519 3 [(L 2,1),(L 3,1),(L 13,1),(L 67,1),(L 2843,1)],1),(N 762671969407 3 [(L 2,1),(L 3,4),(L 719,1),(L 2341,1),(L 2797,1)],1)]),
  T 3]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def rs11362 : List Row := [
  T 8,
  T 9,
  T 15,
  T 11,
  T 24,
  T 10,
  T 11,
  T 3,
  T 1,
  T 26,
  T 11,
  T 4,
  T 5,
  T 9,
  T 2,
  T 7,
  T 9,
  W 49 (N 562950017611427 2 [(L 2,1),(L 3643,1),(N 77264619491 2 [(L 2,1),(L 5,1),(L 83,1),(L 317,1),(N 293659 2 [(L 2,1),(L 3,1),(L 17,1),(L 2879,1)],1)],1)]),
  T 6,
  T 12,
  W 57 (N 144115188139989347 2 [(L 2,1),(L 7,1),(L 127,1),(L 163,1),(L 5309,1),(N 93665071 6 [(L 2,1),(L 3,2),(L 5,1),(L 17,1),(L 29,1),(L 2111,1)],1)]),
  W 34 (N 17244274759 3 [(L 2,1),(L 3,1),(L 1409,1),(N 2039777 3 [(L 2,5),(L 63743,1)],1)]),
  T 2,
  T 24,
  W 48 (N 281475040991447 5 [(L 2,1),(L 17,1),(L 61,1),(N 135716027479 3 [(L 2,1),(L 3,1),(L 17,1),(L 149,1),(L 1867,1),(L 4783,1)],1)]),
  T 18,
  W 51 (N 2251799877954701 10 [(L 2,2),(L 5,2),(L 2309,1),(N 9752273183 5 [(L 2,1),(L 39607,1),(N 123113 3 [(L 2,3),(L 11,1),(L 1399,1)],1)],1)]),
  T 8,
  W 40 (N 1099576044701 2 [(L 2,2),(L 5,2),(L 7,1),(L 613,1),(N 2562517 6 [(L 2,2),(L 3,4),(L 11,1),(L 719,1)],1)]),
  W 37 (N 137503415807 5 [(L 2,1),(N 68751707903 5 [(L 2,1),(N 34375853951 23 [(L 2,1),(L 5,2),(L 89,1),(L 761,1),(L 10151,1)],1)],1)]),
  T 2,
  T 11,
  T 1,
  T 26,
  T 11,
  T 3,
  T 4,
  W 45 (N 35184436551167 5 [(L 2,1),(L 7,2),(N 359024862767 5 [(L 2,1),(L 23,1),(L 31,1),(N 251770591 3 [(L 2,1),(L 3,2),(L 5,1),(L 43,1),(L 67,1),(L 971,1)],1)],1)]),
  T 19,
  T 20,
  T 16,
  T 13,
  T 7,
  T 8,
  T 1,
  T 1,
  T 15,
  T 12]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def rs11410 : List Row := [
  T 25,
  T 2,
  W 211 (N 3291009114642412084309938365114701009965471731267159726759954849 3 [(L 2,5),(L 19,1),(L 349,1),(N 313467031 6 [(L 2,1),(L 3,3),(L 5,1),(N 1160989 6 [(L 2,2),(L 3,1),(N 96749 2 [(L 2,2),(L 19,2),(L 67,1)],1)],1)],1),(N 11030785729 7 [(L 2,6),(L 3,1),(L 37,1),(N 1552757 2 [(L 2,2),(L 19,1),(L 20431,1)],1)],1),(N 571998907310531 7 [(L 2,1),(L 5,1),(L 7,2),(L 953,1),(N 1224915749 2 [(L 2,2),(L 7,1),(N 43746991 7 [(L 2,1),(L 3,1),(L 5,1),(L 7,1),(N 208319 11 [(L 2,1),(L 11,1),(L 17,1),(L 557,1)],1)],1)],1)],1),(N 7841633863252785339979951 3 [(L 2,1),(L 3,1),(L 5,2),(L 11,1),(L 13,1),(L 19,1),(N 8128357 2 [(L 2,2),(L 3,1),(L 83,1),(L 8161,1)],1),(N 95393 3 [(L 2,5),(L 11,1),(L 271,1)],1),(N 24814549 2 [(L 2,2),(L 3,2),(L 11,1),(L 223,1),(L 281,1)],1)],1)]),
  T 11,
  T 5,
  T 6,
  W 42 (N 4398111200729 3 [(L 2,3),(L 7,1),(N 78537700013 2 [(L 2,2),(N 19634425003 2 [(L 2,1),(L 3,3),(L 29,2),(N 432343 3 [(L 2,1),(L 3,2),(L 24019,1)],1)],1)],1)]),
  T 11,
  T 9,
  W 29 (N 601742657 3 [(L 2,6),(L 1979,1),(L 4751,1)]),
  T 6,
  T 4,
  T 12,
  T 9,
  T 2,
  T 7,
  W 40 (N 1099576453967 5 [(L 2,1),(L 293,1),(L 593,1),(L 709,1),(L 4463,1)]),
  T 1,
  T 18,
  T 12,
  T 12,
  T 2,
  T 18,
  T 3,
  T 1,
  T 9,
  T 3,
  T 8,
  T 4,
  T 25,
  T 10,
  T 15,
  T 1,
  T 13,
  T 15,
  T 7,
  T 24,
  T 2,
  T 3,
  T 4,
  T 4,
  T 1,
  T 23,
  T 4,
  T 1,
  T 1,
  T 6,
  T 12]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def rs11458 : List Row := [
  T 8,
  W 30 (N 1139058559 13 [(L 2,1),(L 3,3),(L 11,1),(L 67,1),(L 28621,1)]),
  T 19,
  T 16,
  T 12,
  T 6,
  T 10,
  T 8,
  T 8,
  T 1,
  T 15,
  T 7,
  T 20,
  T 14,
  T 7,
  T 24,
  T 5,
  T 1,
  T 26,
  T 11,
  W 33 (N 8655434327 5 [(L 2,1),(L 7,1),(L 11,1),(L 61,1),(N 921379 2 [(L 2,1),(L 3,1),(N 153563 2 [(L 2,1),(N 76781 2 [(L 2,2),(L 5,1),(L 11,1),(L 349,1)],1)],1)],1)]),
  T 22,
  T 23,
  T 8,
  T 17,
  W 89 (N 618970019642690137514479427 2 [(L 2,1),(L 13,2),(L 23,1),(N 363047 5 [(L 2,1),(N 181523 2 [(L 2,1),(L 11,1),(L 37,1),(L 223,1)],1)],1),(N 219311914155513017 3 [(L 2,3),(L 499,1),(L 2113,1),(L 2707,1),(N 9604703 5 [(L 2,1),(L 89,1),(L 53959,1)],1)],1)]),
  T 10,
  T 19,
  T 4,
  T 9,
  T 6,
  T 4,
  T 1,
  T 22,
  T 2,
  T 8,
  T 12,
  T 5,
  T 15,
  W 44 (N 17592251635747 3 [(L 2,1),(L 3,3),(L 23,1),(N 14164453813 5 [(L 2,2),(L 3,1),(L 37,1),(N 31901923 2 [(L 2,1),(L 3,2),(L 13,1),(N 136333 2 [(L 2,2),(L 3,2),(L 7,1),(L 541,1)],1)],1)],1)]),
  T 12,
  T 2,
  T 26,
  T 8,
  T 16,
  T 13,
  T 2,
  T 7]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def rs11506 : List Row := [
  T 13,
  T 21,
  T 27,
  T 8,
  T 8,
  T 2,
  T 7,
  T 15,
  T 9,
  T 25,
  T 2,
  T 12,
  T 16,
  .except,
  T 7,
  T 19,
  W 33 (N 8655938897 3 [(L 2,4),(L 11,1),(L 953,1),(L 51607,1)]),
  T 26,
  T 2,
  T 12,
  T 20,
  T 1,
  T 6,
  T 4,
  T 5,
  T 21,
  T 2,
  T 4,
  T 20,
  T 1,
  T 2,
  T 4,
  T 12,
  T 1,
  T 3,
  T 3,
  T 13,
  T 14,
  T 14,
  T 12,
  T 5,
  T 10,
  T 18,
  T 4,
  T 9,
  T 1,
  T 18,
  T 3]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def rs11554 : List Row := [
  T 1,
  T 18,
  T 6,
  T 12,
  T 8,
  T 10,
  T 10,
  T 11,
  T 1,
  T 5,
  T 15,
  T 3,
  T 8,
  T 9,
  T 6,
  T 12,
  T 9,
  T 2,
  T 2,
  T 3,
  T 4,
  T 25,
  T 3,
  T 12,
  T 25,
  T 9,
  T 10,
  T 11,
  T 12,
  T 13,
  T 22,
  T 3,
  T 4,
  T 2,
  T 6,
  T 4,
  T 1,
  T 26,
  T 7,
  T 7,
  T 9,
  T 9,
  T 7,
  T 4,
  T 8,
  T 2,
  T 10,
  T 3]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def rs11602 : List Row := [
  T 1,
  T 9,
  T 10,
  W 88 (N 309485009821345068791107459 2 [(L 2,1),(L 3,2),(N 17193611656741392710617081 37 [(L 2,3),(L 3,1),(L 5,1),(L 7,2),(N 2924083615092073590241 11 [(L 2,5),(L 3,3),(L 5,1),(L 7,1),(L 823,1),(N 117491964450137 3 [(L 2,3),(L 89,1),(L 137,2),(N 8791987 3 [(L 2,1),(L 3,1),(L 7,1),(N 209333 2 [(L 2,2),(L 59,1),(L 887,1)],1)],1)],1)],1)],1)]),
  T 4,
  T 1,
  T 11,
  T 4,
  T 9,
  T 1,
  T 27,
  T 7,
  T 4,
  T 9,
  T 15,
  T 8,
  T 12,
  T 13,
  T 6,
  T 16,
  T 13,
  T 17,
  W 59 (N 576460752370303883 2 [(L 2,1),(L 67,1),(L 13033,1),(N 149867 2 [(L 2,1),(N 74933 2 [(L 2,2),(L 11,1),(L 13,1),(L 131,1)],1)],1),(N 2202493 2 [(L 2,2),(L 3,1),(L 29,1),(L 6329,1)],1)]),
  T 7,
  T 1,
  T 9,
  W 39 (N 549822972143 5 [(L 2,1),(L 137,1),(N 2006653183 3 [(L 2,1),(L 3,1),(L 457,1),(N 731821 6 [(L 2,2),(L 3,1),(L 5,1),(L 12197,1)],1)],1)]),
  T 7,
  T 12,
  T 1,
  T 23,
  T 8,
  T 9,
  T 1,
  T 3,
  T 3,
  W 28 (N 335837311 15 [(L 2,1),(L 3,1),(L 5,1),(L 43,1),(N 260339 2 [(L 2,1),(L 13,1),(L 17,1),(L 19,1),(L 31,1)],1)]),
  T 5,
  T 26,
  T 8,
  T 4,
  T 9,
  T 11,
  T 8,
  T 1,
  W 29 (N 604365683 2 [(L 2,1),(L 4451,1),(N 67891 3 [(L 2,1),(L 3,1),(L 5,1),(L 31,1),(L 73,1)],1)]),
  T 3,
  T 8]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def rs11650 : List Row := [
  T 12,
  T 2,
  T 7,
  T 7,
  T 8,
  T 21,
  T 2,
  T 4,
  T 13,
  T 10,
  T 6,
  W 28 (N 336104617 11 [(L 2,3),(L 3,1),(N 14004359 13 [(L 2,1),(L 59,1),(N 118681 14 [(L 2,3),(L 3,1),(L 5,1),(L 23,1),(L 43,1)],1)],1)]),
  T 16,
  T 6,
  T 2,
  T 7,
  T 4,
  T 2,
  T 14,
  T 11,
  T 4,
  T 13,
  T 10,
  T 3,
  T 12,
  T 9,
  T 2,
  T 16,
  T 12,
  T 9,
  W 30 (N 1141608899 2 [(L 2,1),(L 18691,1),(L 30539,1)]),
  T 12,
  T 8,
  T 6,
  T 2,
  T 20,
  T 12,
  W 53 (N 9007199322421787 2 [(L 2,1),(L 1063,1),(N 4236688298411 2 [(L 2,1),(L 5,1),(L 17,1),(N 79349 2 [(L 2,2),(L 83,1),(L 239,1)],1),(N 314077 2 [(L 2,2),(L 3,1),(L 7,1),(L 3739,1)],1)],1)]),
  T 6,
  T 20,
  T 4,
  T 13,
  T 18,
  T 12,
  T 24,
  T 5,
  T 14,
  T 4]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def rs11698 : List Row := [
  T 5,
  T 22,
  T 3,
  T 16,
  T 16,
  W 46 (N 70368812126317 2 [(L 2,2),(L 3,2),(L 11,2),(L 59951,1),(N 269461 2 [(L 2,2),(L 3,3),(L 5,1),(L 499,1)],1)]),
  T 14,
  T 3,
  T 8,
  T 2,
  T 3,
  T 20,
  T 25,
  T 6,
  T 2,
  T 4,
  T 4,
  T 6,
  T 6,
  T 4,
  T 9,
  T 10,
  W 50 (N 1125899974942909 6 [(L 2,2),(L 3,1),(L 11,1),(L 137,1),(N 62259454487 5 [(L 2,1),(L 19,1),(N 1638406697 3 [(L 2,3),(L 89,1),(L 929,1),(L 2477,1)],1)],1)]),
  T 3,
  T 12,
  T 5,
  W 50 (N 1125899974989599 17 [(L 2,1),(L 283,1),(L 331,1),(N 6009735863 5 [(L 2,1),(L 13,1),(L 1249,1),(N 185063 5 [(L 2,1),(L 17,1),(L 5443,1)],1)],1)]),
  T 11,
  T 21,
  T 2,
  T 19,
  T 24,
  T 1,
  T 1,
  T 10,
  T 3,
  T 12,
  T 10,
  T 22,
  W 32 (N 4363476661 2 [(L 2,2),(L 3,2),(L 5,1),(L 41,1),(L 313,1),(L 1889,1)]),
  T 5,
  T 1,
  T 18,
  T 8,
  T 4,
  T 26,
  T 10,
  T 7]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def rs11746 : List Row := [
  T 8,
  T 21,
  T 7,
  T 11,
  T 12,
  T 14,
  T 22,
  T 8,
  T 13,
  W 66 (N 73786976294906528669 2 [(L 2,2),(L 7,1),(N 455761 13 [(L 2,4),(L 3,3),(L 5,1),(L 211,1)],1),(N 5782085683921 19 [(L 2,4),(L 3,2),(L 5,1),(L 7,1),(L 13,1),(N 88249171 2 [(L 2,1),(L 3,1),(L 5,1),(L 827,1),(L 3557,1)],1)],1)]),
  T 3,
  T 8,
  W 32 (N 4363722697 5 [(L 2,3),(L 3,1),(L 227,1),(N 800977 5 [(L 2,4),(L 3,1),(L 11,1),(L 37,1),(L 41,1)],1)]),
  T 5,
  T 10,
  W 31 (N 2216285963 2 [(L 2,1),(L 11,1),(L 43,1),(N 2342797 11 [(L 2,2),(L 3,1),(L 101,1),(L 1933,1)],1)]),
  T 16,
  T 14,
  T 19,
  T 15,
  T 13,
  T 2,
  T 3,
  T 15,
  T 5,
  T 5,
  T 2,
  T 12,
  T 8,
  T 6,
  T 7,
  T 3,
  T 8,
  T 1,
  W 35 (N 34428716753 3 [(L 2,4),(N 2151794797 2 [(L 2,2),(L 3,1),(L 47,1),(L 797,1),(L 4787,1)],1)]),
  T 15,
  T 13,
  T 18,
  T 15,
  T 4,
  T 12,
  T 10,
  T 7,
  T 3,
  T 8,
  T 17,
  T 10,
  T 12]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def rs11794 : List Row := [
  W 29 (N 606084407 5 [(L 2,1),(N 303042203 2 [(L 2,1),(L 151,1),(L 281,1),(L 3571,1)],1)]),
  T 21,
  T 2,
  T 4,
  T 9,
  T 10,
  .except,
  T 4,
  T 1,
  T 14,
  T 3,
  T 3,
  T 13,
  T 10,
  T 7,
  T 7,
  T 8,
  T 1,
  T 10,
  T 3,
  T 1,
  T 18,
  T 3,
  T 7,
  W 28 (N 337943401 7 [(L 2,3),(L 3,1),(L 5,2),(L 31,1),(L 18169,1)]),
  T 2,
  T 27,
  T 7,
  T 9,
  W 34 (N 17249365339 2 [(L 2,1),(L 3,1),(L 23,1),(L 67,1),(N 1865603 2 [(L 2,1),(N 932801 3 [(L 2,6),(L 5,2),(L 11,1),(L 53,1)],1)],1)]),
  W 30 (N 1143296939 2 [(L 2,1),(L 7,1),(N 81664067 5 [(L 2,1),(L 11,1),(L 599,1),(L 6197,1)],1)]),
  T 11,
  T 12,
  T 10,
  W 46 (N 70368813591317 2 [(L 2,2),(L 19,1),(L 5717,1),(N 161956523 6 [(L 2,1),(L 7,1),(L 13,1),(N 889871 11 [(L 2,1),(L 5,1),(L 23,1),(L 53,1),(L 73,1)],1)],1)]),
  T 8,
  T 1,
  T 26,
  T 10,
  T 4,
  T 8,
  T 10,
  T 19,
  T 8,
  T 8,
  T 22,
  T 6,
  T 7]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def rs11842 : List Row := [
  T 16,
  W 237 (N 220855883097298041197912187592864814478435487109452369765200775228932893 2 [(L 2,2),(L 7,1),(L 41,1),(N 144028337 3 [(L 2,4),(N 9001771 3 [(L 2,1),(L 3,1),(L 5,1),(L 61,1),(L 4919,1)],1)],1),(N 503881117 2 [(L 2,2),(L 3,1),(L 139,1),(L 269,1),(L 1123,1)],1),(N 679238173 2 [(L 2,2),(L 3,2),(L 47,1),(L 61,1),(L 6581,1)],1),(N 3902734158023071138097689419436646656247137 5 [(L 2,5),(L 3,2),(L 11,1),(L 7283,1),(L 8501,1),(N 19897727113835781555259595453719 11 [(L 2,1),(L 3,1),(L 11,1),(L 43,1),(N 1335199 3 [(L 2,1),(L 3,1),(N 222533 2 [(L 2,2),(L 55633,1)],1)],1),(N 226689083 2 [(L 2,1),(L 41,1),(L 197,1),(L 14033,1)],1),(N 23164049017133 2 [(L 2,2),(L 12269,1),(N 472003607 5 [(L 2,1),(L 17,1),(N 13882459 3 [(L 2,1),(L 3,1),(L 109,1),(L 21227,1)],1)],1)],1)],1)],1)]),
  T 3,
  T 4,
  T 16,
  W 33 (N 8659725797 2 [(L 2,2),(L 43,1),(L 277,1),(N 181759 6 [(L 2,1),(L 3,1),(L 30293,1)],1)]),
  W 47 (N 140737557993029 2 [(L 2,2),(L 3331,1),(L 26981,1),(N 391487 5 [(L 2,1),(N 195743 5 [(L 2,1),(N 97871 7 [(L 2,1),(L 5,1),(L 9787,1)],1)],1)],1)]),
  T 3,
  T 21,
  T 1,
  T 23,
  T 7,
  T 13,
  T 17,
  T 6,
  T 20,
  T 8,
  T 9,
  T 7,
  T 4,
  T 8,
  T 5,
  T 10,
  T 8,
  T 1,
  T 9,
  T 15,
  T 8,
  T 4,
  T 6,
  W 55 (N 36028797088790621 2 [(L 2,2),(L 5,1),(N 62916367 13 [(L 2,1),(L 3,1),(L 71,1),(L 113,1),(L 1307,1)],1),(N 28632293 2 [(L 2,2),(L 13,1),(N 550621 6 [(L 2,2),(L 3,2),(L 5,1),(L 7,1),(L 19,1),(L 23,1)],1)],1)]),
  T 4,
  T 8,
  T 10,
  T 26,
  W 36 (N 68789587297 5 [(L 2,5),(L 3,1),(L 569,1),(N 1259329 23 [(L 2,6),(L 3,1),(L 7,1),(L 937,1)],1)]),
  T 12,
  T 9,
  T 18,
  T 12,
  T 24,
  T 13,
  T 7,
  T 12,
  T 4,
  W 29 (N 607182923 2 [(L 2,1),(L 383,1),(N 792667 2 [(L 2,1),(L 3,5),(L 7,1),(L 233,1)],1)]),
  W 39 (N 549826019213 2 [(L 2,2),(L 79,1),(N 1739955757 6 [(L 2,2),(L 3,1),(L 7,1),(L 11,1),(L 191,1),(L 9859,1)],1)]),
  T 12]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def rs11890 : List Row := [
  T 1,
  T 5,
  W 75 (N 37778931862957231536221 3 [(L 2,2),(L 5,1),(N 1888946593147861576811 6 [(L 2,1),(L 5,1),(L 13,1),(L 8941,1),(N 1625137949762857 5 [(L 2,3),(L 3,2),(L 37,1),(L 67,1),(N 9105026387 2 [(L 2,1),(L 7517,1),(N 605629 2 [(L 2,2),(L 3,2),(L 16823,1)],1)],1)],1)],1)]),
  T 24,
  W 40 (N 1099581892361 6 [(L 2,3),(L 5,1),(L 7,1),(L 337,1),(L 467,1),(L 24953,1)]),
  T 9,
  W 31 (N 2217878693 2 [(L 2,2),(N 554469673 10 [(L 2,3),(L 3,1),(L 71,2),(L 4583,1)],1)]),
  T 3,
  T 16,
  T 1,
  W 46 (N 70368814442249 3 [(L 2,3),(L 7,1),(N 1256585972183 5 [(L 2,1),(L 43717,1),(N 14371823 5 [(L 2,1),(N 7185911 17 [(L 2,1),(L 5,1),(L 29,1),(L 71,1),(L 349,1)],1)],1)],1)]),
  T 8,
  T 12,
  W 54 (N 18014398579687309 10 [(L 2,2),(L 3,1),(L 29,1),(L 2437,1),(N 21241490833 5 [(L 2,4),(L 3,2),(L 173,1),(N 852661 11 [(L 2,2),(L 3,3),(L 5,1),(L 1579,1)],1)],1)]),
  W 31 (N 2217973649 3 [(L 2,4),(L 11,1),(N 12602123 2 [(L 2,1),(L 13,1),(L 149,1),(L 3253,1)],1)]),
  T 19,
  T 12,
  T 22,
  T 26,
  T 15,
  T 1,
  T 5,
  T 3,
  T 7,
  T 1,
  T 9,
  T 19,
  T 4,
  T 5,
  T 2,
  T 6,
  T 3,
  T 8,
  T 18,
  T 2,
  T 4,
  T 1,
  W 70 (N 1180591620717481603577 3 [(L 2,3),(L 11,1),(L 71,1),(N 105517 2 [(L 2,2),(L 3,3),(L 977,1)],1),(N 1790755280711 11 [(L 2,1),(L 5,1),(L 11,1),(L 21319,1),(N 763619 2 [(L 2,1),(L 191,1),(L 1999,1)],1)],1)]),
  T 7,
  T 8,
  T 9,
  T 25,
  T 10,
  T 3,
  T 1,
  T 1,
  T 2,
  T 12]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def rs11938 : List Row := [
  W 65 (N 36893488147489593233 3 [(L 2,4),(L 31,1),(L 103,1),(L 181,1),(L 887,1),(N 4498094987 2 [(L 2,1),(L 7,1),(L 11,1),(N 29208409 7 [(L 2,3),(L 3,1),(N 1217017 10 [(L 2,3),(L 3,2),(L 16903,1)],1)],1)],1)]),
  T 22,
  T 7,
  T 7,
  T 8,
  T 25,
  T 2,
  W 35 (N 34430668373 2 [(L 2,2),(L 1301,1),(L 2347,1),(L 2819,1)]),
  T 16,
  T 1,
  T 6,
  T 4,
  T 5,
  T 17,
  T 15,
  T 8,
  T 5,
  T 25,
  T 6,
  T 16,
  T 4,
  T 1,
  T 3,
  T 27,
  T 4,
  W 74 (N 18889465931478651534889 7 [(L 2,3),(L 3,1),(N 170627 2 [(L 2,1),(N 85313 3 [(L 2,6),(L 31,1),(L 43,1)],1)],1),(N 4612758124319581 6 [(L 2,2),(L 3,1),(L 5,1),(L 47,1),(N 675179 2 [(L 2,1),(L 7,1),(L 29,1),(L 1663,1)],1),(N 2422661 2 [(L 2,2),(L 5,1),(L 29,1),(L 4177,1)],1)],1)]),
  T 7,
  T 8,
  T 5,
  T 21,
  T 6,
  T 8,
  T 8,
  T 17,
  T 2,
  T 27,
  T 8,
  T 6,
  T 6,
  T 19,
  T 4,
  T 13,
  W 35 (N 34431085853 2 [(L 2,2),(L 647,1),(N 13304129 3 [(L 2,6),(N 207877 6 [(L 2,2),(L 3,1),(L 17,1),(L 1019,1)],1)],1)]),
  T 11,
  T 1,
  T 5,
  T 2,
  T 19]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def rs11986 : List Row := [
  T 13,
  T 18,
  T 18,
  T 24,
  W 28 (N 339986159 7 [(L 2,1),(L 409,1),(N 415631 13 [(L 2,1),(L 5,1),(L 89,1),(L 467,1)],1)]),
  T 2,
  T 19,
  T 15,
  T 1,
  T 18,
  T 11,
  T 7,
  T 13,
  T 2,
  T 10,
  T 19,
  T 17,
  T 14,
  T 14,
  T 3,
  T 25,
  W 73 (N 9444732965739361643537 3 [(L 2,4),(N 339649 11 [(L 2,6),(L 3,1),(L 29,1),(L 61,1)],1),(N 1737958334512129 13 [(L 2,10),(L 3,1),(L 19,1),(L 5821,1),(N 5115251 2 [(L 2,1),(L 5,3),(L 7,1),(L 37,1),(L 79,1)],1)],1)]),
  T 11,
  T 7,
  T 1,
  T 21,
  T 7,
  T 23,
  T 12,
  W 49 (N 562950025019873 3 [(L 2,5),(L 7,1),(L 61,1),(N 41199504173 2 [(L 2,2),(L 43,1),(N 239532001 13 [(L 2,5),(L 3,1),(L 5,3),(L 19961,1)],1)],1)]),
  T 26,
  T 11,
  T 25,
  T 13,
  T 15,
  T 3,
  T 24,
  W 38 (N 274949733049 19 [(L 2,3),(L 3,1),(L 1601,1),(N 7155677 2 [(L 2,2),(L 11,1),(N 162629 2 [(L 2,2),(L 109,1),(L 373,1)],1)],1)]),
  T 14,
  T 7,
  W 32 (N 4366901311 3 [(L 2,1),(L 3,1),(L 5,1),(L 347,1),(N 419491 19 [(L 2,1),(L 3,2),(L 5,1),(L 59,1),(L 79,1)],1)]),
  T 1,
  W 34 (N 17251803199 3 [(L 2,1),(L 3,3),(L 7,1),(L 19,1),(N 2402089 11 [(L 2,3),(L 3,1),(L 13,1),(L 7699,1)],1)]),
  T 4,
  T 1,
  T 13,
  T 27,
  T 3]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def rs12034 : List Row := [
  T 1,
  T 17,
  T 2,
  T 11,
  T 5,
  W 30 (N 1145855869 2 [(L 2,2),(L 3,1),(L 3407,1),(L 28027,1)]),
  T 6,
  T 3,
  T 8,
  T 26,
  T 10,
  T 12,
  T 16,
  T 2,
  T 15,
  T 4,
  W 44 (N 17592258122437 2 [(L 2,2),(L 3,1),(L 23,1),(N 63740065661 2 [(L 2,2),(L 5,1),(L 1093,1),(N 2915831 14 [(L 2,1),(L 5,1),(L 43,1),(L 6781,1)],1)],1)]),
  W 34 (N 17252079337 5 [(L 2,3),(L 3,2),(L 97,1),(N 2470229 2 [(L 2,2),(L 19,1),(L 32503,1)],1)]),
  T 2,
  T 12,
  T 1,
  T 18,
  T 2,
  T 15,
  T 24,
  T 14,
  T 6,
  T 4,
  T 17,
  T 9,
  T 11,
  T 4,
  W 28 (N 340898197 2 [(L 2,2),(L 3,1),(L 31,1),(L 137,1),(L 6689,1)]),
  T 13,
  T 3,
  T 3,
  T 25,
  T 2,
  T 22,
  T 12,
  T 5,
  T 6,
  T 6,
  T 11,
  T 16,
  T 22,
  T 3,
  W 28 (N 341078887 3 [(L 2,1),(L 3,2),(N 18948827 5 [(L 2,1),(L 13,1),(L 23,1),(L 31687,1)],1)])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def rs12082 : List Row := [
  T 4,
  T 9,
  T 3,
  T 11,
  T 8,
  T 2,
  W 151 (N 2854495385411919762116571938898990272836745201 3 [(L 2,4),(L 5,2),(N 7136238463529799405291429847247475682091863 3 [(L 2,1),(L 3,1),(L 11,1),(L 53,1),(N 128521762741 6 [(L 2,2),(L 3,2),(L 5,1),(L 7,1),(L 41,2),(L 60679,1)],1),(N 15873506541572686282168626659 2 [(L 2,1),(L 937,1),(L 1559,1),(N 69233 3 [(L 2,4),(L 4327,1)],1),(N 355441 19 [(L 2,4),(L 3,1),(L 5,1),(L 1481,1)],1),(N 220788526271 11 [(L 2,1),(L 5,1),(L 13,1),(L 43,1),(N 39497053 2 [(L 2,2),(L 3,1),(L 7,1),(L 17,2),(L 1627,1)],1)],1)],1)],1)]),
  T 11,
  T 1,
  T 22,
  T 3,
  T 4,
  T 4,
  T 17,
  T 2,
  T 4,
  T 8,
  T 9,
  T 18,
  T 4,
  T 1,
  T 13,
  T 2,
  T 7,
  T 13,
  T 10,
  T 6,
  W 52 (N 4503599700062149 2 [(L 2,2),(L 3,2),(L 7,2),(L 9631,1),(L 9833,1),(L 26959,1)]),
  T 8,
  T 2,
  T 19,
  T 16,
  T 4,
  T 26,
  W 39 (N 549828746891 2 [(L 2,1),(L 5,1),(L 31,1),(L 227,1),(N 7813397 2 [(L 2,2),(N 1953349 2 [(L 2,2),(L 3,1),(N 162779 6 [(L 2,1),(L 7,2),(L 11,1),(L 151,1)],1)],1)],1)]),
  T 24,
  T 5,
  T 2,
  T 19,
  T 7,
  T 21,
  T 13,
  T 19,
  T 3,
  T 16,
  T 2,
  T 3,
  T 7]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def rs12130 : List Row := [
  W 37 (N 137512079843 2 [(L 2,1),(L 3041,1),(N 22609681 7 [(L 2,4),(L 3,1),(L 5,1),(N 94207 6 [(L 2,1),(L 3,1),(L 7,1),(L 2243,1)],1)],1)]),
  T 6,
  T 15,
  T 8,
  T 24,
  T 10,
  T 7,
  T 15,
  T 8,
  T 10,
  T 11,
  T 16,
  T 1,
  W 33 (N 8663266697 3 [(L 2,3),(L 7,1),(L 31,1),(L 67,1),(L 211,1),(L 353,1)]),
  T 7,
  T 12,
  T 21,
  T 1,
  T 11,
  T 27,
  T 12,
  T 13,
  T 2,
  T 3,
  T 12,
  T 5,
  T 6,
  T 16,
  T 4,
  T 1,
  W 31 (N 2221046033 3 [(L 2,4),(L 59,1),(N 2352803 2 [(L 2,1),(L 59,1),(L 127,1),(L 157,1)],1)]),
  T 15,
  T 1,
  T 6,
  T 2,
  T 4,
  T 12,
  T 17,
  T 18,
  W 28 (N 342143467 3 [(L 2,1),(L 3,1),(L 7,1),(L 31,1),(N 262783 3 [(L 2,1),(L 3,2),(L 13,1),(L 1123,1)],1)]),
  T 8,
  T 2,
  W 55 (N 36028797092380871 7 [(L 2,1),(L 5,1),(L 3469,1),(N 1038593170723 2 [(L 2,1),(L 3,1),(L 23,1),(N 7526037469 2 [(L 2,2),(L 3,1),(L 36217,1),(L 17317,1)],1)],1)]),
  T 8,
  T 16,
  W 65 (N 36893488147492435337 3 [(L 2,3),(L 101,1),(N 45660257608282717 2 [(L 2,2),(L 3,1),(L 7,1),(L 97,1),(N 14074783 5 [(L 2,1),(L 3,1),(L 19,1),(L 331,1),(L 373,1)],1),(N 398149 6 [(L 2,2),(L 3,1),(L 33179,1)],1)],1)]),
  T 2,
  T 24]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def rs12178 : List Row := [
  T 4,
  T 5,
  W 51 (N 2251799887247633 3 [(L 2,4),(L 397,1),(L 2087,1),(N 169862243 2 [(L 2,1),(L 11,1),(L 19,1),(L 251,1),(L 1619,1)],1)]),
  T 8,
  W 29 (N 610724693 2 [(L 2,2),(L 3163,1),(L 48271,1)]),
  T 13,
  T 10,
  T 3,
  T 4,
  T 1,
  W 34 (N 17253735119 11 [(L 2,1),(L 19,1),(L 1483,1),(N 306167 5 [(L 2,1),(L 7,1),(L 19,1),(L 1151,1)],1)]),
  T 15,
  T 5,
  T 6,
  T 2,
  T 8,
  T 9,
  T 9,
  T 11,
  T 3,
  T 4,
  T 25,
  W 51 (N 2251799887490423 5 [(L 2,1),(L 2377,1),(N 320377 5 [(L 2,3),(L 3,1),(L 7,1),(L 1907,1)],1),(N 1478459 2 [(L 2,1),(L 173,1),(L 4273,1)],1)]),
  T 4,
  T 13,
  W 65 (N 36893488147492774823 5 [(L 2,1),(L 523,1),(N 5239931 2 [(L 2,1),(L 5,1),(L 31,1),(L 16903,1)],1),(N 6731199547 2 [(L 2,1),(L 3,1),(L 23087,1),(L 48593,1)],1)]),
  T 19,
  W 31 (N 2221592873 3 [(L 2,3),(L 41,1),(N 6773149 2 [(L 2,2),(L 3,2),(N 188143 3 [(L 2,1),(L 3,1),(L 31357,1)],1)],1)]),
  T 12,
  T 9,
  W 34 (N 17253978409 7 [(L 2,3),(L 3,2),(L 59,1),(N 4061671 12 [(L 2,1),(L 3,1),(L 5,1),(N 135389 2 [(L 2,2),(L 11,1),(L 17,1),(L 181,1)],1)],1)]),
  T 15,
  T 16,
  T 13,
  T 3,
  T 12,
  T 4,
  W 161 (N 2923003274661805836407369665432566039311937741437 2 [(L 2,2),(N 35997914747 2 [(L 2,1),(N 17998957373 3 [(L 2,2),(L 11,1),(L 23,1),(L 43,2),(L 9619,1)],1)],1),(N 507829554786940597 2 [(L 2,2),(L 3,3),(L 7,2),(L 50839,1),(N 1887561617 3 [(L 2,4),(L 193,1),(N 611257 7 [(L 2,3),(L 3,1),(L 25469,1)],1)],1)],1),(N 39973667346534664601 3 [(L 2,3),(L 5,2),(L 11,1),(L 13,1),(N 1397680676452261 2 [(L 2,2),(L 3,2),(L 5,1),(L 577,1),(L 7333,1),(N 1835177 5 [(L 2,3),(L 7,1),(L 32771,1)],1)],1)],1)]),
  T 3,
  T 8,
  T 17,
  T 1,
  T 11,
  T 8,
  T 1,
  T 5,
  T 11,
  T 3]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def rs12226 : List Row := [
  T 16,
  T 2,
  T 27,
  T 19,
  T 8,
  W 62 (N 4611686018501436269 2 [(L 2,2),(L 107,1),(L 1759,1),(N 68245201 7 [(L 2,4),(L 3,3),(L 5,2),(L 71,1),(L 89,1)],1),(N 89759 13 [(L 2,1),(L 44879,1)],1)]),
  T 22,
  T 8,
  T 25,
  T 26,
  T 6,
  T 7,
  T 17,
  T 5,
  T 3,
  T 7,
  T 8,
  T 6,
  W 82 (N 4835703278458516772787907 3 [(L 2,1),(L 3,1),(L 7,1),(L 19,1),(L 29,1),(N 208957880842559708443 3 [(L 2,1),(L 3,1),(L 11,1),(N 1266043 3 [(L 2,1),(L 3,1),(N 211007 5 [(L 2,1),(N 105503 10 [(L 2,1),(L 17,1),(L 29,1),(L 107,1)],1)],1)],1),(N 2500727461559 13 [(L 2,1),(N 76463 5 [(L 2,1),(L 38231,1)],1),(N 16352533 6 [(L 2,2),(L 3,2),(L 7,1),(L 64891,1)],1)],1)],1)]),
  T 11,
  W 28 (N 343081327 3 [(L 2,1),(L 3,1),(L 7,1),(N 8168603 2 [(L 2,1),(L 13,1),(L 17,1),(L 18481,1)],1)]),
  T 17,
  T 11,
  T 4,
  T 1,
  T 6,
  T 3,
  T 23,
  W 32 (N 4369662049 23 [(L 2,5),(L 3,1),(L 17,1),(L 193,1),(L 13873,1)]),
  T 1,
  T 7,
  T 3,
  W 92 (N 4951760157141521099670508757 2 [(L 2,2),(L 43,1),(N 28789303239194890114363423 3 [(L 2,1),(L 3,1),(L 29,1),(L 1489,1),(L 14551,1),(N 283793 3 [(L 2,4),(L 17737,1)],1),(N 26908698239 11 [(L 2,1),(N 13454349119 7 [(L 2,1),(L 7,1),(L 89,1),(N 10798033 10 [(L 2,4),(L 3,1),(L 7,2),(L 4591,1)],1)],1)],1)],1)]),
  T 2,
  T 23,
  T 8,
  T 12,
  T 14,
  T 3,
  T 7,
  T 4,
  T 2,
  T 11,
  T 12,
  W 40 (N 1099586420341 2 [(L 2,2),(L 3,1),(L 5,1),(L 269,1),(N 68128031 11 [(L 2,1),(L 5,1),(N 6812803 2 [(L 2,1),(L 3,3),(L 79,1),(L 1597,1)],1)],1)]),
  T 1,
  T 3,
  T 12]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def rs12274 : List Row := [
  T 1,
  T 6,
  T 14,
  T 4,
  T 4,
  T 2,
  T 11,
  T 11,
  T 8,
  T 5,
  T 15,
  T 8,
  T 4,
  W 33 (N 8665020977 3 [(L 2,4),(N 541563811 3 [(L 2,1),(L 3,1),(L 5,1),(N 18052127 5 [(L 2,1),(N 9026063 5 [(L 2,1),(N 4513031 17 [(L 2,1),(L 5,1),(N 451303 3 [(L 2,1),(L 3,1),(N 75217 5 [(L 2,4),(L 3,1),(L 1567,1)],1)],1)],1)],1)],1)],1)]),
  T 6,
  T 24,
  T 4,
  T 14,
  T 2,
  T 8,
  T 13,
  T 10,
  T 6,
  T 12,
  T 12,
  T 9,
  T 3,
  T 4,
  W 32 (N 4370249881 17 [(L 2,3),(L 3,2),(L 5,1),(L 47,1),(L 173,1),(L 1493,1)]),
  W 33 (N 8665217177 3 [(L 2,3),(L 7,1),(L 11,1),(L 131,1),(L 167,1),(L 643,1)]),
  W 127 (N 170141183460469231731687303715958251481 3 [(L 2,3),(L 5,1),(L 29,1),(N 70373 2 [(L 2,2),(L 73,1),(L 241,1)],1),(N 2084228809595240922283665116911 3 [(L 2,1),(L 3,1),(L 5,1),(L 17,1),(N 4086723156069099847615029641 3 [(L 2,3),(L 5,1),(L 8431,1),(N 12118144811022120293011 12 [(L 2,1),(L 3,2),(L 5,1),(L 7,1),(L 9007,1),(N 2135577938679461 2 [(L 2,2),(L 5,1),(L 11,1),(L 41,1),(L 167,1),(L 3137,1),(N 451937 3 [(L 2,5),(L 29,1),(L 487,1)],1)],1)],1)],1)],1)]),
  W 36 (N 68794747051 3 [(L 2,1),(L 3,1),(L 5,2),(L 17923,1),(L 25589,1)]),
  T 16,
  T 2,
  T 11,
  T 12,
  T 5,
  T 21,
  T 18,
  T 7,
  W 40 (N 1099586959451 2 [(L 2,1),(L 5,2),(L 7,1),(L 17,1),(L 139,1),(N 1329529 13 [(L 2,3),(L 3,1),(L 31,1),(L 1787,1)],1)]),
  T 18,
  T 2,
  T 3,
  T 13,
  W 29 (N 612399107 2 [(L 2,1),(L 11,1),(N 27836323 2 [(L 2,1),(L 3,1),(N 4639387 2 [(L 2,1),(L 3,1),(N 773231 7 [(L 2,1),(L 5,1),(N 77323 2 [(L 2,1),(L 3,1),(L 7,2),(L 263,1)],1)],1)],1)],1)]),
  T 15,
  T 4]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def rs12322 : List Row := [
  T 8,
  T 6,
  T 22,
  T 19,
  T 4,
  T 1,
  T 19,
  T 3,
  T 1,
  T 13,
  T 2,
  T 8,
  T 4,
  T 5,
  T 19,
  T 11,
  T 16,
  W 230 (N 1725436586697640946858688965569256363112777243042596638790631129269819 2 [(L 2,1),(N 472411 10 [(L 2,1),(L 3,2),(L 5,1),(L 29,1),(L 181,1)],1),(N 1826202805076131744242501725795182968974872772906004134948838119 17 [(L 2,1),(L 31,1),(N 112303 3 [(L 2,1),(L 3,2),(L 17,1),(L 367,1)],1),(N 199417 10 [(L 2,3),(L 3,1),(L 7,1),(L 1187,1)],1),(N 1315236278463296986167537129997247619822261298135739 2 [(L 2,1),(L 7,1),(L 29,1),(N 31850869 2 [(L 2,2),(L 3,1),(L 7,1),(N 379177 10 [(L 2,3),(L 3,1),(L 7,1),(L 37,1),(L 61,1)],1)],1),(N 433157402549 2 [(L 2,2),(L 13,1),(L 257,1),(L 2963,1),(L 10939,1)],1),(N 234806826745708129643894756783 7 [(L 2,1),(L 7,1),(N 438885578759 11 [(L 2,1),(L 11,1),(N 19949344489 11 [(L 2,3),(L 3,2),(N 277074229 7 [(L 2,2),(L 3,1),(L 17,1),(L 41,1),(L 157,1),(L 211,1)],1)],1)],1),(N 38214780817238407 3 [(L 2,1),(L 3,2),(L 5077,1),(N 418168875071 17 [(L 2,1),(L 5,1),(L 491,1),(N 85166777 3 [(L 2,3),(L 97,1),(N 109751 11 [(L 2,1),(L 5,3),(L 439,1)],1)],1)],1)],1)],1)],1)],1)]),
  T 7,
  T 11,
  T 24,
  W 49 (N 562950028998677 2 [(L 2,2),(L 11,1),(L 31,1),(N 412719962609 3 [(L 2,4),(L 37,1),(L 22123,1),(L 31513,1)],1)]),
  T 2,
  T 16,
  T 1,
  T 21,
  T 27,
  T 24,
  T 4,
  W 74 (N 18889465931478656223287 5 [(L 2,1),(N 9444732965739328111643 2 [(L 2,1),(N 4722366482869664055821 2 [(L 2,2),(L 5,1),(N 2490473 3 [(L 2,3),(L 193,1),(L 1613,1)],1),(N 94808626370767 3 [(L 2,1),(L 3,2),(L 7,2),(L 11,1),(L 37,1),(L 521,1),(N 506929 7 [(L 2,4),(L 3,1),(L 59,1),(L 179,1)],1)],1)],1)],1)]),
  W 47 (N 140737564067993 3 [(L 2,3),(L 83,1),(L 8053,1),(L 6359,1),(L 4139,1)]),
  T 12,
  T 9,
  T 1,
  T 15,
  T 3,
  T 12,
  T 9,
  T 6,
  T 8,
  T 16,
  T 26,
  T 10,
  T 23,
  T 1,
  T 1,
  T 14,
  W 31 (N 2223602939 2 [(L 2,1),(L 41,1),(L 409,1),(N 66301 22 [(L 2,2),(L 3,1),(L 5,2),(L 13,1),(L 17,1)],1)])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def rs12370 : List Row := [
  T 24,
  T 17,
  T 2,
  T 4,
  T 24,
  T 9,
  T 6,
  T 23,
  T 16,
  T 1,
  T 18,
  T 7,
  T 12,
  W 29 (N 613187747 2 [(L 2,1),(L 149,1),(L 151,1),(L 13627,1)]),
  T 7,
  T 8,
  W 32 (N 4371284131 3 [(L 2,1),(L 3,1),(L 5,1),(L 881,1),(N 165391 3 [(L 2,1),(L 3,1),(L 5,1),(L 37,1),(L 149,1)],1)]),
  T 21,
  T 18,
  T 15,
  T 1,
  T 14,
  T 2,
  T 7,
  T 8,
  T 5,
  T 7,
  W 43 (N 8796169339043 2 [(L 2,1),(L 17,1),(N 259949 2 [(L 2,2),(L 13,1),(L 4999,1)],1),(N 995237 2 [(L 2,2),(L 11,1),(L 22619,1)],1)]),
  W 68 (N 295147905179428846471 3 [(L 2,1),(L 3,1),(L 5,1),(L 137,1),(N 1896677 2 [(L 2,2),(N 474169 7 [(L 2,3),(L 3,1),(L 23,1),(L 859,1)],1)],1),(N 37862083201 11 [(L 2,7),(L 3,1),(L 5,2),(N 3943967 10 [(L 2,1),(L 13,1),(L 17,1),(L 8923,1)],1)],1)]),
  T 2,
  T 6,
  T 3,
  T 13,
  T 26,
  T 2,
  T 15,
  T 1,
  T 10,
  T 6,
  T 12,
  T 5,
  T 22,
  T 7,
  T 8,
  .except,
  T 1,
  T 3,
  T 8]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def rs12418 : List Row := [
  T 25,
  T 2,
  T 15,
  T 4,
  T 9,
  T 14,
  T 7,
  T 3,
  T 13,
  T 13,
  W 74 (N 18889465931478657171619 3 [(L 2,1),(L 3,1),(L 13,1),(L 151,1),(L 31907,1),(N 50264591433083 2 [(L 2,1),(L 13,1),(L 31337,1),(N 61692361 17 [(L 2,3),(L 3,1),(L 5,1),(N 514103 5 [(L 2,1),(L 19,1),(L 83,1),(L 163,1)],1)],1)],1)]),
  T 3,
  T 12,
  T 5,
  T 2,
  T 4,
  T 4,
  T 9,
  T 7,
  T 15,
  T 25,
  T 2,
  T 6,
  T 7,
  T 13,
  T 17,
  T 7,
  T 8,
  T 12,
  T 13,
  W 83 (N 9671406556917033474102203 2 [(L 2,1),(L 62627,1),(N 77214352890263252863 5 [(L 2,1),(L 3,1),(L 11,1),(L 499,1),(L 1097,1),(N 2137208670269 2 [(L 2,2),(L 7,1),(L 509,1),(N 149958509 2 [(L 2,2),(L 7,1),(L 97,1),(L 55213,1)],1)],1)],1)]),
  T 11,
  T 4,
  T 1,
  T 27,
  T 8,
  T 8,
  W 38 (N 274955004097 5 [(L 2,6),(L 3,1),(N 1432057313 3 [(L 2,5),(L 7,1),(L 811,1),(L 7883,1)],1)]),
  T 3,
  T 11,
  T 4,
  T 1,
  T 11,
  T 3,
  T 1,
  T 5,
  T 3,
  T 3]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def rs12466 : List Row := [
  T 13,
  T 2,
  T 6,
  T 4,
  T 12,
  T 1,
  T 11,
  T 16,
  T 1,
  T 6,
  T 11,
  T 4,
  T 5,
  W 65 (N 36893488147496163137 3 [(L 2,6),(N 6046211 6 [(L 2,1),(L 5,1),(L 29,1),(L 20849,1)],1),(N 95342480159 11 [(L 2,1),(L 61,1),(L 89,1),(N 8780851 2 [(L 2,1),(L 3,2),(L 5,2),(L 13,1),(L 19,1),(L 79,1)],1)],1)]),
  T 6,
  T 8,
  T 4,
  T 13,
  T 19,
  T 24,
  T 1,
  T 18,
  T 11,
  T 7,
  T 25,
  W 33 (N 8667541703 5 [(L 2,1),(N 4333770851 2 [(L 2,1),(L 5,2),(L 97,1),(L 223,1),(L 4007,1)],1)]),
  T 3,
  T 12,
  T 4,
  T 6,
  T 6,
  T 12,
  T 4,
  W 49 (N 562950030928787 2 [(L 2,1),(L 37,1),(L 103,1),(L 379,1),(N 194877497 3 [(L 2,3),(L 11,1),(N 2214517 2 [(L 2,2),(L 3,1),(L 31,1),(L 5953,1)],1)],1)]),
  T 3,
  T 12,
  T 8,
  T 18,
  T 2,
  T 16,
  T 4,
  T 13,
  T 26,
  T 16,
  T 8,
  W 46 (N 70368821872009 7 [(L 2,3),(L 3,1),(L 11,1),(N 367603 2 [(L 2,1),(L 3,1),(L 197,1),(L 311,1)],1),(N 725099 2 [(L 2,1),(L 11,1),(L 23,1),(L 1433,1)],1)]),
  T 11,
  T 7]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def rs12514 : List Row := [
  T 1,
  T 5,
  T 2,
  T 7,
  T 16,
  T 9,
  W 31 (N 2225477453 3 [(L 2,2),(L 11,1),(N 50579033 3 [(L 2,3),(L 7,1),(N 903197 2 [(L 2,2),(L 7,1),(L 32257,1)],1)],1)]),
  T 3,
  T 9,
  T 14,
  W 50 (N 1125899984649199 7 [(L 2,1),(L 3,1),(L 11,1),(L 1907,1),(N 157733 2 [(L 2,2),(L 47,1),(L 839,1)],1),(L 56713,1)]),
  T 3,
  T 5,
  W 38 (N 274955900749 2 [(L 2,2),(L 3,1),(N 22912991729 3 [(L 2,4),(L 11,2),(L 59,1),(N 200597 2 [(L 2,2),(L 11,1),(L 47,1),(L 97,1)],1)],1)]),
  T 7,
  T 20,
  T 21,
  T 1,
  T 2,
  T 3,
  T 8,
  W 86 (N 77371252455336267258690289 7 [(L 2,4),(L 3,1),(L 11,2),(L 13,1),(L 659,1),(L 11161,1),(N 747839 7 [(L 2,1),(L 7,2),(L 13,1),(L 587,1)],1),(N 186300077 2 [(L 2,2),(L 17,1),(N 2739707 2 [(L 2,1),(N 1369853 2 [(L 2,2),(L 11,1),(L 163,1),(L 191,1)],1)],1)],1)]),
  T 22,
  T 8,
  T 8,
  W 29 (N 615127217 5 [(L 2,4),(L 11,2),(N 317731 2 [(L 2,1),(L 3,1),(L 5,1),(L 7,1),(L 17,1),(L 89,1)],1)]),
  T 10,
  W 60 (N 1152921504684740897 3 [(L 2,5),(L 7,1),(L 59,1),(L 1123,1),(N 77681920447 3 [(L 2,1),(L 3,2),(L 13,2),(L 23,1),(L 47,1),(L 23623,1)],1)]),
  T 4,
  T 13,
  T 14,
  W 35 (N 34437994673 3 [(L 2,4),(N 2152374667 5 [(L 2,1),(L 3,1),(L 13,1),(N 27594547 2 [(L 2,1),(L 3,1),(L 7,2),(L 47,1),(L 1997,1)],1)],1)]),
  T 1,
  T 17,
  T 3,
  T 4,
  T 1,
  T 21,
  T 2,
  T 11,
  T 4,
  T 1,
  T 11,
  T 15,
  T 8,
  T 2,
  T 10,
  T 16]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def rs12562 : List Row := [
  T 20,
  T 6,
  T 10,
  T 12,
  T 5,
  T 1,
  T 6,
  T 3,
  T 20,
  T 5,
  T 3,
  W 28 (N 347130241 7 [(L 2,7),(L 3,1),(L 5,1),(N 180797 3 [(L 2,2),(L 7,1),(L 11,1),(L 587,1)],1)]),
  T 1,
  T 5,
  T 3,
  T 19,
  T 4,
  T 13,
  T 6,
  T 11,
  W 72 (N 4722366482869723470001 11 [(L 2,4),(L 3,2),(L 5,4),(N 52470738698552483 2 [(L 2,1),(L 7,1),(L 11,1),(N 340719082458133 2 [(L 2,2),(L 3,1),(L 7,1),(L 29131,1),(N 139239283 3 [(L 2,1),(L 3,1),(L 7,2),(L 13,1),(L 17,1),(L 2143,1)],1)],1)],1)]),
  T 5,
  T 11,
  T 12,
  T 13,
  T 2,
  T 3,
  T 7,
  T 16,
  T 2,
  T 18,
  T 16,
  T 24,
  T 1,
  W 51 (N 2251799892380033 3 [(L 2,7),(L 59,1),(L 127,1),(L 349,1),(N 6727267 2 [(L 2,1),(L 3,3),(L 7,1),(L 13,1),(L 37,2)],1)]),
  T 3,
  T 13,
  T 21,
  T 6,
  T 16,
  W 29 (N 615917363 2 [(L 2,1),(L 31,1),(L 109,1),(N 91139 2 [(L 2,1),(L 45569,1)],1)]),
  T 25,
  T 22,
  T 20,
  T 8,
  T 13,
  T 14,
  T 15]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def rs12610 : List Row := [
  W 40 (N 1099590636511 6 [(L 2,1),(L 3,3),(L 5,1),(N 4072557913 10 [(L 2,3),(L 3,1),(L 283,1),(N 599611 3 [(L 2,1),(L 3,1),(L 5,1),(L 11,1),(L 23,1),(L 79,1)],1)],1)]),
  T 5,
  T 7,
  T 7,
  T 9,
  T 21,
  T 11,
  T 12,
  T 8,
  T 13,
  W 39 (N 549834960959 7 [(L 2,1),(L 40973,1),(N 6709723 2 [(L 2,1),(L 3,1),(L 73,1),(L 15319,1)],1)]),
  T 3,
  T 1,
  W 29 (N 616181627 2 [(L 2,1),(L 17,1),(N 18122989 2 [(L 2,2),(L 3,1),(L 13,1),(L 23,1),(L 5051,1)],1)]),
  T 14,
  T 7,
  T 16,
  T 9,
  T 6,
  T 4,
  T 4,
  T 13,
  W 38 (N 274957217659 3 [(L 2,1),(L 3,3),(L 4549,1),(N 1119323 2 [(L 2,1),(L 307,1),(L 1823,1)],1)]),
  T 27,
  W 60 (N 1152921504685906001 3 [(L 2,4),(L 5,3),(L 89,1),(L 3559,1),(L 4273,1),(N 425911 6 [(L 2,1),(L 3,1),(L 5,1),(L 14197,1)],1)]),
  T 9,
  T 3,
  T 4,
  T 4,
  T 1,
  T 10,
  T 16,
  T 1,
  T 26,
  T 23,
  T 4,
  W 48 (N 281475056071757 2 [(L 2,2),(N 70368764017939 2 [(L 2,1),(L 3,1),(N 11728127336323 2 [(L 2,1),(L 3,1),(L 1861,1),(N 106753 5 [(L 2,8),(L 3,1),(L 139,1)],1),(L 9839,1)],1)],1)]),
  T 2,
  T 18,
  T 4,
  T 24,
  T 1,
  T 2,
  T 11,
  T 4,
  T 1,
  T 2,
  T 15]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def rs12658 : List Row := [
  T 8,
  T 2,
  W 30 (N 1153506589 6 [(L 2,2),(L 3,1),(L 13,1),(L 1069,1),(L 6917,1)]),
  W 32 (N 4374719431 6 [(L 2,1),(L 3,1),(L 5,1),(L 461,1),(N 316321 13 [(L 2,5),(L 3,1),(L 5,1),(L 659,1)],1)]),
  T 8,
  T 14,
  T 7,
  T 8,
  T 4,
  T 13,
  T 11,
  T 19,
  T 8,
  T 2,
  W 30 (N 1153658227 3 [(L 2,1),(L 3,1),(L 7,1),(L 19,1),(N 1445687 5 [(L 2,1),(L 11,1),(N 65713 10 [(L 2,4),(L 3,1),(L 37,2)],1)],1)]),
  T 12,
  T 12,
  T 1,
  T 6,
  T 27,
  T 4,
  T 1,
  T 26,
  T 7,
  T 24,
  T 6,
  T 14,
  T 16,
  T 4,
  T 9,
  T 18,
  T 3,
  W 28 (N 348604909 2 [(L 2,2),(L 3,1),(N 29050409 3 [(L 2,3),(L 197,1),(L 18433,1)],1)]),
  T 1,
  T 2,
  T 12,
  T 12,
  T 21,
  T 26,
  T 7,
  T 8,
  T 13,
  T 11,
  T 3,
  T 12,
  W 46 (N 70368824283817 5 [(L 2,3),(L 3,1),(N 2932034345159 23 [(L 2,1),(L 109,1),(L 349,1),(N 38537819 2 [(L 2,1),(L 11,1),(N 1751719 3 [(L 2,1),(L 3,1),(L 181,1),(L 1613,1)],1)],1)],1)]),
  T 15,
  T 8]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def rs12706 : List Row := [
  T 1,
  T 9,
  T 3,
  T 19,
  T 5,
  T 13,
  T 2,
  T 15,
  T 4,
  T 10,
  W 46 (N 70368824448449 3 [(L 2,6),(L 19,1),(N 93601 22 [(L 2,5),(L 3,2),(L 5,2),(L 13,1)],1),(N 618253 2 [(L 2,2),(L 3,1),(L 51521,1)],1)]),
  W 32 (N 4375428251 6 [(L 2,1),(L 5,3),(L 53,1),(L 71,1),(L 4651,1)]),
  T 17,
  T 2,
  T 3,
  T 12,
  T 12,
  T 6,
  T 11,
  T 12,
  T 21,
  T 13,
  T 15,
  T 16,
  T 1,
  T 2,
  T 22,
  T 4,
  T 5,
  W 50 (N 1125899987303579 2 [(L 2,1),(L 7949,1),(N 70820228161 13 [(L 2,6),(L 3,2),(L 5,1),(L 11,1),(L 53,1),(L 42179,1)],1)]),
  T 22,
  T 3,
  T 12,
  T 22,
  W 30 (N 1154520229 2 [(L 2,2),(L 3,1),(L 31,1),(N 3103549 2 [(L 2,2),(L 3,1),(L 7,1),(L 36947,1)],1)]),
  T 16,
  T 4,
  T 5,
  .except,
  T 20,
  T 8,
  W 30 (N 1154609227 2 [(L 2,1),(L 3,2),(L 1087,1),(L 59011,1)]),
  T 6,
  T 15,
  T 1,
  T 6,
  T 15,
  T 8]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def rs12754 : List Row := [
  T 1,
  T 10,
  T 15,
  T 11,
  T 4,
  W 33 (N 8670916493 2 [(L 2,2),(L 7,1),(L 61,1),(L 89,1),(L 57041,1)]),
  T 18,
  T 23,
  W 36 (N 68800458637 5 [(L 2,2),(L 3,2),(L 7,1),(L 13,1),(L 229,1),(L 293,1),(L 313,1)]),
  T 13,
  T 14,
  T 12,
  T 1,
  T 9,
  T 14,
  W 36 (N 68800547747 2 [(L 2,1),(L 7,1),(L 83,1),(L 193,1),(N 306781 10 [(L 2,2),(L 3,1),(L 5,1),(L 5113,1)],1)]),
  T 17,
  T 14,
  T 10,
  T 23,
  T 13,
  T 10,
  T 14,
  W 39 (N 549836948579 2 [(L 2,1),(L 23,1),(L 7247,1),(N 1649369 3 [(L 2,3),(L 7,1),(L 29453,1)],1)]),
  T 25,
  T 5,
  T 6,
  T 7,
  T 8,
  T 13,
  T 11,
  T 16,
  T 21,
  T 2,
  T 6,
  T 15,
  T 4,
  T 22,
  T 2,
  W 160 (N 1461501637330902918203684832716283019656012345637 2 [(L 2,2),(L 3,2),(N 40597267703636192172324578686563417212667009601 13 [(L 2,6),(L 3,1),(L 5,2),(L 79,1),(L 103,1),(N 41605957 5 [(L 2,2),(L 3,2),(L 7,1),(N 165103 5 [(L 2,1),(L 3,1),(L 7,1),(L 3931,1)],1)],1),(N 24982490803248279920275328457703 6 [(L 2,1),(L 3,6),(L 7,1),(L 17,1),(N 1553711 19 [(L 2,1),(L 5,1),(N 155371 2 [(L 2,1),(L 3,1),(L 5,1),(L 5179,1)],1)],1),(N 75200771 2 [(L 2,1),(L 5,1),(L 29,1),(L 257,1),(L 1009,1)],1),(N 1232363188321 7 [(L 2,5),(L 3,1),(L 5,1),(L 11,1),(N 233402119 3 [(L 2,1),(L 3,1),(L 19,1),(N 2047387 3 [(L 2,1),(L 3,1),(L 11,1),(L 67,1),(L 463,1)],1)],1)],1)],1)],1)]),
  T 21,
  T 10,
  T 2,
  T 4,
  T 4,
  T 1,
  W 50 (N 1125899988130249 7 [(L 2,3),(L 3,1),(N 2786009 3 [(L 2,3),(L 19,1),(L 18329,1)],1),(N 16838603 2 [(L 2,1),(L 11,2),(L 17,1),(L 4093,1)],1)]),
  T 3]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def rs12802 : List Row := [
  T 12,
  W 29 (N 618464837 2 [(L 2,2),(L 11,1),(N 14056019 2 [(L 2,1),(L 1163,1),(L 6043,1)],1)]),
  T 19,
  T 4,
  T 16,
  T 18,
  T 19,
  T 4,
  T 4,
  T 6,
  T 18,
  T 3,
  T 24,
  T 18,
  T 6,
  T 8,
  T 4,
  T 2,
  T 6,
  T 4,
  T 12,
  T 5,
  T 10,
  T 3,
  T 8,
  T 2,
  T 27,
  T 7,
  T 9,
  T 1,
  T 22,
  T 3,
  T 9,
  T 18,
  T 3,
  T 12,
  T 4,
  T 14,
  T 7,
  T 4,
  T 9,
  T 6,
  T 7,
  T 20,
  T 8,
  W 29 (N 619027883 2 [(L 2,1),(L 11,1),(L 47,1),(L 59,1),(L 73,1),(L 139,1)]),
  T 15,
  T 19]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def rs12850 : List Row := [
  T 1,
  T 14,
  T 10,
  T 7,
  T 20,
  T 10,
  T 11,
  T 3,
  T 4,
  W 34 (N 17262115909 7 [(L 2,2),(L 3,1),(L 43,1),(L 283,1),(N 118211 6 [(L 2,1),(L 5,1),(L 11821,1)],1)]),
  T 3,
  T 3,
  T 4,
  T 26,
  T 7,
  T 16,
  T 12,
  T 9,
  W 46 (N 70368826385917 2 [(L 2,2),(L 3,4),(L 19,1),(L 23,1),(N 496997107 3 [(L 2,1),(L 3,1),(L 163,1),(L 613,1),(L 829,1)],1)]),
  T 3,
  T 1,
  T 1,
  T 10,
  T 3,
  T 5,
  T 9,
  T 2,
  T 7,
  W 84 (N 19342813113834066877148431 3 [(L 2,1),(L 3,1),(L 5,1),(L 19,1),(L 397,1),(N 57897347 2 [(L 2,1),(L 13,1),(L 263,1),(L 8467,1)],1),(N 1092583 3 [(L 2,1),(L 3,3),(L 20233,1)],1),(N 1351267 3 [(L 2,1),(L 3,1),(L 7,1),(L 32173,1)],1)]),
  T 14,
  T 11,
  T 23,
  T 20,
  T 14,
  T 3,
  T 4,
  T 1,
  W 118 (N 332306998946228968225951765151616209 3 [(L 2,4),(N 20769187434139310514121985321976013 5 [(L 2,2),(L 3,2),(L 7,1),(L 73,1),(N 1129005622642928381937485612197 2 [(L 2,2),(L 3,1),(L 11,1),(L 10631,1),(N 151549 2 [(L 2,2),(L 3,1),(L 73,1),(L 173,1)],1),(N 413689 14 [(L 2,3),(L 3,1),(L 11,1),(L 1567,1)],1),(N 1279757 2 [(L 2,2),(L 37,1),(L 8647,1)],1),(N 10027519 6 [(L 2,1),(L 3,1),(L 17,1),(L 37,1),(L 2657,1)],1)],1)],1)]),
  T 18,
  W 31 (N 2230154159 7 [(L 2,1),(N 1115077079 7 [(L 2,1),(N 557538539 2 [(L 2,1),(L 23,1),(N 12120403 2 [(L 2,1),(L 3,1),(L 7,1),(L 23,1),(L 12547,1)],1)],1)],1)]),
  T 12,
  T 21,
  T 23,
  T 15,
  T 9,
  T 1,
  T 3,
  T 4]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def rs12898 : List Row := [
  W 29 (N 619682927 5 [(L 2,1),(L 269,1),(L 613,1),(L 1879,1)]),
  W 62 (N 4611686018509788607 3 [(L 2,1),(L 3,2),(L 1103,1),(L 1187,1),(L 28429,1),(N 6883343 5 [(L 2,1),(L 373,1),(L 9227,1)],1)]),
  T 7,
  T 20,
  T 8,
  T 9,
  T 22,
  T 12,
  T 20,
  W 37 (N 137521778357 2 [(L 2,2),(L 41,1),(L 43,1),(N 19501103 5 [(L 2,1),(L 23,1),(L 43,1),(L 9859,1)],1)]),
  T 11,
  T 4,
  T 20,
  T 2,
  T 3,
  T 4,
  T 5,
  T 9,
  T 19,
  T 11,
  T 12,
  T 5,
  T 6,
  T 27,
  T 16,
  T 26,
  T 2,
  T 11,
  T 12,
  T 1,
  T 14,
  T 24,
  T 16,
  T 2,
  T 2,
  T 4,
  T 1,
  T 6,
  T 15,
  T 23,
  T 8,
  T 1,
  T 10,
  T 16,
  T 1,
  T 13,
  T 10,
  T 7]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def rs12946 : List Row := [
  T 4,
  T 18,
  W 31 (N 2230914551 13 [(L 2,1),(L 5,2),(L 41,1),(N 1088251 15 [(L 2,1),(L 3,1),(L 5,3),(L 1451,1)],1)]),
  T 4,
  T 4,
  T 2,
  T 19,
  T 12,
  T 1,
  T 5,
  T 15,
  T 4,
  T 5,
  T 2,
  T 3,
  T 4,
  T 12,
  T 13,
  W 30 (N 1157392469 2 [(L 2,2),(L 1567,1),(N 184651 2 [(L 2,1),(L 3,1),(L 5,2),(L 1231,1)],1)]),
  T 15,
  T 4,
  W 38 (N 274961492929 13 [(L 2,6),(L 3,2),(N 477363703 3 [(L 2,1),(L 3,1),(L 197,1),(N 403861 6 [(L 2,2),(L 3,1),(L 5,1),(L 53,1),(L 127,1)],1)],1)]),
  W 51 (N 2251799897116151 7 [(L 2,1),(L 5,2),(L 29,1),(L 41,1),(L 2897,1),(N 13074631 3 [(L 2,1),(L 3,1),(L 5,1),(L 97,1),(L 4493,1)],1)]),
  T 19,
  T 4,
  T 6,
  T 18,
  T 12,
  W 45 (N 35184455674817 3 [(L 2,6),(L 7,1),(L 1103,1),(L 1327,1),(L 53657,1)]),
  T 6,
  T 2,
  T 4,
  T 9,
  T 2,
  W 38 (N 274961661097 5 [(L 2,3),(L 3,1),(N 11456735879 7 [(L 2,1),(L 7,1),(L 11593,1),(N 70589 2 [(L 2,2),(L 7,1),(L 2521,1)],1)],1)]),
  T 4,
  T 13,
  T 26,
  W 259 (N 926336713898529563388567880069503262826159877325124512315660672063305118088663 5 [(L 2,1),(L 4999,1),(L 6329,1),(N 228419 2 [(L 2,1),(L 19,1),(L 6011,1)],1),(N 73485707 2 [(L 2,1),(L 7,1),(L 1373,1),(L 3823,1)],1),(N 1375238233 11 [(L 2,3),(L 3,2),(L 29,1),(N 658639 7 [(L 2,1),(L 3,3),(L 12197,1)],1)],1),(N 634172796344616261484161098121055274770453700749 2 [(L 2,2),(L 3,2),(N 28510358883856566542171 2 [(L 2,1),(L 5,1),(L 53,1),(N 53793129969540691589 2 [(L 2,2),(L 919,1),(N 14633604453085063 5 [(L 2,1),(L 3,1),(L 353,1),(N 6909161687009 3 [(L 2,5),(L 7,1),(L 67,1),(L 1783,1),(N 258197 2 [(L 2,2),(L 17,1),(L 3797,1)],1)],1)],1)],1)],1),(N 617877560971262947543633 10 [(L 2,4),(L 3,2),(L 17,1),(L 241,1),(L 3433,1),(L 7507,1),(N 40638133079 11 [(L 2,1),(N 133811 6 [(L 2,1),(L 5,1),(L 13381,1)],1),(N 151849 7 [(L 2,3),(L 3,3),(L 19,1),(L 37,1)],1)],1)],1)],1)]),
  T 23,
  W 44 (N 17592269798569 13 [(L 2,3),(L 3,1),(N 229799 11 [(L 2,1),(L 89,1),(L 1291,1)],1),(N 3189793 5 [(L 2,5),(L 3,1),(L 149,1),(L 223,1)],1)]),
  T 13,
  W 54 (N 18014398593132629 2 [(L 2,2),(L 139,1),(L 757,1),(L 36319,1),(N 1178461 13 [(L 2,2),(L 3,2),(L 5,1),(L 6547,1)],1)]),
  T 3,
  T 16,
  T 1,
  T 23,
  T 24]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def rs12994 : List Row := [
  T 4,
  T 5,
  T 26,
  T 11,
  T 5,
  T 1,
  W 46 (N 70368828087199 6 [(L 2,1),(L 3,1),(L 2111,1),(L 3049,1),(N 1822147 2 [(L 2,1),(L 3,1),(N 303691 3 [(L 2,1),(L 3,1),(L 5,1),(L 53,1),(L 191,1)],1)],1)]),
  W 32 (N 4379071261 6 [(L 2,2),(L 3,1),(L 5,1),(L 71,1),(L 149,1),(L 6899,1)]),
  T 12,
  T 26,
  T 2,
  T 4,
  T 8,
  T 2,
  T 3,
  T 11,
  T 5,
  T 13,
  T 18,
  T 15,
  T 1,
  T 10,
  T 2,
  T 4,
  T 13,
  T 10,
  T 3,
  T 24,
  T 4,
  T 18,
  T 7,
  W 40 (N 1099595939381 2 [(L 2,2),(L 5,1),(L 2311,1),(N 23790479 11 [(L 2,1),(N 11895239 11 [(L 2,1),(L 1777,1),(L 3347,1)],1)],1)]),
  T 12,
  W 29 (N 621351413 2 [(L 2,2),(L 11,1),(N 14121623 5 [(L 2,1),(L 61,1),(N 115751 11 [(L 2,1),(L 5,3),(L 463,1)],1)],1)]),
  T 3,
  T 19,
  T 1,
  T 5,
  T 2,
  T 7,
  T 12,
  W 30 (N 1158313339 2 [(L 2,1),(L 3,3),(L 7,1),(L 13,1),(L 73,1),(L 3229,1)]),
  T 23,
  T 11,
  T 8,
  W 53 (N 9007199339065583 5 [(L 2,1),(L 97,1),(L 457,1),(L 1049,1),(N 96849271 6 [(L 2,1),(L 3,4),(L 5,1),(L 7,1),(L 19,1),(L 29,1),(L 31,1)],1)]),
  W 47 (N 140737572770849 3 [(L 2,5),(N 4398049149089 6 [(L 2,5),(L 7,1),(L 25537,1),(N 768851 2 [(L 2,1),(L 5,2),(L 15377,1)],1)],1)]),
  T 3]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def rs13042 : List Row := [
  T 24,
  T 9,
  T 2,
  T 4,
  T 20,
  T 1,
  T 7,
  W 40 (N 1099596251321 3 [(L 2,3),(L 5,1),(L 7,1),(L 4943,1),(N 794483 2 [(L 2,1),(L 13,1),(L 30557,1)],1)]),
  T 4,
  T 14,
  T 18,
  T 3,
  T 12,
  W 29 (N 621715763 2 [(L 2,1),(N 310857881 3 [(L 2,3),(L 5,1),(L 23,1),(L 71,1),(L 4759,1)],1)]),
  T 15,
  T 12,
  T 12,
  T 13,
  T 6,
  T 8,
  T 8,
  T 13,
  T 3,
  T 12,
  T 1,
  W 33 (N 8674883687 5 [(L 2,1),(L 7,1),(L 9323,1),(N 66463 10 [(L 2,1),(L 3,1),(L 11,1),(L 19,1),(L 53,1)],1)]),
  T 26,
  T 4,
  T 4,
  W 33 (N 8674935833 3 [(L 2,3),(N 1084366979 2 [(L 2,1),(N 542183489 3 [(L 2,6),(L 7,1),(L 11,1),(L 269,1),(L 409,1)],1)],1)]),
  T 2,
  T 8,
  T 1,
  T 6,
  T 27,
  T 3,
  T 16,
  T 5,
  T 3,
  T 4,
  T 8,
  T 6,
  T 7,
  T 3,
  T 24,
  T 1,
  T 26,
  W 28 (N 353736847 3 [(L 2,1),(L 3,2),(L 31,1),(N 633937 5 [(L 2,4),(L 3,1),(L 47,1),(L 281,1)],1)])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def rs13090 : List Row := [
  T 16,
  T 5,
  W 102 (N 5070602400912917605986897198049 13 [(L 2,5),(L 3,1),(N 52818775009509558395696845813 6 [(L 2,2),(L 3,1),(L 193,1),(L 421,1),(L 1153,1),(N 2338081 13 [(L 2,5),(L 3,1),(L 5,1),(L 4871,1)],1),(L 15683,1),(N 1281296593 5 [(L 2,4),(L 3,2),(L 571,1),(L 15583,1)],1)],1)]),
  T 7,
  T 12,
  T 18,
  T 6,
  T 3,
  T 13,
  T 13,
  T 11,
  T 8,
  T 4,
  T 6,
  T 2,
  T 4,
  T 4,
  T 2,
  T 7,
  T 23,
  T 12,
  T 1,
  T 2,
  T 4,
  T 5,
  .except,
  T 3,
  T 20,
  T 4,
  T 2,
  T 10,
  T 3,
  T 20,
  T 13,
  W 47 (N 140737573865831 13 [(L 2,1),(L 5,1),(L 37,1),(L 131,1),(N 2903601689 3 [(L 2,3),(L 13,1),(N 27919247 5 [(L 2,1),(L 19,1),(N 734717 2 [(L 2,2),(L 83,1),(L 2213,1)],1)],1)],1)]),
  T 8,
  T 24,
  T 2,
  W 39 (N 549841481393 3 [(L 2,4),(L 7,1),(L 6361,1),(N 771781 6 [(L 2,2),(L 3,1),(L 5,1),(L 19,1),(L 677,1)],1)]),
  T 11,
  T 12,
  W 73 (N 9444732965739375689603 2 [(L 2,1),(L 7,2),(N 96374826181014037649 3 [(L 2,4),(L 43,1),(L 53,1),(L 151,1),(N 17503397378057 3 [(L 2,3),(L 199,1),(N 10994596343 5 [(L 2,1),(L 53,1),(N 103722607 7 [(L 2,1),(L 3,5),(L 13,1),(L 16417,1)],1)],1)],1)],1)]),
  W 35 (N 34445510621 2 [(L 2,2),(L 5,1),(L 107,1),(L 1493,1),(L 10781,1)]),
  T 15,
  T 1,
  T 1,
  T 3,
  T 4]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def rs13138 : List Row := [
  T 8,
  T 2,
  T 3,
  T 7,
  T 9,
  T 6,
  T 10,
  T 15,
  T 8,
  T 17,
  T 15,
  T 7,
  W 60 (N 1152921504692527571 2 [(L 2,1),(L 5,1),(L 7,1),(L 11,1),(L 13,1),(L 37,1),(L 1913,1),(N 1627230097 5 [(L 2,4),(L 3,2),(L 97,2),(L 1201,1)],1)]),
  T 2,
  T 7,
  T 7,
  W 28 (N 354587957 2 [(L 2,2),(L 19,1),(L 1721,1),(L 2711,1)]),
  T 25,
  T 2,
  T 3,
  T 24,
  W 34 (N 17266008559 3 [(L 2,1),(L 3,1),(L 31,1),(L 563,1),(N 164881 7 [(L 2,4),(L 3,2),(L 5,1),(L 229,1)],1)]),
  T 15,
  T 4,
  T 8,
  W 58 (N 288230376237588809 3 [(L 2,3),(L 79,1),(L 359,1),(L 1489,1),(N 853165969 31 [(L 2,4),(L 3,1),(L 19,1),(N 935489 3 [(L 2,6),(L 47,1),(L 311,1)],1)],1)]),
  T 19,
  T 7,
  T 5,
  T 2,
  T 6,
  T 8,
  T 24,
  T 6,
  T 27,
  T 7,
  T 8,
  T 6,
  T 22,
  T 11,
  T 5,
  T 1,
  T 6,
  T 3,
  T 16,
  T 17,
  T 2,
  T 8]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def rs13186 : List Row := [
  T 5,
  T 9,
  T 15,
  T 7,
  T 8,
  T 13,
  T 11,
  W 32 (N 4381579837 2 [(L 2,2),(L 3,2),(N 121710551 7 [(L 2,1),(L 5,2),(L 13,1),(L 41,1),(L 4567,1)],1)]),
  T 8,
  T 6,
  T 2,
  T 19,
  T 5,
  T 10,
  T 15,
  T 4,
  T 4,
  T 13,
  T 2,
  T 11,
  T 1,
  T 1,
  T 26,
  T 12,
  T 4,
  T 2,
  T 27,
  T 4,
  T 12,
  T 21,
  T 11,
  T 3,
  T 9,
  T 5,
  T 11,
  T 3,
  T 16,
  T 14,
  T 7,
  T 7,
  T 12,
  T 1,
  T 19,
  T 27,
  T 9,
  T 25,
  T 15,
  T 19]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def rs13234 : List Row := [
  T 8,
  T 6,
  T 6,
  T 11,
  T 4,
  T 1,
  T 11,
  T 24,
  T 20,
  T 5,
  T 2,
  T 8,
  T 1,
  T 9,
  T 3,
  T 19,
  T 8,
  T 2,
  T 23,
  T 3,
  T 4,
  T 10,
  T 11,
  T 4,
  T 8,
  T 9,
  T 7,
  T 16,
  T 17,
  W 66 (N 73786976294925293467 2 [(L 2,1),(L 3,1),(L 11,1),(L 19,1),(L 33851,1),(N 1738243742029 13 [(L 2,2),(L 3,1),(L 17,1),(N 8520802657 5 [(L 2,5),(L 3,1),(L 59,1),(N 1504379 2 [(L 2,1),(N 752189 2 [(L 2,2),(L 47,1),(L 4001,1)],1)],1)],1)],1)]),
  T 10,
  T 3,
  T 8,
  T 2,
  T 6,
  T 3,
  T 1,
  T 5,
  T 3,
  W 35 (N 34447367309 7 [(L 2,2),(L 17,1),(L 19,1),(L 29,1),(N 919381 2 [(L 2,2),(L 3,1),(L 5,1),(L 7,1),(L 11,1),(L 199,1)],1)]),
  T 16,
  T 6,
  W 43 (N 8796180584969 13 [(L 2,3),(L 7,1),(L 139,1),(L 36643,1),(L 30839,1)]),
  T 11,
  T 8,
  T 2,
  W 46 (N 70368831753659 2 [(L 2,1),(N 35184415876829 3 [(L 2,2),(L 23,2),(L 47,1),(N 353782889 3 [(L 2,3),(L 19,2),(N 122501 2 [(L 2,2),(L 5,4),(L 7,2)],1)],1)],1)]),
  T 3]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def rs13282 : List Row := [
  T 12,
  T 9,
  T 2,
  T 12,
  T 4,
  T 10,
  T 7,
  T 3,
  T 9,
  T 13,
  T 15,
  T 19,
  W 40 (N 1099599468661 6 [(L 2,2),(L 3,2),(L 5,1),(L 7,1),(L 11,1),(L 71,1),(L 73,1),(L 15307,1)]),
  T 21,
  T 14,
  T 7,
  T 12,
  T 21,
  T 19,
  T 8,
  T 1,
  W 65 (N 36893488147506732173 2 [(L 2,2),(L 41,2),(L 709,1),(N 7738838404567 6 [(L 2,1),(L 3,1),(L 37,1),(L 197,1),(L 263,1),(N 672823 5 [(L 2,1),(L 3,2),(L 37379,1)],1)],1)]),
  T 11,
  T 4,
  T 8,
  T 10,
  T 14,
  T 4,
  T 12,
  T 13,
  T 7,
  T 12,
  T 4,
  T 1,
  T 11,
  T 3,
  T 4,
  T 2,
  T 6,
  T 16,
  T 4,
  T 25,
  W 67 (N 147573952589764293581 2 [(L 2,2),(L 5,1),(L 13,1),(L 23,1),(L 4481,1),(N 176651 2 [(L 2,1),(L 5,2),(L 3533,1)],1),(N 31175791 3 [(L 2,1),(L 3,1),(L 5,1),(L 17,1),(L 61129,1)],1)]),
  T 11,
  T 4,
  T 1,
  W 46 (N 70368832390067 2 [(L 2,1),(L 7,1),(L 23,1),(L 379,1),(N 576614107 2 [(L 2,1),(L 3,3),(L 1213,1),(L 8803,1)],1)]),
  T 3]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def rs13330 : List Row := [
  T 12,
  T 2,
  T 22,
  T 16,
  T 9,
  T 9,
  T 2,
  T 8,
  T 9,
  T 13,
  T 10,
  T 20,
  T 1,
  T 9,
  T 3,
  T 4,
  T 8,
  T 10,
  T 6,
  T 11,
  T 24,
  T 13,
  T 2,
  T 3,
  T 24,
  T 17,
  T 3,
  T 19,
  T 9,
  T 2,
  T 18,
  T 3,
  T 21,
  T 6,
  T 10,
  T 8,
  T 16,
  T 21,
  T 15,
  T 4,
  T 16,
  T 1,
  T 10,
  T 3,
  T 12,
  W 86 (N 77371252455336267269500669 6 [(L 2,2),(L 3,2),(L 38923,1),(N 55216747349707732981 2 [(L 2,2),(L 3,1),(L 5,1),(N 216289 11 [(L 2,5),(L 3,2),(L 751,1)],1),(N 498527 5 [(L 2,1),(L 7,2),(L 5087,1)],1),(N 8534861 2 [(L 2,2),(L 5,1),(N 426743 5 [(L 2,1),(L 23,1),(L 9277,1)],1)],1)],1)]),
  T 14,
  T 3]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def rs13378 : List Row := [
  T 4,
  T 21,
  W 31 (N 2236588223 5 [(L 2,1),(L 11,1),(L 109,1),(L 311,1),(L 2999,1)]),
  T 16,
  T 21,
  T 14,
  W 31 (N 2236641629 2 [(L 2,2),(L 13,1),(N 43012339 2 [(L 2,1),(L 3,1),(N 7168723 2 [(L 2,1),(L 3,1),(L 11,1),(L 47,1),(L 2311,1)],1)],1)]),
  T 15,
  T 12,
  T 18,
  W 39 (N 549844918463 5 [(L 2,1),(L 7,1),(L 50053,1),(N 784661 2 [(L 2,2),(L 5,1),(L 39233,1)],1)]),
  W 43 (N 8796182086739 2 [(L 2,1),(L 97,1),(N 45341144777 3 [(L 2,3),(L 47,1),(L 127,1),(N 949513 5 [(L 2,3),(L 3,1),(L 39563,1)],1)],1)]),
  W 41 (N 2199112360127 7 [(L 2,1),(L 11,1),(L 29,1),(N 3446884577 3 [(L 2,5),(L 131,1),(N 822253 6 [(L 2,2),(L 3,1),(N 68521 7 [(L 2,3),(L 3,1),(L 5,1),(L 571,1)],1)],1)],1)]),
  T 22,
  T 27,
  T 4,
  T 9,
  W 37 (N 137528178233 3 [(L 2,3),(N 17191022279 7 [(L 2,1),(L 223,1),(L 661,1),(L 58313,1)],1)]),
  T 11,
  T 4,
  W 36 (N 68808754939 11 [(L 2,1),(L 3,1),(L 7,1),(L 11,1),(N 148936699 3 [(L 2,1),(L 3,3),(N 2758087 3 [(L 2,1),(L 3,2),(L 73,1),(L 2099,1)],1)],1)]),
  T 10,
  T 11,
  T 7,
  T 12,
  W 57 (N 144115188164920403 2 [(L 2,1),(L 389,1),(L 569,1),(L 1789,1),(N 181973249 3 [(L 2,8),(L 43,1),(L 61,1),(L 271,1)],1)]),
  W 34 (N 17269254319 6 [(L 2,1),(L 3,1),(L 19,1),(L 3637,1),(L 41651,1)]),
  T 12,
  T 4,
  T 10,
  T 7,
  W 75 (N 37778931862957250614013 3 [(L 2,2),(L 7,3),(L 13,1),(L 10399,1),(N 751199 7 [(L 2,1),(L 7,1),(L 53657,1)],1),(N 271147517 2 [(L 2,2),(L 1559,1),(L 43481,1)],1)]),
  T 4,
  T 1,
  W 155 (N 45671926166590716193865151022383844364335772621 2 [(L 2,2),(L 5,1),(L 23,1),(L 18913,1),(N 5249658753996068518992589755652753726369 7 [(L 2,5),(L 3,2),(L 1213,1),(N 206299 7 [(L 2,1),(L 3,2),(L 73,1),(L 157,1)],1),(N 119344627049201 3 [(L 2,4),(L 5,2),(L 7,1),(N 389227 2 [(L 2,1),(L 3,1),(L 64871,1)],1),(N 109507 2 [(L 2,1),(L 3,1),(L 18251,1)],1)],1),(N 610348372136203 2 [(L 2,1),(L 3,1),(L 7,1),(L 43,1),(L 47,1),(L 113,1),(N 63633197 2 [(L 2,2),(L 11,1),(L 733,1),(L 1973,1)],1)],1)],1)]),
  T 3,
  T 1,
  W 118 (N 332306998946228968225951765158497897 3 [(L 2,3),(L 19,1),(L 8933,1),(L 38953,1),(N 3490177 5 [(L 2,7),(L 3,1),(L 61,1),(L 149,1)],1),(N 3822317 2 [(L 2,2),(L 29,1),(L 83,1),(L 397,1)],1),(N 470959434503 5 [(L 2,1),(L 19,1),(N 12393669329 3 [(L 2,4),(L 59,1),(L 3557,1),(L 3691,1)],1)],1)]),
  T 27,
  T 4,
  T 16,
  T 9,
  T 19,
  T 8,
  T 24,
  W 58 (N 288230376241030039 3 [(L 2,1),(L 3,1),(L 281,1),(L 313,1),(L 499,1),(N 1094554259 2 [(L 2,1),(L 7,2),(L 2753,1),(L 4057,1)],1)]),
  T 3,
  T 4]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def rs13426 : List Row := [
  T 4,
  T 2,
  W 38 (N 274967559689 3 [(L 2,3),(L 10301,1),(N 3336661 7 [(L 2,2),(L 3,3),(L 5,1),(L 37,1),(L 167,1)],1)]),
  T 4,
  T 5,
  T 1,
  T 19,
  T 3,
  T 21,
  T 1,
  T 14,
  T 27,
  T 12,
  T 9,
  T 7,
  T 23,
  T 8,
  T 6,
  T 10,
  T 4,
  T 1,
  T 13,
  T 3,
  T 8,
  T 25,
  T 6,
  T 2,
  .except,
  T 21,
  T 1,
  T 22,
  T 3,
  T 8,
  T 13,
  T 6,
  T 4,
  T 8,
  T 18,
  T 14,
  T 12,
  T 24,
  T 13,
  W 31 (N 2237766851 6 [(L 2,1),(L 5,2),(L 11,1),(N 4068667 2 [(L 2,1),(L 3,2),(L 7,3),(L 659,1)],1)]),
  T 23,
  T 12,
  T 1,
  W 30 (N 1164092227 3 [(L 2,1),(L 3,1),(L 11,1),(N 17637761 3 [(L 2,7),(L 5,1),(L 7,1),(L 31,1),(L 127,1)],1)]),
  T 7]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def rs13474 : List Row := [
  T 20,
  W 30 (N 1164132559 3 [(L 2,1),(L 3,2),(L 29,1),(N 2230139 2 [(L 2,1),(L 37,1),(L 30137,1)],1)]),
  T 3,
  T 11,
  T 12,
  T 10,
  T 23,
  T 16,
  T 8,
  W 38 (N 274968297679 3 [(L 2,1),(L 3,1),(L 401,1),(N 114284413 2 [(L 2,2),(L 3,3),(L 11,1),(N 96199 3 [(L 2,1),(L 3,1),(L 16033,1)],1)],1)]),
  T 2,
  W 39 (N 549846218069 2 [(L 2,2),(L 7,1),(N 19637364931 3 [(L 2,1),(L 3,1),(L 5,1),(N 66529 19 [(L 2,5),(L 3,3),(L 7,1),(L 11,1)],1),(L 9839,1)],1)]),
  T 8,
  W 33 (N 8680446377 3 [(L 2,3),(L 7,1),(L 23,1),(N 6739477 2 [(L 2,2),(L 3,1),(L 37,1),(L 43,1),(L 353,1)],1)]),
  T 18,
  T 19,
  T 4,
  T 13,
  T 7,
  T 11,
  T 1,
  T 18,
  T 2,
  T 15,
  T 4,
  T 22,
  T 3,
  T 4,
  T 16,
  W 58 (N 288230376242102479 17 [(L 2,1),(L 3,1),(L 29,1),(L 211,1),(L 1607,1),(N 4885310461 2 [(L 2,2),(L 3,1),(L 5,1),(L 31,1),(N 2626511 17 [(L 2,1),(L 5,1),(N 262651 2 [(L 2,1),(L 3,1),(L 5,2),(L 17,1),(L 103,1)],1)],1)],1)]),
  T 10,
  T 20,
  T 1,
  T 17,
  T 15,
  T 8,
  T 24,
  T 14,
  T 22,
  T 4,
  T 9,
  T 21,
  T 6,
  T 11,
  T 8,
  W 61 (N 2305843009304259563 5 [(L 2,1),(L 23,1),(N 196583 5 [(L 2,1),(L 227,1),(L 433,1)],1),(N 254991641909 2 [(L 2,2),(L 19,1),(L 127,1),(N 26418529 39 [(L 2,5),(L 3,3),(L 30577,1)],1)],1)]),
  T 10,
  T 4]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def rs13522 : List Row := [
  T 1,
  T 5,
  W 30 (N 1164792589 10 [(L 2,2),(L 3,1),(L 23,1),(L 67,1),(L 62989,1)]),
  T 8,
  T 20,
  T 2,
  T 11,
  W 64 (N 18446744073800211461 2 [(L 2,2),(L 5,1),(L 101,1),(N 1193963 5 [(L 2,1),(L 7,1),(L 11,1),(L 7753,1)],1),(N 7648521371 2 [(L 2,1),(L 5,1),(L 7,1),(L 43,1),(L 631,1),(L 4027,1)],1)]),
  T 8,
  T 13,
  T 23,
  T 4,
  T 5,
  T 17,
  T 3,
  T 8,
  T 8,
  T 9,
  W 66 (N 73786976294928987539 2 [(L 2,1),(L 7,1),(L 193,1),(L 44563,1),(N 183041 15 [(L 2,8),(L 5,1),(L 11,1),(L 13,1)],1),(N 3347893 2 [(L 2,2),(L 3,4),(L 10333,1)],1)]),
  T 12,
  T 21,
  T 5,
  T 14,
  T 3,
  T 8,
  T 10,
  T 19,
  T 12,
  T 4,
  T 21,
  T 2,
  T 8,
  T 12,
  T 6,
  T 22,
  T 12,
  T 12,
  W 41 (N 2199114630473 3 [(L 2,3),(L 19,1),(N 14467859411 2 [(L 2,1),(L 5,1),(N 1446785941 6 [(L 2,2),(L 3,1),(L 5,1),(L 67,1),(N 359897 3 [(L 2,3),(L 44987,1)],1)],1)],1)]),
  T 15,
  T 7,
  T 4,
  T 25,
  T 10,
  T 4,
  T 4,
  T 10,
  T 11,
  T 12]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def rs13570 : List Row := [
  T 5,
  T 2,
  T 18,
  W 35 (N 34451383859 2 [(L 2,1),(L 6907,1),(N 2493947 2 [(L 2,1),(L 7,1),(L 13,1),(L 71,1),(L 193,1)],1)]),
  W 69 (N 590295810358796850977 3 [(L 2,5),(N 18446744073712401593 3 [(L 2,3),(L 41,1),(L 1297,1),(N 6477049 14 [(L 2,3),(L 3,2),(N 89959 3 [(L 2,1),(L 3,1),(L 11,1),(L 29,1),(L 47,1)],1)],1),(N 6694663 6 [(L 2,1),(L 3,1),(L 13,1),(N 85829 2 [(L 2,2),(L 43,1),(L 499,1)],1)],1)],1)]),
  T 9,
  T 2,
  T 16,
  T 16,
  T 1,
  T 11,
  T 8,
  T 1,
  T 5,
  T 3,
  T 7,
  T 16,
  T 2,
  T 7,
  T 3,
  T 1,
  T 26,
  T 3,
  T 8,
  T 20,
  T 17,
  T 2,
  T 12,
  T 8,
  T 14,
  T 6,
  T 4,
  T 1,
  T 13,
  T 11,
  T 19,
  T 16,
  T 22,
  T 6,
  W 68 (N 295147905179444511967 11 [(L 2,1),(L 3,2),(L 79,1),(L 1801,1),(L 11987,1),(N 9614260619 2 [(L 2,1),(N 4807130309 2 [(L 2,2),(N 1201782577 5 [(L 2,4),(L 3,1),(L 43,1),(L 103,1),(L 5653,1)],1)],1)],1)]),
  T 8,
  T 26,
  T 18,
  T 24,
  T 1,
  T 10,
  T 2,
  T 3]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def rs13618 : List Row := [
  T 5,
  W 29 (N 629221757 2 [(L 2,2),(L 31,1),(N 5074369 7 [(L 2,6),(L 3,1),(L 13,1),(L 19,1),(L 107,1)],1)]),
  T 3,
  W 112 (N 5192296858534827628530496420473391 6 [(L 2,1),(L 3,1),(L 5,1),(L 41,1),(N 6952093 2 [(L 2,2),(L 3,1),(L 7,1),(N 82763 2 [(L 2,1),(L 41381,1)],1)],1),(N 607209880504247095964101 6 [(L 2,2),(L 3,1),(L 5,2),(L 17,2),(L 71,1),(L 73,1),(N 1351258763187181 2 [(L 2,2),(L 3,1),(L 5,1),(N 5193427 3 [(L 2,1),(L 3,1),(L 7,1),(N 123653 2 [(L 2,2),(L 19,1),(L 1627,1)],1)],1),(N 4336439 7 [(L 2,1),(N 2168219 2 [(L 2,1),(L 13,1),(L 89,1),(L 937,1)],1)],1)],1)],1)]),
  T 9,
  T 6,
  T 2,
  T 15,
  T 12,
  T 13,
  W 35 (N 34452129989 2 [(L 2,2),(N 551093 2 [(L 2,2),(L 311,1),(L 443,1)],1),(L 15629,1)]),
  T 7,
  T 1,
  T 22,
  T 7,
  T 4,
  T 4,
  T 1,
  T 19,
  T 4,
  T 8,
  T 5,
  T 10,
  T 12,
  T 13,
  W 33 (N 8682557447 5 [(L 2,1),(N 4341278723 2 [(L 2,1),(L 11,1),(N 197330851 3 [(L 2,1),(L 3,3),(L 5,2),(L 313,1),(L 467,1)],1)],1)]),
  T 2,
  T 7,
  T 17,
  T 9,
  T 7,
  T 12,
  T 1,
  T 5,
  T 3,
  T 12,
  T 4,
  T 5,
  T 7,
  T 4,
  T 5,
  T 1,
  W 30 (N 1166637089 3 [(L 2,5),(L 19,1),(N 1918811 6 [(L 2,1),(L 5,1),(L 19,1),(L 10099,1)],1)]),
  T 4,
  T 1,
  T 13,
  T 2,
  T 4]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def rs13666 : List Row := [
  T 16,
  W 57 (N 144115188168478727 5 [(L 2,1),(L 107,1),(N 168409 7 [(L 2,3),(L 3,2),(L 2339,1)],1),(N 3998809201 19 [(L 2,4),(L 3,1),(L 5,2),(N 3332341 2 [(L 2,2),(L 3,4),(L 5,1),(L 11,2),(L 17,1)],1)],1)]),
  T 6,
  T 7,
  T 9,
  T 1,
  T 10,
  T 23,
  W 52 (N 4503599720156749 2 [(L 2,2),(L 3,1),(L 23,1),(N 2194847 5 [(L 2,1),(N 1097423 5 [(L 2,1),(L 23,1),(L 23857,1)],1)],1),(N 7434409 13 [(L 2,3),(L 3,1),(L 101,1),(L 3067,1)],1)]),
  T 1,
  W 46 (N 70368837072929 3 [(L 2,5),(L 47,1),(L 569,1),(N 82228103 5 [(L 2,1),(L 11,1),(L 251,1),(L 14891,1)],1)]),
  W 31 (N 2240597129 6 [(L 2,3),(L 7,2),(L 11,1),(N 519619 2 [(L 2,1),(L 3,1),(L 11,1),(L 7873,1)],1)]),
  T 8,
  T 9,
  T 3,
  T 19,
  T 8,
  W 34 (N 17273023609 11 [(L 2,3),(L 3,1),(L 59,1),(L 113,1),(N 107951 7 [(L 2,1),(L 5,2),(L 17,1),(L 127,1)],1)]),
  T 10,
  T 3,
  T 21,
  W 38 (N 274971061369 17 [(L 2,3),(L 3,3),(L 457,1),(N 2785589 2 [(L 2,2),(L 13,1),(L 53569,1)],1)]),
  T 3,
  T 4,
  T 1,
  T 14,
  T 2,
  T 8,
  T 8,
  T 10,
  W 42 (N 4398139733789 2 [(L 2,2),(L 2179,1),(N 504605293 5 [(L 2,2),(L 3,1),(L 101,1),(L 223,1),(L 1867,1)],1)]),
  T 12,
  T 4,
  T 2,
  T 18,
  T 15,
  T 12,
  T 9,
  T 7,
  T 12,
  T 12,
  T 9,
  T 11,
  T 3,
  T 8,
  T 13,
  T 22,
  T 24]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def rs13714 : List Row := [
  T 24,
  T 21,
  T 2,
  T 8,
  T 4,
  T 1,
  T 6,
  W 36 (N 68813123191 3 [(L 2,1),(L 3,1),(L 5,1),(L 7,1),(N 327681539 2 [(L 2,1),(N 163840769 3 [(L 2,8),(L 7,1),(L 13,2),(L 541,1)],1)],1)]),
  T 12,
  T 18,
  T 10,
  T 3,
  T 4,
  T 2,
  T 14,
  T 4,
  T 24,
  T 13,
  T 7,
  T 4,
  T 4,
  T 1,
  T 3,
  W 31 (N 2241417719 7 [(L 2,1),(L 6197,1),(N 180847 6 [(L 2,1),(L 3,3),(L 17,1),(L 197,1)],1)]),
  T 8,
  W 70 (N 1180591620717504731039 13 [(L 2,1),(L 397,1),(L 21347,1),(N 17287159 3 [(L 2,1),(L 3,1),(L 7,1),(L 41,1),(L 10039,1)],1),(N 4029199 11 [(L 2,1),(L 3,1),(N 671533 13 [(L 2,2),(L 3,1),(L 107,1),(L 523,1)],1)],1)]),
  T 6,
  T 12,
  T 24,
  W 33 (N 8683923497 3 [(L 2,3),(L 59,1),(N 18398143 3 [(L 2,1),(L 3,2),(L 7,1),(L 151,1),(L 967,1)],1)]),
  T 11,
  T 3,
  T 20,
  W 38 (N 274971882139 2 [(L 2,1),(L 3,1),(L 2791,1),(N 16420153 10 [(L 2,3),(L 3,1),(L 7,1),(L 43,1),(L 2273,1)],1)]),
  T 27,
  T 3,
  T 1,
  T 6,
  W 30 (N 1167895327 3 [(L 2,1),(L 3,1),(L 13,1),(L 97,1),(L 163,1),(L 947,1)]),
  T 12,
  T 16,
  W 37 (N 137533052093 2 [(L 2,2),(L 37,1),(L 83,1),(N 11196113 3 [(L 2,4),(N 699757 2 [(L 2,2),(L 3,1),(L 58313,1)],1)],1)]),
  W 34 (N 17274022687 3 [(L 2,1),(L 3,3),(L 37,1),(N 8645657 3 [(L 2,3),(L 17,1),(L 151,1),(L 421,1)],1)]),
  T 8,
  T 16,
  T 5,
  T 10,
  T 7]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def rs13762 : List Row := [
  W 72 (N 4722366482869738928591 7 [(L 2,1),(L 5,1),(L 37,1),(L 53,1),(N 18862721 3 [(L 2,7),(L 5,1),(L 29473,1)],1),(N 12766673539 7 [(L 2,1),(L 3,2),(L 29,1),(N 24457229 2 [(L 2,2),(L 71,1),(N 86117 2 [(L 2,2),(L 21529,1)],1)],1)],1)]),
  W 65 (N 36893488147512927683 2 [(L 2,1),(L 41,1),(L 641,1),(N 4078003 3 [(L 2,1),(L 3,1),(L 47,1),(L 14461,1)],1),(N 172119587 2 [(L 2,1),(N 86059793 3 [(L 2,4),(L 7,1),(L 13,1),(L 59107,1)],1)],1)]),
  T 2,
  T 12,
  T 17,
  T 13,
  T 6,
  T 12,
  T 1,
  W 37 (N 137533271717 2 [(L 2,2),(L 241,1),(L 3911,1),(L 36479,1)]),
  T 2,
  T 12,
  T 12,
  T 26,
  T 2,
  T 7,
  T 4,
  T 1,
  T 6,
  T 12,
  T 8,
  W 49 (N 562950047739557 2 [(L 2,2),(L 283,1),(L 439,1),(L 19753,1),(L 57349,1)]),
  T 14,
  T 4,
  T 25,
  T 9,
  T 6,
  T 12,
  T 8,
  T 1,
  T 2,
  W 119 (N 664613997892457936451903530233668263 5 [(L 2,1),(L 26953,1),(N 12329128443818089571697093648827 2 [(L 2,1),(L 11,1),(L 59,1),(L 239,1),(L 7867,1),(N 11858719 3 [(L 2,1),(L 3,1),(N 1976453 2 [(L 2,2),(L 43,1),(L 11491,1)],1)],1),(N 426003193892671 21 [(L 2,1),(L 3,1),(L 5,1),(N 1946671 3 [(L 2,1),(L 3,1),(L 5,1),(L 11,1),(L 17,1),(L 347,1)],1),(N 7294559 17 [(L 2,1),(L 67,1),(L 54437,1)],1)],1)],1)]),
  T 12,
  T 1,
  T 6,
  T 4,
  W 28 (N 363248791 6 [(L 2,1),(L 3,1),(L 5,1),(L 1279,1),(L 9467,1)]),
  T 2,
  T 19,
  T 19,
  T 4,
  T 13,
  T 2,
  T 8,
  T 1,
  T 2,
  T 27,
  T 7]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def rs13810 : List Row := [
  T 5,
  T 2,
  T 3,
  T 4,
  T 9,
  T 9,
  T 2,
  T 8,
  T 8,
  T 1,
  T 10,
  T 12,
  T 4,
  T 26,
  T 7,
  T 12,
  T 5,
  T 10,
  T 11,
  T 4,
  T 12,
  T 1,
  W 71 (N 2361183241434917296289 3 [(L 2,5),(L 277,1),(N 71917 2 [(L 2,2),(L 3,1),(L 13,1),(L 461,1)],1),(N 3703977860501 2 [(L 2,2),(L 5,3),(L 29,1),(L 2851,1),(N 89599 3 [(L 2,1),(L 3,1),(L 109,1),(L 137,1)],1)],1)]),
  T 3,
  T 13,
  T 26,
  T 26,
  T 4,
  T 16,
  T 1,
  T 7,
  T 11,
  T 4,
  T 6,
  T 11,
  T 12,
  T 1,
  T 18,
  T 19,
  T 11,
  T 5,
  T 2,
  T 19,
  T 3,
  T 16,
  T 1,
  T 23,
  T 12]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def rs13858 : List Row := [
  T 4,
  T 9,
  T 7,
  T 4,
  T 4,
  T 13,
  T 11,
  T 23,
  T 8,
  W 29 (N 632622953 3 [(L 2,3),(L 13,1),(L 31,1),(L 317,1),(L 619,1)]),
  T 15,
  T 7,
  T 1,
  T 21,
  T 10,
  T 12,
  T 9,
  T 10,
  T 7,
  T 11,
  T 12,
  T 2,
  T 15,
  T 7,
  T 1,
  T 18,
  T 22,
  T 24,
  T 5,
  T 13,
  T 7,
  T 15,
  T 1,
  T 22,
  T 3,
  T 15,
  T 1,
  T 6,
  T 6,
  T 11,
  T 4,
  W 34 (N 17275995229 2 [(L 2,2),(L 3,1),(L 19471,1),(N 73939 2 [(L 2,1),(L 3,1),(L 12323,1)],1)]),
  T 7,
  T 27,
  T 8,
  T 17,
  W 30 (N 1169992699 7 [(L 2,1),(L 3,1),(L 7,2),(N 3979567 3 [(L 2,1),(L 3,2),(N 221087 5 [(L 2,1),(N 110543 5 [(L 2,1),(L 19,1),(L 2909,1)],1)],1)],1)]),
  T 12]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def rs13906 : List Row := [
  T 12,
  T 18,
  T 15,
  T 16,
  T 8,
  T 1,
  T 23,
  T 8,
  T 1,
  T 5,
  T 6,
  T 3,
  T 8,
  T 2,
  W 115 (N 41538374868278621028243970729056683 2 [(L 2,1),(L 23,1),(L 2957,1),(N 305379827294692189706400220031 17 [(L 2,1),(L 5,1),(N 802971971 7 [(L 2,1),(L 5,1),(L 47,1),(L 643,1),(L 2657,1)],1),(N 38031193905109819793 3 [(L 2,4),(L 7,1),(N 339564231295623391 3 [(L 2,1),(L 3,1),(L 5,1),(L 7,1),(L 37,1),(N 43701960269707 2 [(L 2,1),(L 3,1),(N 7283660044951 3 [(L 2,1),(L 3,5),(L 5,2),(N 599478193 5 [(L 2,4),(L 3,3),(N 1387681 43 [(L 2,5),(L 3,1),(L 5,1),(L 7,2),(L 59,1)],1)],1)],1)],1)],1)],1)],1)]),
  T 24,
  T 12,
  W 69 (N 590295810358801625297 3 [(L 2,4),(N 36893488147425101581 10 [(L 2,2),(L 3,1),(L 5,1),(N 614891469123751693 2 [(L 2,2),(L 3,1),(L 89,1),(L 137,1),(N 4202489605537 7 [(L 2,5),(L 3,3),(L 283,1),(N 17187253 5 [(L 2,2),(L 3,1),(N 1432271 7 [(L 2,1),(L 5,1),(L 7,2),(L 37,1),(L 79,1)],1)],1)],1)],1)],1)]),
  T 14,
  T 12,
  T 1,
  T 10,
  T 23,
  T 4,
  T 12,
  T 17,
  T 10,
  T 7,
  T 4,
  T 26,
  W 43 (N 8796189536879 19 [(L 2,1),(L 17,1),(L 29,1),(L 89,1),(L 167,1),(N 600221 2 [(L 2,2),(L 5,1),(L 30011,1)],1)]),
  T 8,
  T 4,
  T 1,
  T 18,
  T 3,
  T 13,
  T 18,
  T 7,
  T 7,
  T 8,
  W 37 (N 137535704477 2 [(L 2,2),(L 53,1),(L 1721,1),(N 376963 2 [(L 2,1),(L 3,1),(L 62827,1)],1)]),
  T 11,
  T 4,
  T 9,
  T 1,
  T 22,
  T 4]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def rs13954 : List Row := [
  T 12,
  T 6,
  T 2,
  T 12,
  T 12,
  T 2,
  T 23,
  T 3,
  T 8,
  T 14,
  W 35 (N 34456753853 2 [(L 2,2),(L 1291,1),(N 6672493 5 [(L 2,2),(L 3,2),(L 73,1),(L 2539,1)],1)]),
  T 4,
  T 8,
  T 17,
  T 26,
  T 7,
  W 44 (N 17592283018117 6 [(L 2,2),(L 3,5),(N 18099056603 2 [(L 2,1),(L 11,1),(L 53,1),(L 151,1),(N 102797 2 [(L 2,2),(L 31,1),(L 829,1)],1)],1)]),
  T 26,
  .except,
  W 36 (N 68816603689 38 [(L 2,3),(L 3,1),(L 7,1),(N 409622641 11 [(L 2,4),(L 3,1),(L 5,1),(L 7,1),(L 23,1),(L 10601,1)],1)]),
  T 8,
  T 1,
  W 34 (N 17277065837 2 [(L 2,2),(N 4319266459 2 [(L 2,1),(L 3,1),(L 13,1),(N 55375211 6 [(L 2,1),(L 5,1),(L 11,1),(L 29,1),(L 17359,1)],1)],1)]),
  T 7,
  T 5,
  T 2,
  T 18,
  T 7,
  T 24,
  T 13,
  T 2,
  W 52 (N 4503599724441707 2 [(L 2,1),(L 7,3),(N 124351 6 [(L 2,1),(L 3,1),(L 5,2),(L 829,1)],1),(N 52794221 10 [(L 2,2),(L 5,1),(N 2639711 21 [(L 2,1),(L 5,1),(L 23,2),(L 499,1)],1)],1)]),
  T 4,
  T 2,
  T 18,
  T 3,
  T 1,
  T 21,
  T 7,
  T 8,
  T 8,
  T 18,
  T 11,
  T 20,
  T 4,
  T 10,
  T 11,
  T 3]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def rs14002 : List Row := [
  T 16,
  W 138 (N 348449143727040986586495598010130744656989 6 [(L 2,2),(L 3,1),(L 13,2),(L 23,1),(L 47,1),(N 158944592416183143021973407452980541 2 [(L 2,2),(L 5,1),(L 7,1),(L 37,1),(L 167,1),(N 183738229043283868196394940759 3 [(L 2,1),(L 3,1),(L 67,1),(L 491,1),(N 930876316195417354147769 3 [(L 2,3),(L 83,1),(L 617,1),(N 2272159097155438661 3 [(L 2,2),(L 5,1),(L 13,2),(L 443,1),(N 1517463700399 3 [(L 2,1),(L 3,6),(L 23,1),(L 127,1),(N 356311 3 [(L 2,1),(L 3,2),(L 5,1),(L 37,1),(L 107,1)],1)],1)],1)],1)],1)],1)]),
  T 19,
  T 4,
  T 12,
  T 2,
  W 34 (N 17277512509 2 [(L 2,2),(L 3,2),(L 23,1),(N 20866561 31 [(L 2,9),(L 3,1),(L 5,1),(L 11,1),(L 13,1),(L 19,1)],1)]),
  T 3,
  T 1,
  T 22,
  T 3,
  T 16,
  T 12,
  T 10,
  T 19,
  T 4,
  T 9,
  W 54 (N 18014398606999579 2 [(L 2,1),(L 3,1),(L 7,1),(L 19,1),(L 2243,1),(N 10064393377 5 [(L 2,5),(L 3,1),(N 104837431 3 [(L 2,1),(L 3,1),(L 5,1),(L 307,1),(L 11383,1)],1)],1)]),
  W 30 (N 1171608869 2 [(L 2,2),(L 23,1),(L 79,1),(N 161201 3 [(L 2,4),(L 5,2),(L 13,1),(L 31,1)],1)]),
  T 3,
  T 1,
  T 13,
  T 3,
  T 7,
  T 5,
  T 9,
  T 3,
  T 16,
  T 8,
  W 57 (N 144115188173499197 2 [(L 2,2),(L 83,1),(L 2699,1),(N 160830638047 6 [(L 2,1),(L 3,3),(L 13,1),(L 28771,1),(L 7963,1)],1)]),
  T 18,
  T 11,
  T 9,
  T 1,
  T 6,
  T 12,
  T 17,
  W 42 (N 4398144476107 2 [(L 2,1),(L 3,1),(N 733024079351 7 [(L 2,1),(L 5,2),(L 35423,1),(N 413869 2 [(L 2,2),(L 3,1),(L 7,1),(L 13,1),(L 379,1)],1)],1)]),
  T 26,
  T 8,
  T 8,
  W 49 (N 562950051344327 5 [(L 2,1),(L 19,1),(L 967,1),(L 8429,1),(N 1817539 2 [(L 2,1),(L 3,1),(L 17,1),(L 103,1),(L 173,1)],1)]),
  T 2,
  T 4,
  T 24,
  T 13,
  T 6,
  T 4]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def rs14050 : List Row := [
  T 4,
  T 17,
  T 22,
  T 7,
  T 12,
  T 1,
  T 7,
  T 8,
  T 9,
  T 14,
  T 3,
  T 12,
  T 1,
  W 46 (N 70368842422817 3 [(L 2,5),(L 7,1),(L 127,1),(L 137,1),(N 18055441 14 [(L 2,4),(L 3,3),(L 5,1),(L 13,1),(L 643,1)],1)]),
  T 2,
  T 20,
  W 28 (N 366975197 2 [(L 2,2),(L 7,1),(L 19,1),(N 689803 5 [(L 2,1),(L 3,1),(N 114967 3 [(L 2,1),(L 3,3),(L 2129,1)],1)],1)]),
  T 1,
  T 6,
  W 28 (N 367017317 2 [(L 2,2),(N 91754329 11 [(L 2,3),(L 3,1),(N 3823097 3 [(L 2,3),(L 17,1),(L 28111,1)],1)],1)]),
  W 112 (N 5192296858534827628530496426639957 2 [(L 2,2),(L 3,1),(L 673,1),(L 2647,1),(N 949423641659 2 [(L 2,1),(L 47,1),(L 491,1),(L 1499,1),(L 13723,1)],1),(N 255828674623747 2 [(L 2,1),(L 3,1),(L 7,1),(L 1907,1),(N 3194105359 3 [(L 2,1),(L 3,1),(L 23,1),(N 23145691 3 [(L 2,1),(L 3,1),(L 5,1),(L 199,1),(L 3877,1)],1)],1)],1)]),
  T 2,
  T 3,
  T 4,
  T 5,
  T 10,
  T 15,
  T 8,
  T 5,
  T 21,
  T 6,
  W 40 (N 1099610209637 2 [(L 2,2),(L 17,1),(L 257,1),(N 62921161 11 [(L 2,3),(L 3,2),(L 5,1),(L 19,1),(L 9199,1)],1)]),
  T 16,
  T 17,
  T 2,
  T 8,
  T 1,
  T 9,
  T 7,
  T 20,
  T 12,
  T 6,
  W 31 (N 2246346539 2 [(L 2,1),(L 179,1),(L 313,1),(L 20047,1)]),
  T 8,
  W 32 (N 4393844249 3 [(L 2,3),(N 549230531 2 [(L 2,1),(L 5,1),(L 19,1),(N 2890687 3 [(L 2,1),(L 3,1),(L 23,1),(L 20947,1)],1)],1)]),
  T 6,
  T 2,
  T 8]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def rs14098 : List Row := [
  T 12,
  T 2,
  T 7,
  T 11,
  T 21,
  W 37 (N 137537886683 5 [(L 2,1),(L 7,1),(L 31,1),(L 41,1),(L 619,1),(L 12487,1)]),
  T 14,
  T 24,
  T 8,
  T 2,
  T 11,
  W 39 (N 549854803373 2 [(L 2,2),(L 7,1),(L 373,1),(L 571,1),(N 92203 2 [(L 2,1),(L 3,1),(L 11,2),(L 127,1)],1)]),
  T 12,
  T 6,
  T 15,
  T 7,
  W 60 (N 1152921504705611461 2 [(L 2,2),(L 3,1),(L 5,1),(N 19215358411760191 3 [(L 2,1),(L 3,2),(L 5,1),(N 406267 3 [(L 2,1),(L 3,1),(L 7,1),(L 17,1),(L 569,1)],1),(N 525526273 5 [(L 2,8),(L 3,3),(N 76031 7 [(L 2,1),(L 5,1),(L 7603,1)],1)],1)],1)]),
  T 1,
  T 26,
  T 3,
  W 40 (N 1099610729857 5 [(L 2,7),(L 3,3),(N 318174401 3 [(L 2,6),(L 5,2),(N 198859 2 [(L 2,1),(L 3,1),(L 11,1),(L 23,1),(L 131,1)],1)],1)]),
  T 2,
  T 26,
  T 3,
  T 12,
  W 33 (N 8689205687 5 [(L 2,1),(L 7,1),(L 41,1),(N 15137989 2 [(L 2,2),(L 3,1),(L 601,1),(L 2099,1)],1)]),
  W 31 (N 2246797019 2 [(L 2,1),(L 61,1),(L 173,1),(N 106453 6 [(L 2,2),(L 3,2),(L 2957,1)],1)]),
  T 4,
  T 12,
  T 1,
  W 67 (N 147573952589775275819 2 [(L 2,1),(L 47,1),(N 197599 3 [(L 2,1),(L 3,1),(L 32933,1)],1),(N 7945058759653 5 [(L 2,2),(L 3,2),(L 7,1),(L 43,1),(L 311,1),(N 2357587 3 [(L 2,1),(L 3,7),(L 7,2),(L 11,1)],1)],1)]),
  T 27,
  T 16,
  T 5,
  T 18,
  T 4,
  T 1,
  T 9,
  T 3,
  T 7,
  T 20,
  T 22,
  T 19,
  T 3,
  T 8,
  W 74 (N 18889465931478679830199 3 [(L 2,1),(L 3,1),(L 23,1),(L 431,1),(L 809,1),(L 11969,1),(N 32798722921 21 [(L 2,3),(L 3,1),(L 5,1),(L 31,1),(N 8816861 2 [(L 2,2),(L 5,1),(L 13,1),(L 33911,1)],1)],1)]),
  W 39 (N 549855296453 2 [(L 2,2),(L 7,1),(L 11,1),(N 1785244469 2 [(L 2,2),(L 7,1),(L 41,1),(N 1555091 2 [(L 2,1),(L 5,1),(N 155509 2 [(L 2,2),(L 3,1),(L 12959,1)],1)],1)],1)]),
  W 36 (N 68819015731 3 [(L 2,1),(L 3,1),(L 5,1),(N 2293967191 6 [(L 2,1),(L 3,1),(L 5,1),(L 277,1),(N 276049 13 [(L 2,4),(L 3,5),(L 71,1)],1)],1)])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def rs14146 : List Row := [
  T 1,
  T 2,
  T 14,
  T 7,
  T 4,
  T 1,
  T 18,
  T 8,
  T 8,
  T 10,
  T 3,
  T 15,
  T 4,
  T 10,
  W 50 (N 1125900006395729 3 [(L 2,4),(L 269,1),(L 6577,1),(N 39774041 6 [(L 2,3),(L 5,1),(L 107,1),(L 9293,1)],1)]),
  W 32 (N 4394788681 11 [(L 2,3),(L 3,1),(L 5,1),(N 36623239 3 [(L 2,1),(L 3,1),(L 151,1),(L 40423,1)],1)]),
  T 4,
  T 13,
  T 23,
  W 60 (N 1152921504706329541 6 [(L 2,2),(L 3,1),(L 5,1),(L 7,1),(L 13,1),(L 31,1),(L 521,1),(N 13073975899 3 [(L 2,1),(L 3,1),(L 31,1),(L 6709,1),(L 10477,1)],1)]),
  T 16,
  W 37 (N 137538788987 2 [(L 2,1),(L 3001,1),(N 22915493 2 [(L 2,2),(N 5728873 5 [(L 2,3),(L 3,1),(N 238703 5 [(L 2,1),(L 41,2),(L 71,1)],1)],1)],1)]),
  T 6,
  T 8,
  T 4,
  T 14,
  T 19,
  T 4,
  T 4,
  T 6,
  T 2,
  T 4,
  T 12,
  T 5,
  T 15,
  T 7,
  T 1,
  T 5,
  T 22,
  T 19,
  T 21,
  T 1,
  T 6,
  T 8,
  W 37 (N 137539114253 2 [(L 2,2),(L 59,1),(L 599,1),(N 972943 3 [(L 2,1),(L 3,1),(L 167,1),(L 971,1)],1)]),
  T 2,
  T 18,
  T 27]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def rs14194 : List Row := [
  W 32 (N 4395255499 2 [(L 2,1),(L 3,2),(L 653,1),(N 373937 3 [(L 2,4),(L 23371,1)],1)]),
  T 6,
  T 3,
  W 55 (N 36028797118969121 3 [(L 2,5),(L 5,1),(L 17891,1),(N 12586215527 5 [(L 2,1),(L 23,1),(N 273613381 2 [(L 2,2),(L 3,1),(L 5,1),(N 4560223 3 [(L 2,1),(L 3,1),(L 47,1),(L 103,1),(L 157,1)],1)],1)],1)]),
  T 8,
  T 1,
  T 7,
  T 12,
  T 4,
  T 13,
  T 3,
  T 19,
  T 1,
  T 9,
  T 14,
  T 8,
  T 20,
  T 2,
  T 7,
  T 11,
  T 12,
  T 1,
  T 15,
  T 12,
  T 13,
  W 134 (N 21778071482940061661655974875633264733839 11 [(L 2,1),(L 3,1),(L 971,1),(L 5641,1),(L 9521,1),(N 69600165739235296144304825183 5 [(L 2,1),(L 1543,1),(L 2969,1),(N 16242881 3 [(L 2,6),(L 5,1),(L 193,1),(L 263,1)],1),(N 189961 13 [(L 2,3),(L 3,1),(L 5,1),(L 1583,1)],1),(N 2461935353 3 [(L 2,3),(N 307741919 7 [(L 2,1),(L 11,1),(L 149,1),(L 269,1),(L 349,1)],1)],1)],1)]),
  T 3,
  T 11,
  T 4,
  W 49 (N 562950053879537 3 [(L 2,4),(L 337,1),(N 628781 2 [(L 2,2),(L 5,1),(L 149,1),(L 211,1)],1),(N 166043 2 [(L 2,1),(L 61,1),(L 1361,1)],1)]),
  T 2,
  T 24,
  T 1,
  T 1,
  W 34 (N 17280611099 2 [(L 2,1),(L 53,1),(N 163024633 5 [(L 2,3),(L 3,2),(N 2264231 7 [(L 2,1),(L 5,1),(L 17,1),(L 19,1),(L 701,1)],1)],1)]),
  T 3,
  T 1,
  W 42 (N 4398147182059 2 [(L 2,1),(L 3,1),(L 7,1),(L 43,1),(N 2435297443 2 [(L 2,1),(L 3,1),(L 31,1),(L 181,1),(N 72337 7 [(L 2,4),(L 3,1),(L 11,1),(L 137,1)],1)],1)]),
  T 2,
  T 4,
  T 9,
  T 9,
  T 6,
  T 12,
  T 8,
  T 1,
  T 3,
  W 32 (N 4395922241 3 [(L 2,6),(L 5,1),(L 313,1),(L 43889,1)])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def rs14242 : List Row := [
  T 8,
  T 6,
  T 10]

end A231577Certificate
open A231577Certificate

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_OeisA231577_conjecture_R1_H1_R1_H2_R1.H2 := by
  intro n hl hr
  by_cases he : n ∈ gaps
  · simp only [gaps,List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have e5536base : Nat.Prime 0x9e4da99a78e83 := cert_sound (c := N 2784902322294403 2 [(L 2,1),(L 3,1),(L 23,1),(N 103123 3 [(L 2,1),(L 3,2),(L 17,1),(L 337,1)],1),(N 195693023 7 [(L 2,1),(L 7,1),(L 89,1),(N 157057 10 [(L 2,7),(L 3,1),(L 409,1)],1)],1)]) (f := 32) (by decide +kernel)
      have e5536_0 : Nat.Prime 0x4a9ef774c1b1e2602dc2bcff := Hex.ECPP.compact_sound 0x4a9ef774c1b1e2602dc2bcff 0x0 0x1456733da8036b3cb7178cdc 0x342db723a58dd1942b595b82 0x9e4da99a78e83 e5536base (by decide +kernel)
      have e5536_1 : Nat.Prime 0x21dffa12235dce4aecd1eb49c587536fb5 := Hex.ECPP.compact_sound 0x21dffa12235dce4aecd1eb49c587536fb5 0x0 0xc456d930062362ef359544e63ab5a22a1 0x183192d4a9add68378334fac71e95e6d38 0x4a9ef774c1b1e2602dc2bcff e5536_0 (by decide +kernel)
      have e5536_2 : Nat.Prime 0x165685405e7f6959ab026d3274fb7d79d1e8dcf8cfbb701d := Hex.ECPP.compact_sound 0x165685405e7f6959ab026d3274fb7d79d1e8dcf8cfbb701d 0x0 0xc23da3b5b290c3946747c9cb1f1dd7c3fb8999ae922079a 0x9b4a155d9146cfa9d90bdad4fa618c2e24c655cd52a556e 0x21dffa12235dce4aecd1eb49c587536fb5 e5536_1 (by decide +kernel)
      have e5536_3 : Nat.Prime 0x400000000000000000000000000000000000000000000000d82217 := Hex.ECPP.compact_sound 0x400000000000000000000000000000000000000000000000d82217 0x0 0x1b410ba647fef3bdad82311dbc35e88a5fcd57f45fbd4bbdd7d62 0x2a467461fc982478926cb5296b307752b45ff41629356ad60c735f 0x165685405e7f6959ab026d3274fb7d79d1e8dcf8cfbb701d e5536_2 (by decide +kernel)
      exact OMA.R_OeisA231577_conjecture_R1.pos_of 5536 214 (by decide) (by decide) e5536_3
    · have e6042base : Nat.Prime 0x1b29a051498769 := cert_sound (c := N 7645592906467177 5 [(L 2,3),(L 3,1),(N 318566371102799 7 [(L 2,1),(L 7,2),(L 13,1),(L 79,1),(N 3165216413 2 [(L 2,2),(L 43,1),(L 67,1),(L 349,1),(L 787,1)],1)],1)]) (f := 32) (by decide +kernel)
      have e6042_0 : Nat.Prime 0xbcf071e81539b8a0bf1 := Hex.ECPP.compact_sound 0xbcf071e81539b8a0bf1 0x0 0x56277c57f532e126602 0x4920d922d90e1ca3477 0x1b29a051498769 e6042base (by decide +kernel)
      have e6042_1 : Nat.Prime 0x7f50c1b15439dacd95f2ce9 := Hex.ECPP.compact_sound 0x7f50c1b15439dacd95f2ce9 0x0 0x4fea8beefd98d6dcf7f4662 0x5e47c9505c11cb843478f96 0xbcf071e81539b8a0bf1 e6042_0 (by decide +kernel)
      have e6042_2 : Nat.Prime 0x68728dd7526c9c2654a0d2f14695f40899b8fcf := Hex.ECPP.compact_sound 0x68728dd7526c9c2654a0d2f14695f40899b8fcf 0x0 0x4a155757e3869e81a3a1ff7437f4a802fa365f4 0x48568c423638b2d9976134c4282e2857d2b6684 0x7f50c1b15439dacd95f2ce9 e6042_1 (by decide +kernel)
      have e6042_3 : Nat.Prime 0xa2ca8b129977475fbde680217db3200b9396f0239 := Hex.ECPP.compact_sound 0xa2ca8b129977475fbde680217db3200b9396f0239 0x0 0x4840fdfe907ba73e24d0a3bfe99295e5484c99d8e 0x6e0a625878a086ade4aa805c7204c62c593f17718 0x68728dd7526c9c2654a0d2f14695f40899b8fcf e6042_2 (by decide +kernel)
      have e6042_4 : Nat.Prime 0x220643cca9e0d16b2a4baa722ffffd2dfbcc3c4e1ee8abb := Hex.ECPP.compact_sound 0x220643cca9e0d16b2a4baa722ffffd2dfbcc3c4e1ee8abb 0x0 0x106ab8a0f99cd40f591e5dac8e7807051cb12ab44060535 0xbfc35970f5bc4f16b44f6206022961b758428d89cc73a3 0xa2ca8b129977475fbde680217db3200b9396f0239 e6042_3 (by decide +kernel)
      have e6042_5 : Nat.Prime 0x88190f32a78345aca92ea9ca4361c27ecab34a3a31ae1b5 := Hex.ECPP.compact_sound 0x88190f32a78345aca92ea9ca4361c27ecab34a3a31ae1b5 0x88190f32a78345aca92ea9ca4361c27ecab34a3a0067e12 0x38f09bdf134dad8328fcbe1639a3e68b19b87ee8f0185e 0x51278e95ab28cea1ba748c2c39adcd8f9535ce900ffd6a6 0x220643cca9e0d16b2a4baa722ffffd2dfbcc3c4e1ee8abb e6042_4 (by decide +kernel)
      have e6042_6 : Nat.Prime 0x1d65dab786ed43e13050d57ab117101b7cf074ec31722c111019 := Hex.ECPP.compact_sound 0x1d65dab786ed43e13050d57ab117101b7cf074ec31722c111019 0x1ac918c098f03b2e0ef752429726feb1c635e59761105d30c0cb 0xbfb2420ab51930f4f50ea5975906ab89af9ba1949d46da84320 0x1d4cd68b2f361cde12ded5cf9e84cd64af9057b6b09980971920 0x88190f32a78345aca92ea9ca4361c27ecab34a3a31ae1b5 e6042_5 (by decide +kernel)
      have e6042_7 : Nat.Prime 0x33b9e7064b78191f89733a9f10f74541acf8d95123319fbd3a2ec07 := Hex.ECPP.compact_sound 0x33b9e7064b78191f89733a9f10f74541acf8d95123319fbd3a2ec07 0x0 0x7cb03c564103a90c1a61834fdaaf17fd205f7746c8c72a3f9ca39f 0xd1fb467ba8e9dfde9f9c4563f86ccd7c9f865461cc2184d60a472 0x1d65dab786ed43e13050d57ab117101b7cf074ec31722c111019 e6042_6 (by decide +kernel)
      have e6042_8 : Nat.Prime 0x200000000000000000000000000000023aa9648f777da0bc1b605afa19d0cf := Hex.ECPP.compact_sound 0x200000000000000000000000000000023aa9648f777da0bc1b605afa19d0cf 0x0 0x45bb519968e85f1ed6e023848e42eca688f9c9b952fd264917c7472fb4122 0x1f3010768672d75cff54d91da69fd47832aa62f23f20d5870e502d1a77774e 0x33b9e7064b78191f89733a9f10f74541acf8d95123319fbd3a2ec07 e6042_7 (by decide +kernel)
      have e6042_9 : Nat.Prime 0x2000000000000000000000000000000000000000000000000000000010013f1 := Hex.ECPP.compact_sound 0x2000000000000000000000000000000000000000000000000000000010013f1 0x118b05f25a07c7e66f5d90c67d204f2e52959a376e6589e8dd9486d67fe66cc 0xb3e1db9887714a52805d403c481523077dccde3792960058e26eda3a9439c9 0x5b7b896e6f08dc2f752f3395dabdd7c51b41a36a60761e608458e81bc96a06 0x200000000000000000000000000000023aa9648f777da0bc1b605afa19d0cf e6042_8 (by decide +kernel)
      exact OMA.R_OeisA231577_conjecture_R1.pos_of 6042 249 (by decide) (by decide) e6042_9
    · have e6235base : Nat.Prime 0xa99f1e7d13092d := cert_sound (c := N 47744224360335661 6 [(L 2,2),(L 3,1),(L 5,1),(N 795737072672261 2 [(L 2,2),(L 5,1),(L 3259,1),(L 22111,1),(N 552137 3 [(L 2,3),(L 13,1),(L 5309,1)],1)],1)]) (f := 32) (by decide +kernel)
      have e6235_0 : Nat.Prime 0x717e0e51a4c41bb5684014dad := Hex.ECPP.compact_sound 0x717e0e51a4c41bb5684014dad 0x0 0xcfa2e722e3905525f4b2616 0x6e9b7e99aefaca3f1cc6650b8 0xa99f1e7d13092d e6235base (by decide +kernel)
      have e6235_1 : Nat.Prime 0x75fc1f5a6e4868916f882e8c1f129a5 := Hex.ECPP.compact_sound 0x75fc1f5a6e4868916f882e8c1f129a5 0x75fc1f5a6e4868916f882e8c1f129a4 0x2bf284dc6933643e32eeffe3272a2c2 0xa532eb9396aa88f52570b4e1deacc8 0x717e0e51a4c41bb5684014dad e6235_0 (by decide +kernel)
      have e6235_2 : Nat.Prime 0x7158f51e743dfdbe4652f9bdebb05d8e31d5 := Hex.ECPP.compact_sound 0x7158f51e743dfdbe4652f9bdebb05d8e31d5 0x2b58d285066cbe05734201f62eade2d3f47e 0x139449509faa83f0618903e5f490c2681dfd 0xe8159e2e50ddd34bbdf9812034e5cde946b 0x75fc1f5a6e4868916f882e8c1f129a5 e6235_1 (by decide +kernel)
      have e6235_3 : Nat.Prime 0x5a7eafdd02d34542bb1a83b3196f8fcde9500d3065f31 := Hex.ECPP.compact_sound 0x5a7eafdd02d34542bb1a83b3196f8fcde9500d3065f31 0x4e436b3d740d7010a9359a9b36b420f6abd495188c348 0xc3157ee52250cf5e473acacb8a371d65ccc8a502033b 0x474d2aadd3e30f329220daf1168b80b83323b2683a9f1 0x7158f51e743dfdbe4652f9bdebb05d8e31d5 e6235_2 (by decide +kernel)
      have e6235_4 : Nat.Prime 0x41d103878d7e07ef787458a93061ed5bdfb90bda2e09732d := Hex.ECPP.compact_sound 0x41d103878d7e07ef787458a93061ed5bdfb90bda2e09732d 0x0 0x1e23d50c15f8f13eac8a1ecd82462395c9806cd74a2f1d01 0x8eb16d7ed4e9f45410b28b2d5d0d586a24349d93790e5f8 0x5a7eafdd02d34542bb1a83b3196f8fcde9500d3065f31 e6235_3 (by decide +kernel)
      have e6235_5 : Nat.Prime 0x43465258e186a579a09c37d96449474b7d2ac63855f7983d0721185 := Hex.ECPP.compact_sound 0x43465258e186a579a09c37d96449474b7d2ac63855f7983d0721185 0x1719a9efc6b50587131b9de369f866a7a0635e6599e7312ab57361e 0x1a6c4761a432b2c87ee4d62a360b94ac6a4cf91ffc020420266a5c2 0x79ccf34a8b1667b8d9d6df4dc0143d0eb7d50a3d9949a26a1c2184 0x41d103878d7e07ef787458a93061ed5bdfb90bda2e09732d e6235_4 (by decide +kernel)
      have e6235_6 : Nat.Prime 0x2e2f870884d4301a40033f577e9956eed090587ff228b6004f2131dbab := Hex.ECPP.compact_sound 0x2e2f870884d4301a40033f577e9956eed090587ff228b6004f2131dbab 0x2e2f870884d4301a40033f577e9956eed09058722e68beb2755391dbab 0x212ddc5f6819ddf1c71ea83995607b748004c194820270cfd9dc5e9917 0x2bb926bae2b84dd997683d6ac740881be98dd471d8f215e7251109a8ee 0x43465258e186a579a09c37d96449474b7d2ac63855f7983d0721185 e6235_5 (by decide +kernel)
      have e6235_7 : Nat.Prime 0x4000000000000000000000000000000000000000000000000000000111b29f := Hex.ECPP.compact_sound 0x4000000000000000000000000000000000000000000000000000000111b29f 0x25697a023520506b311d62778716288a00bca4011eed21007c36883894ce06 0x1f3a0265b7f4f2e1472e49cb6b6b8120278c9da847c64abe13d49d61b8f8f3 0x5f36dc03b01f7babf2340bc8948d337a37744cb8a3245b5ac52258c1198be 0x2e2f870884d4301a40033f577e9956eed090587ff228b6004f2131dbab e6235_6 (by decide +kernel)
      exact OMA.R_OeisA231577_conjecture_R1.pos_of 6235 246 (by decide) (by decide) e6235_7
    · have e6631base : Nat.Prime 0x13f179df25ea59 := cert_sound (c := N 5613530294643289 11 [(L 2,3),(L 3,1),(L 31,1),(L 2879,1),(L 3947,1),(N 663979 2 [(L 2,1),(L 3,1),(L 7,1),(L 15809,1)],1)]) (f := 32) (by decide +kernel)
      have e6631_0 : Nat.Prime 0xa3c42c2f2d46c58ed41 := Hex.ECPP.compact_sound 0xa3c42c2f2d46c58ed41 0x0 0x5fe126a4df58f00c3b4 0x6974c8d09839755f09 0x13f179df25ea59 e6631base (by decide +kernel)
      have e6631_1 : Nat.Prime 0xa3c42c2f2c76b0b9ea75 := Hex.ECPP.compact_sound 0xa3c42c2f2c76b0b9ea75 0x0 0xd9017c5fb8a665bfba0 0x1f2fdf53c1ef7cd1ae77 0xa3c42c2f2d46c58ed41 e6631_0 (by decide +kernel)
      have e6631_2 : Nat.Prime 0x5859d9a4697961eb93ec88d2b616c285e81 := Hex.ECPP.compact_sound 0x5859d9a4697961eb93ec88d2b616c285e81 0x1 0x394f359f97372e830f3fba6d4531caecb98 0x4ee9b44a261bba997fc0de026635c48864 0xa3c42c2f2c76b0b9ea75 e6631_1 (by decide +kernel)
      have e6631_3 : Nat.Prime 0x6448cbed39b9a752b7679b951eea7ba01a1de9461 := Hex.ECPP.compact_sound 0x6448cbed39b9a752b7679b951eea7ba01a1de9461 0x1 0x1f5940ebea898a7fcd23ed0720dca8a5dcb0d866a 0x520d5334776d4e023bbf052728483607ca4647fee 0x5859d9a4697961eb93ec88d2b616c285e81 e6631_2 (by decide +kernel)
      have e6631_4 : Nat.Prime 0x1c44a6d397b6f1b217b151fb168f7884080b0d802079562ff7 := Hex.ECPP.compact_sound 0x1c44a6d397b6f1b217b151fb168f7884080b0d802079562ff7 0x1213bd907cd34cee148eb94c6885a267ac9da3466c4ea5398d 0x17fda9b8210b7eed47c8070c63e80313681c058b20935cf87e 0xd47c0a1ee51fb06a652c0f059190156fa0f21d036e7cb382 0x6448cbed39b9a752b7679b951eea7ba01a1de9461 e6631_3 (by decide +kernel)
      have e6631_5 : Nat.Prime 0x12a966c51d2ee926ada12406c6d68cddc0cff37e9836d422ece53a9226a83a7 := Hex.ECPP.compact_sound 0x12a966c51d2ee926ada12406c6d68cddc0cff37e9836d422ece53a9226a83a7 0x12a966c51d2ee926ada12406c6d68cddc0cff37e9836d422ece53a91f562004 0xcc80283c396e471900de6bab8f0c1ae4769fadffea23346795d41863c9b87d 0x6815e82d10d07b45a85f5faee25607b9d3cdb5007841c52b109ba4885fa9c3 0x1c44a6d397b6f1b217b151fb168f7884080b0d802079562ff7 e6631_4 (by decide +kernel)
      have e6631_6 : Nat.Prime 0x2354c8cee11d9ba42773eae2aa1f931c60d291c1e16b98fe12aae88eeedb1f98d5c159 := Hex.ECPP.compact_sound 0x2354c8cee11d9ba42773eae2aa1f931c60d291c1e16b98fe12aae88eeedb1f98d5c159 0x0 0x11be2c496426ce77cb507f29a88ae24a7cd0735b33b4393705f103e098811475582a22 0xc89685badf98a0b95959c2faa2c0048cf3723d53bd0b50f4fc003a45906859fb4b4b1 0x12a966c51d2ee926ada12406c6d68cddc0cff37e9836d422ece53a9226a83a7 e6631_5 (by decide +kernel)
      have e6631_7 : Nat.Prime 0x34adfe87561854f685d428f57e1004c3f289657f3307f18f60b6d92a5a6bd9574807b273a6c0b5 := Hex.ECPP.compact_sound 0x34adfe87561854f685d428f57e1004c3f289657f3307f18f60b6d92a5a6bd9574807b273a6c0b5 0x34adfe87561854f685d428f57e1004c3f289657f3307f18f60b6d92a5a6bd9574807b1a986c0b5 0x89cde73aa8310476edd70e12075a21d2a91dedcbbdc24d8d322a44bc7fd7e950f353d11cf47b7 0x139a91fc1455676ee5f10b2b9656fbe0942f1abf9128a0f2d4ac95cbd1673e6c6e40066b5c852c 0x2354c8cee11d9ba42773eae2aa1f931c60d291c1e16b98fe12aae88eeedb1f98d5c159 e6631_6 (by decide +kernel)
      have e6631_8 : Nat.Prime 0x44a2ee8f3e7965bacdefa379924648e578e169a08d061a50af0f607ae5811249d4160c315ebbc345ed := Hex.ECPP.compact_sound 0x44a2ee8f3e7965bacdefa379924648e578e169a08d061a50af0f607ae5811249d4160c315ebbc345ed 0xdc3bff74dd9cda00000 0x20f766671a71f88872918c4627151a5672a8b2538eec1e288a22e367a10062d3e96430f9b9f0b95fc1 0x2b1aa8ccdc31b45e581cc9ac8cf22aac42e24e694360b1f39ec44efefd068feaa0cb5ee9149a312a21 0x34adfe87561854f685d428f57e1004c3f289657f3307f18f60b6d92a5a6bd9574807b273a6c0b5 e6631_7 (by decide +kernel)
      have e6631_9 : Nat.Prime 0x5fcb5269a616986e4ee9842d6d99de3f5cccc256d6a7ff7cbcc58c3b588a3d277fc07a573b5c2cd561255b := Hex.ECPP.compact_sound 0x5fcb5269a616986e4ee9842d6d99de3f5cccc256d6a7ff7cbcc58c3b588a3d277fc07a573b5c2cd561255b 0x5fcb5269a616986e4ee9842d6d99de3f5cccc256d6a7ff7cbcc58c3b588a3d277fc07a573b5a090401255b 0x51e96b7128359fdc95e91193ecf625032c639d32c78ab78c8c0af9691a2b18b5130465bf1eb3f9a11f5246 0x4569936c350f316d9fe22add55f9a6d8614db025da71a22058beb8bb1fb05e526d2c6783a23edd59ed39ec 0x44a2ee8f3e7965bacdefa379924648e578e169a08d061a50af0f607ae5811249d4160c315ebbc345ed e6631_8 (by decide +kernel)
      have e6631_10 : Nat.Prime 0x18c697fa0038efb24aebb16abc6f8fc94004b6a4a589283be2bba7e06b8fe536e0bd0a5069b58ea077c1c16cd815a0936dd := Hex.ECPP.compact_sound 0x18c697fa0038efb24aebb16abc6f8fc94004b6a4a589283be2bba7e06b8fe536e0bd0a5069b58ea077c1c16cd815a0936dd 0x0 0x1413c8ea85137ff1051c23e08f16578543a7a9f3d9e2c0eb0c8552f8b9be55e44c31cf08423092e3affeac3d6b7da05833d 0x17b8441d065d531afe4adc772c7d51b629f34e19e15f7d2a68490c7fbd27e9bd2af15576befccb1fd38367055943988d8a2 0x5fcb5269a616986e4ee9842d6d99de3f5cccc256d6a7ff7cbcc58c3b588a3d277fc07a573b5c2cd561255b e6631_9 (by decide +kernel)
      have e6631_11 : Nat.Prime 0x15fe632f44ac8afff4b40429b130c4d2f5dd6f265e96a68051423b3716e0476c9f2e2c6d2c40e6571e00045924361f9d0079613 := Hex.ECPP.compact_sound 0x15fe632f44ac8afff4b40429b130c4d2f5dd6f265e96a68051423b3716e0476c9f2e2c6d2c40e6571e00045924361f9d0079613 0x0 0x702c67bc5f138e2e50f5120e569bfc4ffbc77b46715758e48f4267d0a9ce552ef91815cce41a53b565beaff1469e157dddfc00 0x15d5a634e1b1bef30d36588d1f7aed4627ddd49395861e15aee498b5cd9f475d773d008b3b2c3230b8a93d3e3975b9f5dc82317 0x18c697fa0038efb24aebb16abc6f8fc94004b6a4a589283be2bba7e06b8fe536e0bd0a5069b58ea077c1c16cd815a0936dd e6631_10 (by decide +kernel)
      have e6631_12 : Nat.Prime 0x276276276276276276276276276276276276276276276276276276299374e1bb7cc4d54bfe497c33bad203240fde8ee2fa5928d593652b := Hex.ECPP.compact_sound 0x276276276276276276276276276276276276276276276276276276299374e1bb7cc4d54bfe497c33bad203240fde8ee2fa5928d593652b 0x276276276276276276276276276276276276276276276276276276299374e1bb7cc4d54bfe497c33bad203240fde8ee2fa5928cc9a852b 0x4770bbbb2780552d364177d80b91e5458e3b565a7b3bbfce2c94c035e8d03d541cdb8446acce632f5b2ea1e9003dede325254746a92b2 0x1ca4e709635cf1ba8ec1905c2f049ab2bc74ce7ba4ec98cd3dcb8968f167e1e1603485bd5fe9eb79835917a66bb8733897a95dbddcb8ac 0x15fe632f44ac8afff4b40429b130c4d2f5dd6f265e96a68051423b3716e0476c9f2e2c6d2c40e6571e00045924361f9d0079613 e6631_11 (by decide +kernel)
      have e6631_13 : Nat.Prime 0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000124480b := Hex.ECPP.compact_sound 0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000124480b 0x29703a6060f8e339960d98430c53e163eb4736be0ce2c16a9a91b982bf4fdfb6fc41bfd26780b6e2016f07c293a0c8d2a1b7d8a31074185 0x3ae1489fce1ef8500a95dbc0a94dfcf51417fd553fa224d9b3e96e2ee599b19e4c3242a4139b971fe94e86c55bee1547f1c1c5c6404919d 0x24381a59639fdc23fef38a054b50f22f6529cf568df33aacd645bb91b520da2a599636bd0972f3c5bbe6dba41ba7830af64cf587e1b0fb 0x276276276276276276276276276276276276276276276276276276299374e1bb7cc4d54bfe497c33bad203240fde8ee2fa5928d593652b e6631_12 (by decide +kernel)
      exact OMA.R_OeisA231577_conjecture_R1.pos_of 6631 442 (by decide) (by decide) e6631_13
    · have e7188base : Nat.Prime 0xa89b349a1fb := cert_sound (c := N 11586534744571 2 [(L 2,1),(L 3,1),(L 5,1),(L 313,1),(N 1233922763 2 [(L 2,1),(L 61,1),(L 439,1),(L 23039,1)],1)]) (f := 32) (by decide +kernel)
      have e7188_0 : Nat.Prime 0x1c6930857193ab04b9f := Hex.ECPP.compact_sound 0x1c6930857193ab04b9f 0x0 0x1c5d24e7236b8fa408b 0x1c3adccba5f5687d56b 0xa89b349a1fb e7188base (by decide +kernel)
      have e7188_1 : Nat.Prime 0xc3fde10bcf18ff586f71b59234141 := Hex.ECPP.compact_sound 0xc3fde10bcf18ff586f71b59234141 0x0 0x993d957ed58ecfcb0bfa051f95b06 0xa5130714b1078df356f9c3b8c490b 0x1c6930857193ab04b9f e7188_0 (by decide +kernel)
      have e7188_2 : Nat.Prime 0x5073225342018bb96301254b08521d6b7a19 := Hex.ECPP.compact_sound 0x5073225342018bb96301254b08521d6b7a19 0x0 0x4da396353f9fbafdfbe8c062ab96c61f862b 0x24ad70d0396d3a74bc41b415e45031af8815 0xc3fde10bcf18ff586f71b59234141 e7188_1 (by decide +kernel)
      have e7188_3 : Nat.Prime 0x31e397d116a27ea62d78ff92a12a2954811c472c9 := Hex.ECPP.compact_sound 0x31e397d116a27ea62d78ff92a12a2954811c472c9 0xb58c8d4fb8c7fa909264a63993b498595d92dca2 0x1003f340c97a844781d9d95ffc4ce5d629e952a2e 0x1c53e950b041da5772fb04ed2f81ec5746d67dc16 0x5073225342018bb96301254b08521d6b7a19 e7188_2 (by decide +kernel)
      have e7188_4 : Nat.Prime 0x1b5b0fa9ff7cd8dbfdae3919ab1a93939dd13a094384389b := Hex.ECPP.compact_sound 0x1b5b0fa9ff7cd8dbfdae3919ab1a93939dd13a094384389b 0x0 0x39b4d177c412f41547f5e0ce109cb65fcfec1f07064a47a 0xac40a5d2f50920b407ca1d5f99ec65562ad5e7070e63583 0x31e397d116a27ea62d78ff92a12a2954811c472c9 e7188_3 (by decide +kernel)
      have e7188_5 : Nat.Prime 0xb8a6a9bb7c8ab7ccf058016da0c5089c177b48310a034b08f := Hex.ECPP.compact_sound 0xb8a6a9bb7c8ab7ccf058016da0c5089c177b48310a034b08f 0x0 0x322c3f814131bb74a8097d6102add41d1dc11000812e3d16b 0x766d6e5bbc3021fc072fb42ff1522d4ff4e80eab2467a5570 0x1b5b0fa9ff7cd8dbfdae3919ab1a93939dd13a094384389b e7188_4 (by decide +kernel)
      have e7188_6 : Nat.Prime 0x94ae6a9fe876d2523f215fa3ec1f2798269fba35e390881e61cff268f := Hex.ECPP.compact_sound 0x94ae6a9fe876d2523f215fa3ec1f2798269fba35e390881e61cff268f 0x0 0x7b32e4b45bb9d45caf74825354d8acfc6398b0dde077321a486f4bf01 0x3c3936f76396af58d36abd733eec4fb70c0a2253e5be0e979cc50d991 0xb8a6a9bb7c8ab7ccf058016da0c5089c177b48310a034b08f e7188_5 (by decide +kernel)
      have e7188_7 : Nat.Prime 0xb455e1b31aadf094fc5734c07bceea2169caaf06553a0b8c00a7f934ae916fb := Hex.ECPP.compact_sound 0xb455e1b31aadf094fc5734c07bceea2169caaf06553a0b8c00a7f934ae916fb 0x0 0x19da786e91f8491bf12d51c6069c0e9c7d17413e9eaabe5f376e4f256df014a 0xba4cab9785c50ad681e5eecaeb61cb93f29d5506b78b9fb69cf15563e9d530 0x94ae6a9fe876d2523f215fa3ec1f2798269fba35e390881e61cff268f e7188_6 (by decide +kernel)
      have e7188_8 : Nat.Prime 0xb455e1b31aadf094fc5734c07bceea22c314cb8586dedb9d572df438df622ad7 := Hex.ECPP.compact_sound 0xb455e1b31aadf094fc5734c07bceea22c314cb8586dedb9d572df438df622ad7 0xb455e1b31aadf094fc5734c07bceea22c314cb8586dedb9d572df438dc4dc734 0x3d28eb0314b845aab88997b740886e05bcb2d81a4497f798cf637ead4fda83d8 0x107c20141e0c26a14af9e65d9ef742c182f93f233276a8e5006ee51d26afe163 0xb455e1b31aadf094fc5734c07bceea2169caaf06553a0b8c00a7f934ae916fb e7188_7 (by decide +kernel)
      have e7188_9 : Nat.Prime 0xa226f8e13b8d46c2f6a5a9bed3531d2722c96b2b2200a87be9bcb450e821ba693207 := Hex.ECPP.compact_sound 0xa226f8e13b8d46c2f6a5a9bed3531d2722c96b2b2200a87be9bcb450e821ba693207 0xa226f8e13b8d46c2f6a5a9bed3531d2722c96b2b2200a87be9bcb450e821b754ce64 0x47006fe7e9fa2bf1988d99b1e011e2dc246842f39fc5bd62bb47a18defc4a8773983 0x113432f3ca4cc04ac1a180150cfa7d83f5e1b60010b1da5795e214b83841c4ae08ee 0xb455e1b31aadf094fc5734c07bceea22c314cb8586dedb9d572df438df622ad7 e7188_8 (by decide +kernel)
      have e7188_10 : Nat.Prime 0x5b35ebfeb17f77cdaabd2f7b56dec06603a29fa9a575a5544b93bf4f92f874791fe60d := Hex.ECPP.compact_sound 0x5b35ebfeb17f77cdaabd2f7b56dec06603a29fa9a575a5544b93bf4f92f874791fe60d 0x0 0x1bcc6e4dc6e34e060565de3ef03517073071e61e0455a86447548688dcf7fda9545024 0x49733a25645bf646d1664e58f4fd98574ea357805d6ec74b06099501b48c819c9f1c45 0xa226f8e13b8d46c2f6a5a9bed3531d2722c96b2b2200a87be9bcb450e821ba693207 e7188_9 (by decide +kernel)
      have e7188_11 : Nat.Prime 0x3623bd9829735d287fbc535301cc2fcb8d6054918a3adc007865e4a6e4f11e8c4d76bf9a05 := Hex.ECPP.compact_sound 0x3623bd9829735d287fbc535301cc2fcb8d6054918a3adc007865e4a6e4f11e8c4d76bf9a05 0x1 0x204f5aa179120bec24b2ddba2b20be4e87b123576daa86bd7ed085e5ebfda2f20d6643108b 0x4a0f5116f0bcfa4dffd4ba8d1afe41af004ecebe86bc31f646a746052233694ef5a057c9d 0x5b35ebfeb17f77cdaabd2f7b56dec06603a29fa9a575a5544b93bf4f92f874791fe60d e7188_10 (by decide +kernel)
      have e7188_12 : Nat.Prime 0x80000000000000000000000000000000000000000000000000000000000000000000001694a51 := Hex.ECPP.compact_sound 0x80000000000000000000000000000000000000000000000000000000000000000000001694a51 0x7785ac54e3a0e05c642777ce8998450efdf6470de3f4cfd94f9b5eb3143609a08ad3f8e9c5181 0x1b1f33b54161d7c2c8fc6963fcc53a3ed76456ed580f92c6acbadf39d15a95bd393ae4ec7b59 0x27b558293b40c518a997f88e7666554c9572968bf7c5f0fdce6218198df3706281ab7641368b0 0x3623bd9829735d287fbc535301cc2fcb8d6054918a3adc007865e4a6e4f11e8c4d76bf9a05 e7188_11 (by decide +kernel)
      exact OMA.R_OeisA231577_conjecture_R1.pos_of 7188 307 (by decide) (by decide) e7188_12
    · have e8011base : Nat.Prime 0x214eea0a7719 := cert_sound (c := N 36622817720089 7 [(L 2,3),(L 3,1),(N 1525950738337 10 [(L 2,5),(L 3,1),(L 103,1),(L 4567,1),(L 33791,1)],1)]) (f := 32) (by decide +kernel)
      have e8011_0 : Nat.Prime 0x202c2301b87dfcfe98a73 := Hex.ECPP.compact_sound 0x202c2301b87dfcfe98a73 0x0 0x4e2b3c0cf578374bc19a 0x18885a5ffe6dfe6c3f0ef 0x214eea0a7719 e8011base (by decide +kernel)
      have e8011_1 : Nat.Prime 0x13507f1ec841a91904e82e6dc400197 := Hex.ECPP.compact_sound 0x13507f1ec841a91904e82e6dc400197 0x13507f1ec841a91904e82e6d92b9df4 0x11b961ab2f7a03cfd31725b8ef17faa 0xbe44678888e876cd1f257f791c2029 0x202c2301b87dfcfe98a73 e8011_0 (by decide +kernel)
      have e8011_2 : Nat.Prime 0x6a3abb294d6922085fc297d0989eee9b := Hex.ECPP.compact_sound 0x6a3abb294d6922085fc297d0989eee9b 0x6a3abb294d6922085fc297d0958a8af8 0x43894c0a04d77b276c08cc4f60ed0089 0x16d657935a19943b58630948a8b9f60f 0x13507f1ec841a91904e82e6dc400197 e8011_1 (by decide +kernel)
      have e8011_3 : Nat.Prime 0x4fac0c5efa0ed9868b97a47006b5855d1 := Hex.ECPP.compact_sound 0x4fac0c5efa0ed9868b97a47006b5855d1 0x4fac0c5efa0ed9868b97a4700625f75d1 0x99cbffc26a85c0e649d1884acab14143 0x3c750770dd4b5b28a1a196e3327d5d787 0x6a3abb294d6922085fc297d0989eee9b e8011_2 (by decide +kernel)
      have e8011_4 : Nat.Prime 0x2000000000000000000000000000000000000001d3cf3d := Hex.ECPP.compact_sound 0x2000000000000000000000000000000000000001d3cf3d 0x24c3017b247811529539a301e346788e7427a75069d06 0x23d7d44cc8dedeb1dd4c2bd67f02656d101d0ebc62dcf 0x1e09ea3c7ee501751ab048ec260a962dafab0606baa824 0x4fac0c5efa0ed9868b97a47006b5855d1 e8011_3 (by decide +kernel)
      exact OMA.R_OeisA231577_conjecture_R1.pos_of 8011 181 (by decide) (by decide) e8011_4
    · have e9407base : Nat.Prime 0x1b511d81eb76c3 := cert_sound (c := N 7689011546781379 2 [(L 2,1),(L 3,2),(L 11,1),(N 440849 3 [(L 2,4),(L 59,1),(L 467,1)],1),(N 88087739 2 [(L 2,1),(L 1069,1),(L 41201,1)],1)]) (f := 32) (by decide +kernel)
      have e9407_0 : Nat.Prime 0x3e4e99f19fbabf9348a85207f := Hex.ECPP.compact_sound 0x3e4e99f19fbabf9348a85207f 0x0 0xa893847a62e746f81ae6a730 0x1b5c0c725b5aee1693ce6a1c8 0x1b511d81eb76c3 e9407base (by decide +kernel)
      have e9407_1 : Nat.Prime 0xc0245fd7d50574b31aea988f570f111 := Hex.ECPP.compact_sound 0xc0245fd7d50574b31aea988f570f111 0x0 0x9cdc7b6e6dd212aec5ea57575b9327e 0x518a091bf91f199057e7b941364c49b 0x3e4e99f19fbabf9348a85207f e9407_0 (by decide +kernel)
      have e9407_2 : Nat.Prime 0xe9cb827abfdc4e7a738d18bfedc6482f53f := Hex.ECPP.compact_sound 0xe9cb827abfdc4e7a738d18bfedc6482f53f 0x0 0x9dbe57b22f42ddfc34019587909997a7514 0xdea83ee265b8f131031ad46ef91da4da9ff 0xc0245fd7d50574b31aea988f570f111 e9407_1 (by decide +kernel)
      have e9407_3 : Nat.Prime 0x218ff6fb1f0ae0441422057fbd457cd5c7b2b1 := Hex.ECPP.compact_sound 0x218ff6fb1f0ae0441422057fbd457cd5c7b2b1 0x0 0x12baeab3cc10eef85524ec3fb60c002013df60 0x2aa94ea699c6c59720b6d2e95ca86b0f56542 0xe9cb827abfdc4e7a738d18bfedc6482f53f e9407_2 (by decide +kernel)
      have e9407_4 : Nat.Prime 0x194fddfb3208730cb6e82c79227af35f50b9c868ebfd := Hex.ECPP.compact_sound 0x194fddfb3208730cb6e82c79227af35f50b9c868ebfd 0x194fddfb3208730cb6e82c79227af35f50b9c868ebfc 0x10812b5716c8235b232863d676bdeebcbe9aa972fb05 0x1bb4284e0eab744bd42ae879833098f05b119977af9 0x218ff6fb1f0ae0441422057fbd457cd5c7b2b1 e9407_3 (by decide +kernel)
      have e9407_5 : Nat.Prime 0x95a02568095a02568095a025753f8d08825beef5252d6cf5 := Hex.ECPP.compact_sound 0x95a02568095a02568095a025753f8d08825beef5252d6cf5 0x95a02568095a02568095a025753f8d08825beef5252d6cf4 0x7f128c542ba94a6981ad56ec54e149e1a876ff8398db870b 0x50410440ef734e9b6caa8480b377fc037ba45799bdb0b57a 0x194fddfb3208730cb6e82c79227af35f50b9c868ebfd e9407_4 (by decide +kernel)
      have e9407_6 : Nat.Prime 0x20000000000000000000000000000000000000000000286aa2d := Hex.ECPP.compact_sound 0x20000000000000000000000000000000000000000000286aa2d 0x1126e5a3b7d0c37d61d7a308a76c49adf5368ca76f201380b85 0x2cfc1cb9120ae0bf1443e2b86e0af7fd6011b78e2921660c1c 0x6d5e136d51be7cdd009454020a7e6cb3f3d63e6fb5b9334a62 0x95a02568095a02568095a025753f8d08825beef5252d6cf5 e9407_5 (by decide +kernel)
      exact OMA.R_OeisA231577_conjecture_R1.pos_of 9407 201 (by decide) (by decide) e9407_6
    · have e9611base : Nat.Prime 0x20d4cf2bdbeafb := cert_sound (c := N 9241185513892603 2 [(L 2,1),(L 3,1),(L 37,1),(N 1352803 2 [(L 2,1),(L 3,1),(L 11,1),(L 103,1),(L 199,1)],1),(N 30770897 3 [(L 2,4),(L 13,1),(N 147937 5 [(L 2,5),(L 3,1),(L 23,1),(L 67,1)],1)],1)]) (f := 32) (by decide +kernel)
      have e9611_0 : Nat.Prime 0x147f907d8c3ea184678be7 := Hex.ECPP.compact_sound 0x147f907d8c3ea184678be7 0x0 0x13899eb67d72f77a08dd1b 0x1396d3628ed76c86d27e12 0x20d4cf2bdbeafb e9611base (by decide +kernel)
      have e9611_1 : Nat.Prime 0x6879c3687213128da6aadad29b23b1be076701 := Hex.ECPP.compact_sound 0x6879c3687213128da6aadad29b23b1be076701 0x0 0x2d925b3dcae34b4a3c78b7c700214072273e3c 0x3de514b47ab610511e5aed6d43c9bac9dd4750 0x147f907d8c3ea184678be7 e9611_0 (by decide +kernel)
      have e9611_2 : Nat.Prime 0x69f266895039ce1f0b24f893f55dc8e647b8790033d66fd9 := Hex.ECPP.compact_sound 0x69f266895039ce1f0b24f893f55dc8e647b8790033d66fd9 0x0 0x5c01d803b83ba0b7145131808430f1f94b86191f83cbb6c3 0x2f00652ed177bb98579fba2fb43ac02f8512507ee1e33cb8 0x6879c3687213128da6aadad29b23b1be076701 e9611_1 (by decide +kernel)
      have e9611_3 : Nat.Prime 0x1796f8d492dcdee4e97b3b58f9eee895020ed0496ea2488a89 := Hex.ECPP.compact_sound 0x1796f8d492dcdee4e97b3b58f9eee895020ed0496ea2488a89 0x0 0x1522a59482997a2728de460a2aa0c50e58a75ce991cb256764 0x129142a509f09fe0669d7470c1cf4995d1192d4fc9b052e5cc 0x69f266895039ce1f0b24f893f55dc8e647b8790033d66fd9 e9611_2 (by decide +kernel)
      have e9611_4 : Nat.Prime 0xde6a3f36be70d8ccea1f131e794766b6d3544c09a587f14b173df := Hex.ECPP.compact_sound 0xde6a3f36be70d8ccea1f131e794766b6d3544c09a587f14b173df 0x0 0x4960f4c2672b02dbbd51dcec14131b45428f18647c544fe8ce7b6 0x3db5ccfb987d74296a02510750cb6f313473ef24fa17a1bf127d2 0x1796f8d492dcdee4e97b3b58f9eee895020ed0496ea2488a89 e9611_3 (by decide +kernel)
      have e9611_5 : Nat.Prime 0xe5be05fb3ed8ac2cd7e46969c0402bc8d93a62d374eb976e3ddcf12848c5 := Hex.ECPP.compact_sound 0xe5be05fb3ed8ac2cd7e46969c0402bc8d93a62d374eb976e3ddcf12848c5 0x0 0xddfac47eb40a216020ca2456d83bec1935ac6c0b8363bc58e7d5c436138e 0x492d3bc5efd4962d2a392e4a5326e88ed0ebee0ee5723937068090d837cb 0xde6a3f36be70d8ccea1f131e794766b6d3544c09a587f14b173df e9611_4 (by decide +kernel)
      have e9611_6 : Nat.Prime 0x4000000000000000000000000000000000000000000000000000000000000029932d5 := Hex.ECPP.compact_sound 0x4000000000000000000000000000000000000000000000000000000000000029932d5 0x1731339478eafe4d2e5b809f44f1ddd4832f0883eb4831a79bb00a9ca58ebf56123b9 0xd1e01614b41bb0fa248170011fc46ec02ac9dec1b357c545724af4f00c643a8b2ca1 0x106740e13ddbac74e5be8690b79f29827d1d25831182caef626e8a89d14109de2650e 0xe5be05fb3ed8ac2cd7e46969c0402bc8d93a62d374eb976e3ddcf12848c5 e9611_5 (by decide +kernel)
      exact OMA.R_OeisA231577_conjecture_R1.pos_of 9611 274 (by decide) (by decide) e9611_6
    · have e9852base : Nat.Prime 0x1d3512f0b3917b := cert_sound (c := N 8221129788592507 2 [(L 2,1),(L 3,1),(N 10901617 7 [(L 2,4),(L 3,1),(L 11,2),(L 1877,1)],1),(N 125686703 5 [(L 2,1),(N 62843351 7 [(L 2,1),(L 5,2),(N 1256867 2 [(L 2,1),(L 13,1),(L 48341,1)],1)],1)],1)]) (f := 32) (by decide +kernel)
      have e9852_0 : Nat.Prime 0x12a2539c5957a039a1bf7 := Hex.ECPP.compact_sound 0x12a2539c5957a039a1bf7 0x0 0x513352e2aa0cde820d1d 0x7e79df9b9827cf515691 0x1d3512f0b3917b e9852base (by decide +kernel)
      have e9852_1 : Nat.Prime 0x2491a813143c90b9215b452fa90963c3 := Hex.ECPP.compact_sound 0x2491a813143c90b9215b452fa90963c3 0x0 0x2961071f69cd5bafc31552976e54630 0x217ac7a1b28ec77a04ae8d6e2b11f42c 0x12a2539c5957a039a1bf7 e9852_0 (by decide +kernel)
      have e9852_2 : Nat.Prime 0x508a0afa8501a37cbd1d20361d01b58f8b3 := Hex.ECPP.compact_sound 0x508a0afa8501a37cbd1d20361d01b58f8b3 0x0 0x3e2ed62c440ad3c4dc5396e48144c14f603 0x329cabbfa8fb879cd622c2268e38e70a840 0x2491a813143c90b9215b452fa90963c3 e9852_1 (by decide +kernel)
      have e9852_3 : Nat.Prime 0x72c4676fa83198ba0a74f4a2d05cb9a014487a2919 := Hex.ECPP.compact_sound 0x72c4676fa83198ba0a74f4a2d05cb9a014487a2919 0x0 0x6bbd16b288f8698dfaab142ae175a5ed6725a260df 0x575e1f76b70f6e459b3b15dce2022dc6b087ae08a7 0x508a0afa8501a37cbd1d20361d01b58f8b3 e9852_2 (by decide +kernel)
      have e9852_4 : Nat.Prime 0xa732eed012189c9870133dc601646c2dfa3aff0e6a4306b775 := Hex.ECPP.compact_sound 0xa732eed012189c9870133dc601646c2dfa3aff0e6a4306b775 0x0 0x97071f576da53c27f8c2719d2731a44c5153b4b914f4d0d2bf 0x6f5362f98b39f9c1eb3efd4d14e4caae3ba11ccd3e11313ea4 0x72c4676fa83198ba0a74f4a2d05cb9a014487a2919 e9852_3 (by decide +kernel)
      have e9852_5 : Nat.Prime 0x3747118b058e4f367cc07e6d48452d2199f7119c5db92f8fab4d72c41 := Hex.ECPP.compact_sound 0x3747118b058e4f367cc07e6d48452d2199f7119c5db92f8fab4d72c41 0x0 0x3405fe3dd6fd5ee3127fd9acff4ec54e0106f4f38f68986090b4e63ab 0x2e440ade6c56a64f9ae02b203137f8af42b4a90450f0e0c44f95dd085 0xa732eed012189c9870133dc601646c2dfa3aff0e6a4306b775 e9852_4 (by decide +kernel)
      have e9852_6 : Nat.Prime 0xb97b77dd7ba483cbd499e838b1801dc54910227ece4f2412ed5372f30c9 := Hex.ECPP.compact_sound 0xb97b77dd7ba483cbd499e838b1801dc54910227ece4f2412ed5372f30c9 0x0 0x2ffc942fd4cdce3e3bc25db1afc327f35f63b00ccab60d244449bf7195 0x232d4b9a05d6fd787e43ff0a5a6000cc4e6d5e8749a049d1a3bdb744f6b 0x3747118b058e4f367cc07e6d48452d2199f7119c5db92f8fab4d72c41 e9852_5 (by decide +kernel)
      have e9852_7 : Nat.Prime 0x2dc829a5faf4ab47df89bd017e4fcf62f571ce897f3ce323d608cf8dd9f995 := Hex.ECPP.compact_sound 0x2dc829a5faf4ab47df89bd017e4fcf62f571ce897f3ce323d608cf8dd9f995 0x0 0x2d6cf80f736dc2f6d0cccdbea19b409756418dd92c9ac82ea282b170e15087 0x20f2824c02de16e2af2bb7404ed43bc3041e288cdcc2c128c052e07951a7bc 0xb97b77dd7ba483cbd499e838b1801dc54910227ece4f2412ed5372f30c9 e9852_6 (by decide +kernel)
      have e9852_8 : Nat.Prime 0x38a8076d6f41876701b8263c48665a3d465a04e1f3c6130d23597bb3d370c7aebea501af4a1 := Hex.ECPP.compact_sound 0x38a8076d6f41876701b8263c48665a3d465a04e1f3c6130d23597bb3d370c7aebea501af4a1 0x0 0x30d310346ed06ef0da33e07a33eb1a260ce5ccf8f7724a7b1040367034fb878871dcc2ec2ec 0x1dc754b7ddd957c89e360054dbe251c50670003cdd57d120118da2595768f025dfb920a02 0x2dc829a5faf4ab47df89bd017e4fcf62f571ce897f3ce323d608cf8dd9f995 e9852_7 (by decide +kernel)
      have e9852_9 : Nat.Prime 0xe62a9e2c93fa361276fc1b54e61fce98edcdb44f38962904235d5bec455db8fda39d6ef05aa31 := Hex.ECPP.compact_sound 0xe62a9e2c93fa361276fc1b54e61fce98edcdb44f38962904235d5bec455db8fda39d6ef05aa31 0x1 0xcc2d22bd603b5391d93c77a1785f65bac6dcf882522bb2528a13859288abd611b158631baf390 0xa1c62ef02bed0198ebfbb0744a1e1ddf506e62e987cfbbe11f7fab462a6c3348e66ce57d44ce7 0x38a8076d6f41876701b8263c48665a3d465a04e1f3c6130d23597bb3d370c7aebea501af4a1 e9852_8 (by decide +kernel)
      have e9852_10 : Nat.Prime 0xa13c4d161ee010a058bfe050fd420f3644b3a2c54d4fcf6f8b9ea682ab8e68e9dc3c8a3fe8219a704ec95dcc07 := Hex.ECPP.compact_sound 0xa13c4d161ee010a058bfe050fd420f3644b3a2c54d4fcf6f8b9ea682ab8e68e9dc3c8a3fe8219a704ec95dcc07 0xa13c4d161ee010a058bfe050fd420f3644b3a2c54d4fcf6f8b9ea682ab8e68e9dc3c8a3fe8219a6e2af7fdcc07 0x3a5c9a11302a2fdb54e65326dd12b45c6c2d83e0dda211fe0e6c2f8916e8e27c9fe9cd8aa03f773d44f8b6053c 0x179923082d55a41fbd1f9f1a0e2867e6a020f596414c0adcb71637e80cfd9fcbb3cefcdb300133d4227b01e309 0xe62a9e2c93fa361276fc1b54e61fce98edcdb44f38962904235d5bec455db8fda39d6ef05aa31 e9852_9 (by decide +kernel)
      have e9852_11 : Nat.Prime 0x15379f64d9301c3019adbfd4a853a160742a637b569c7085b1260b47e1675f95a15c5552365cde09ffd782d650fe5 := Hex.ECPP.compact_sound 0x15379f64d9301c3019adbfd4a853a160742a637b569c7085b1260b47e1675f95a15c5552365cde09ffd782d650fe5 0xd0c231ac2deb1a1b89c33ef5e40621eb28a5b7d26804f83a69a49f62c4323925ac3815100eabc5e1e431ecc561df 0x4ddda7472e4d479a91ffbd7dc0aa060acce45b803c2aea6d80afc839af1fc617079857ba0ae02488e8f4d77dda78 0x130e151703d5a68a4fc1e8d8aee93b527d40df018b0711ff01c74263e50e1bb1d717416d1c5edf0b715b7d80c692b 0xa13c4d161ee010a058bfe050fd420f3644b3a2c54d4fcf6f8b9ea682ab8e68e9dc3c8a3fe8219a704ec95dcc07 e9852_10 (by decide +kernel)
      have e9852_12 : Nat.Prime 0x5d2837d6c9973bc330bede41b30f308b7e0a1cc98846de0702bf1a15331558acf43c540c73e0e4ac656b589ea9b8149 := Hex.ECPP.compact_sound 0x5d2837d6c9973bc330bede41b30f308b7e0a1cc98846de0702bf1a15331558acf43c540c73e0e4ac656b589ea9b8149 0x5797ea1c831d1b487c4e345e7e876fc0d24473fb4d2e685c439f75fbfbfe65f30594a6488f34b26ab56bf73c1655a56 0x1f782addda0f0cd77cd288f60b6aa78457397743c891a0cc0961ff8a94654be9dd3ae5c18208ca3860f4d185ef33dee 0x4d7b07081ef8cfb6d2038adfda027adedbf293c05fa069718bf3f5f4ccc820627adf5ff9b20bfc890f7587dfe7ca841 0x15379f64d9301c3019adbfd4a853a160742a637b569c7085b1260b47e1675f95a15c5552365cde09ffd782d650fe5 e9852_11 (by decide +kernel)
      have e9852_13 : Nat.Prime 0x42b8c0d597123269d8623aec939df692242149f32f71258878e99b0c72e6177b5c24e2b77af9218a274dea05fc8648cac2f3c671 := Hex.ECPP.compact_sound 0x42b8c0d597123269d8623aec939df692242149f32f71258878e99b0c72e6177b5c24e2b77af9218a274dea05fc8648cac2f3c671 0x1 0x22fe1d6f6093b9b5676d6cb4d1d1b13aa7297ae753bc9f106440529791ba9c433f0b32d3a7147a1674bedfaf18830627762e9409 0x2371ff7cdfdc799c0ab54def0975a8e5525b509681ee320cd82c4c9edc3b21a03e21f40b55b4b903a333583b60d0141e9db2d7ce 0x5d2837d6c9973bc330bede41b30f308b7e0a1cc98846de0702bf1a15331558acf43c540c73e0e4ac656b589ea9b8149 e9852_12 (by decide +kernel)
      have e9852_14 : Nat.Prime 0x10e91b7b2e61441c1ab032f94d70985215755a22292b5e3c530dac6beb6546832e91df0bd41607315aaca0d1bf3e92c197d9b79a02221 := Hex.ECPP.compact_sound 0x10e91b7b2e61441c1ab032f94d70985215755a22292b5e3c530dac6beb6546832e91df0bd41607315aaca0d1bf3e92c197d9b79a02221 0x71d10cb3c66244ff2abf5aede8675b4ef176e2e4bedf0af212aec2fbf4ed638b5e1fd9b3712a1a9bfcaa259b04d4ac0909e670a92af2 0x76eb4a2f1ae9de318932a121643e07407e889752cd2a80b0c07339f0d0b70796cacceeccd167fa483305078661903d8567f78cc2f835 0xcf4195fba483903ddc09f6718fc309c0fe50906aa93064e4193050287dbfcfbae9dacccebc9813a875fcd2d60ec296101658c7a46bf 0x42b8c0d597123269d8623aec939df692242149f32f71258878e99b0c72e6177b5c24e2b77af9218a274dea05fc8648cac2f3c671 e9852_13 (by decide +kernel)
      have e9852_15 : Nat.Prime 0x270e3562e8727db4aa1b6d56c57b755b0dbcf16eae9ddfe5b156bfa540eadd2457783714870c9474c27aab380a989a7ba58c612875ba027db9 := Hex.ECPP.compact_sound 0x270e3562e8727db4aa1b6d56c57b755b0dbcf16eae9ddfe5b156bfa540eadd2457783714870c9474c27aab380a989a7ba58c612875ba027db9 0x19b691c91d67f22bea1e3bb046df40be834ee4abc937effd5448e92719d75b1b581ac5e16f9fc2f299a40fcb16829fd729fee4f1a5557707f2 0x827950ebe1e1b062f94cf06a500d937de51d791fb38a99bfcaa46017339eb4d92d9e0544db8307994fb3efdfa126ff4275a4f33fae67e188f 0xd7734f00e60cf7eaf0a38d618d90b79f926a3f955c3a330c71effd30a41a6981d288881601d4376158206e347fb85cb33af8cabaaa5269e82 0x10e91b7b2e61441c1ab032f94d70985215755a22292b5e3c530dac6beb6546832e91df0bd41607315aaca0d1bf3e92c197d9b79a02221 e9852_14 (by decide +kernel)
      have e9852_16 : Nat.Prime 0x48ca5b3ff77a6289578a5e2858cfb91953fac5796931fdeaf824cdeede5a733e0c6f8122be3ae4d75423c5a4024faf83951066de238a21eabd6c3 := Hex.ECPP.compact_sound 0x48ca5b3ff77a6289578a5e2858cfb91953fac5796931fdeaf824cdeede5a733e0c6f8122be3ae4d75423c5a4024faf83951066de238a21eabd6c3 0x48ca5b3ff77a6289578a5e2858cfb91953fac5796931fdeaf824cdeede5a733e0c6f8122be3ae4d75423c5a4024faf83951066de238a215b2f6c3 0x3079944f96fc022479ac5f4e70253c17b0d85c0c780005a2aa1d390b71ef52b812b150c5a9f0288c7cc28c2e5770de846ff8be4cdc00d3716918c 0x56605b9be63638ca5bbd2c020134b094f431a7ea4fae71f6c515caa6a852abaf7ff5dac1ff4f13a95f77cf01027226e7e1ec7714a140ec301948 0x270e3562e8727db4aa1b6d56c57b755b0dbcf16eae9ddfe5b156bfa540eadd2457783714870c9474c27aab380a989a7ba58c612875ba027db9 e9852_15 (by decide +kernel)
      have e9852_17 : Nat.Prime 0x9194b67feef4c512af14bc50b19f7232a7f58af2d263fbd5f0499bddbcf7659ccafcdea3c8bf19b88c8549c75fd44adb70330b1ceabe1dc926c87 := Hex.ECPP.compact_sound 0x9194b67feef4c512af14bc50b19f7232a7f58af2d263fbd5f0499bddbcf7659ccafcdea3c8bf19b88c8549c75fd44adb70330b1ceabe1dc926c87 0x7815af7e15d2f3c1376360449e75875da89dc324e207303e135cafab974f228dc1544145c3b26806ca48a025abe7b85c9aa1827f1e82f3f9f6e99 0x14f21061f474adb58d0d113e316956770444f2fa4cd96fcaadac133ac2d9ce1f086a054064f2f5c3b139c1ca82e09413a59e73bfea319e89409d3 0x62bc9aca135e1db77e3336703c842dbf045b6bc8e5f11e8072fe219cefa89e4bfcfa1ac7ef1871e8b8a906138f08e5afd0376f6503f1805e0f3af 0x48ca5b3ff77a6289578a5e2858cfb91953fac5796931fdeaf824cdeede5a733e0c6f8122be3ae4d75423c5a4024faf83951066de238a21eabd6c3 e9852_16 (by decide +kernel)
      have e9852_18 : Nat.Prime 0x50ee1c02cf46b605a4f06c6a65c89b96fb868db44a7b38402e7755d90a036d9bb289674e04a8fac4c59830bd31f4f8cf0ca56008ae8c112c466a91250fef := Hex.ECPP.compact_sound 0x50ee1c02cf46b605a4f06c6a65c89b96fb868db44a7b38402e7755d90a036d9bb289674e04a8fac4c59830bd31f4f8cf0ca56008ae8c112c466a91250fef 0x0 0x257c710c4dd5968748843e803a317405c9779ad143444f1a969ad5fb3b103d828f37cba0ec4a8cfd9751633c8babffa0340f8a926596845be15eb9853c06 0x4614f9cfd65e0b8ce935d6c7074a61d068403a18ec2f59b085942c9e8681f4f00fcccd0c50994072a9fc90a7490d25eb54c13ae99e15beb23f26fb5b86f1 0x9194b67feef4c512af14bc50b19f7232a7f58af2d263fbd5f0499bddbcf7659ccafcdea3c8bf19b88c8549c75fd44adb70330b1ceabe1dc926c87 e9852_17 (by decide +kernel)
      have e9852_19 : Nat.Prime 0x5d9ee1b4ecfd518b9af765379fbae7659685a04f5b1a92a4136ff381ef0737f29bc60af97ba14fee9c2412eb556a91d16dac577b9bb509d4924a3f6248b6c0ee0b1 := Hex.ECPP.compact_sound 0x5d9ee1b4ecfd518b9af765379fbae7659685a04f5b1a92a4136ff381ef0737f29bc60af97ba14fee9c2412eb556a91d16dac577b9bb509d4924a3f6248b6c0ee0b1 0x23355f8ec42a2d41275886cca53cb8bcc748484eb9d366c4074b6c9fa047b4c5299d6df721dae465bd9a3b4be86a747823184a1632f4cc66d44ae4bcfae7f9d8753 0x43fb3eedf01c00f511e5e25c0d74b7b8d65d2687d066d4f714612bfeba3a6aed79eeab5f3f9c0d4c7692b20d8c3198b8aab5faa1b661f251bbaed7de309c6c0e069 0xcf11bb96c9a324923823a989a4ac37eed6db40ddcf11fa56600549efef35f774774030e85a128eb7d09dca63d92c2909f1bc2a979c9a4c8953777e33677c0bcf87 0x50ee1c02cf46b605a4f06c6a65c89b96fb868db44a7b38402e7755d90a036d9bb289674e04a8fac4c59830bd31f4f8cf0ca56008ae8c112c466a91250fef e9852_18 (by decide +kernel)
      have e9852_20 : Nat.Prime 0x2b6084965c4ea65376b99aa4dbf7dce08c9cf3f66c70333fb16d0ffc22e4145ca29801ee435f5f6de318ba3cbc31c8f82ac6348eaea881a968ff3ef036b4f5a79a7a3ff76f55132b := Hex.ECPP.compact_sound 0x2b6084965c4ea65376b99aa4dbf7dce08c9cf3f66c70333fb16d0ffc22e4145ca29801ee435f5f6de318ba3cbc31c8f82ac6348eaea881a968ff3ef036b4f5a79a7a3ff76f55132b 0x2b6084965c4ea65376b99aa4dbf7dce08c9cf3f66c70333fb16d0ffc22e4145ca29801ee435f5f6de318ba3cbc31c8f82ac6348eaea881a968ff3ef036b4f5a779e37d9b9055132b 0x17c75aa22aef3d6535cffc1b0fe8b455f75193900e77e6ef64d0e65ae464cd4959f35c044df28f3c2b01f9d5ae32186c7a6f032ade481a586c0c315333c12d2cffbc51d95c58bfe 0x22f1a6a84576de08f328885f9cef192d9650a038a57b670221a745ee8da398ac08fb1702d9fe73e673719b68e5efc080e82d579ecc940fb6ce4b2ba8eb674fa857f5963450a0f316 0x5d9ee1b4ecfd518b9af765379fbae7659685a04f5b1a92a4136ff381ef0737f29bc60af97ba14fee9c2412eb556a91d16dac577b9bb509d4924a3f6248b6c0ee0b1 e9852_19 (by decide +kernel)
      have e9852_21 : Nat.Prime 0x2b2a25fc2c57b33ebcdc2ac12694a69392a8b4bc22f1081d74f78c68b9bbd8bb9cfbb5a6d7acd03ae9c853bfe1d2446efaaa9221738683942d283f09700e746e1554a1bb8a8d96a8ce31b := Hex.ECPP.compact_sound 0x2b2a25fc2c57b33ebcdc2ac12694a69392a8b4bc22f1081d74f78c68b9bbd8bb9cfbb5a6d7acd03ae9c853bfe1d2446efaaa9221738683942d283f09700e746e1554a1bb8a8d96a8ce31b 0x2b2a25fc2c57b33ebcdc2ac12694a69392a8b4bc22f1081d74f78c68b9bbd8bb9cfbb5a6d7acd03ae9c853bfe1d2446efaaa9221738683942d283f09700e746e1554a1bb8a8d96194031b 0x709899aa2b66f9360ac4769f9365f138a50a3869e54706e9a1e25925043cc80b2abd819cec9c59da3bcde56b7c83e42027359bb79b17b351af46ebe5e25bae222a71f3059ff4d7eb4caf 0x2e2958659374b260117344a5376ce6864c08e57a1e72aea9a29c9a332a1e2a5961aa7a174d83bcf8e80ae4eddd0d3cc4ab1b4908ab81bf6dc8ba5e9988ff68ac415e6d2f45c05e023b19 0x2b6084965c4ea65376b99aa4dbf7dce08c9cf3f66c70333fb16d0ffc22e4145ca29801ee435f5f6de318ba3cbc31c8f82ac6348eaea881a968ff3ef036b4f5a79a7a3ff76f55132b e9852_20 (by decide +kernel)
      have e9852_22 : Nat.Prime 0x812a23a254807e72200ba23ff27e99655fbfacb3695ed994855e31bbf0a8c74f88848555bd28e99caf2ab44837d3bfd3264019a1765fd93ab717794768196c4ae6e54a6be38561165ca72e473 := Hex.ECPP.compact_sound 0x812a23a254807e72200ba23ff27e99655fbfacb3695ed994855e31bbf0a8c74f88848555bd28e99caf2ab44837d3bfd3264019a1765fd93ab717794768196c4ae6e54a6be38561165ca72e473 0x812a23a254807e72200ba23ff27e99655fbfacb3695ed994855e31bbf0a8c74f88848555bd28e99caf2ab44837d3bfd3264019a1765fd93ab717794768196c4ae6e54a6be38560f41f912e473 0x472d82e32b93f6b828ddf75f322926766856acb8d8ed2de6ed5ca7fc381d910e1bda029dbb3b77b33d7a825d98bf93e735dab2d423363e6740042aa8c2a80092328eb5f39d0cc6621231bba02 0x768432a3c5770ca9988a29af2d7deb68a3a7ce1148a783af26d93d25ec98ca6e1d15946d2426babc690baa5ba5c7fa382532a86627e733a889ce0bd183bf526d6b7b797517b880e3889efa695 0x2b2a25fc2c57b33ebcdc2ac12694a69392a8b4bc22f1081d74f78c68b9bbd8bb9cfbb5a6d7acd03ae9c853bfe1d2446efaaa9221738683942d283f09700e746e1554a1bb8a8d96a8ce31b e9852_21 (by decide +kernel)
      have e9852_23 : Nat.Prime 0xa51d1e0d428541a36376df283ebc5596d6a5c58458727fa31b7ca9137f63c0c86b436771da0e8b1b8b9d670eb5084a4b3ebc1198aebacd1b20e7c8707b56875d09ac676c87f430c7879a467499af := Hex.ECPP.compact_sound 0xa51d1e0d428541a36376df283ebc5596d6a5c58458727fa31b7ca9137f63c0c86b436771da0e8b1b8b9d670eb5084a4b3ebc1198aebacd1b20e7c8707b56875d09ac676c87f430c7879a467499af 0xa51d1e0d428541a36376df283ebc5596d6a5c58458727fa31b7ca9137f63c0c86b436771da0e8b1b8b9d670eb5084a4b3ebc1198aebacd1b20e7c8707b56875d09ac676c87f430c78576751499af 0x302e21de4269179b0efadfc165fa0dfb495fb020cf0f2f162bc60b2798e4daa8c18875f7d2370bd73c34d6123c34f558989c469139531f8e86abd27da65121c6946c6188cdcf044428dd1cf63969 0x8ab9bd561cad85aaf7f848324242ff047faf58441ef01c49c2e5e2540f91b24e82eaf1c0fe24901e53e9df3971dda5653321a21a21e02510ce036c04005b336f9336691030fcabbc65c142fbb2ea 0x812a23a254807e72200ba23ff27e99655fbfacb3695ed994855e31bbf0a8c74f88848555bd28e99caf2ab44837d3bfd3264019a1765fd93ab717794768196c4ae6e54a6be38561165ca72e473 e9852_22 (by decide +kernel)
      have e9852_24 : Nat.Prime 0x515c31ffdea83390e791e2040fb1c3589c729d2cafa9235eba1a543c0884824d81c2ada7fcc7ac90b3740a9c200c9e9f1d87ce0cb38f2924decbcd0b8dd3e9ce98848656a9264a64edc5f398e3ec2bcb := Hex.ECPP.compact_sound 0x515c31ffdea83390e791e2040fb1c3589c729d2cafa9235eba1a543c0884824d81c2ada7fcc7ac90b3740a9c200c9e9f1d87ce0cb38f2924decbcd0b8dd3e9ce98848656a9264a64edc5f398e3ec2bcb 0x0 0x304933d73e39e3d3a297117175d567d1b8eda8371eec20c59dd21f882d317db8c10b22378d8e7a8ac52231611cdb9d29e1f79477be68fa8001fd9aa72ba7b9294276e9d21a3588f1225e9c5bb837c0e3 0x217769f57d21fb1c0a4a230df4da31162d28edca4b4d4dbb55119eed27bce702f092f50e11c8b848263cb8bba530050118eec5528f2f235bbfde84f5cb735e60d24db44df11c9e28543099cfc17d8a87 0xa51d1e0d428541a36376df283ebc5596d6a5c58458727fa31b7ca9137f63c0c86b436771da0e8b1b8b9d670eb5084a4b3ebc1198aebacd1b20e7c8707b56875d09ac676c87f430c7879a467499af e9852_23 (by decide +kernel)
      have e9852_25 : Nat.Prime 0x82cc8a588502c7b8ebe46837ab95800bf738db3bd2cfb7e4690f177a1dc25289cd921b07dffee41364709d36d91c36053a11b075c6c59da8eced9f38770a930ae88ce0d18fb66258234e0e336e4b525369d3fac35 := Hex.ECPP.compact_sound 0x82cc8a588502c7b8ebe46837ab95800bf738db3bd2cfb7e4690f177a1dc25289cd921b07dffee41364709d36d91c36053a11b075c6c59da8eced9f38770a930ae88ce0d18fb66258234e0e336e4b525369d3fac35 0x1a392d0fb27a723cf4d94663b5e5765efae8ee309a0416dab34ab4c10a422ae65750baa8ce0b9fca66b05d4ebe59529484afbec304c67a355f2daff03e88c2903d946210bf8f53a3249d1fd1057926e3bf950d1d 0x9a550bb3baa67a352963d7cb8c7127aedf0763adc4eba29441c1e7fc0016afa63ca341e9a9de5c92aeefb45442d93036e42ac13000a5de352f8e16195ad52fc3166592b7b4ada66cfde5fb38a33f27f4c467973b 0x138dee1a7ff6581ecdce161d5c3aaef68d8bd26a54741549eb1adafcf28490c4a773eb187ab7313f93c4a35385dca50353175195c8653a316ec6041d8538485bc5ed377a6743b24ba186290f71d3e90ccf6f059e5 0x515c31ffdea83390e791e2040fb1c3589c729d2cafa9235eba1a543c0884824d81c2ada7fcc7ac90b3740a9c200c9e9f1d87ce0cb38f2924decbcd0b8dd3e9ce98848656a9264a64edc5f398e3ec2bcb e9852_24 (by decide +kernel)
      have e9852_26 : Nat.Prime 0x16ce177921292da1e278209aa58f2d68df3d71c7be9d18b2b2ebef29d8ab9284994f7bcd4fedd3c54b79932fa30079be89594801d705c0d3537f766fee70445441fdb2ba58136b31439e707a4c39a23b242d0d6529a1dc24318d := Hex.ECPP.compact_sound 0x16ce177921292da1e278209aa58f2d68df3d71c7be9d18b2b2ebef29d8ab9284994f7bcd4fedd3c54b79932fa30079be89594801d705c0d3537f766fee70445441fdb2ba58136b31439e707a4c39a23b242d0d6529a1dc24318d 0x507ab311112eaad6ce9ff8164fc6fd1fca0fe82c274dfe4aa632596800473cd5479990148df728bc28f233603ac69784b6e47ff555a250964cce9b9a354afac04ba7809ac41bd741f97904df69d98fca6b7537632c006a69622 0xb3052d84b483c26ea5e4756ab346954999e73e67eda9b3c2983fcdb1a9b9e3425d5f25b2f55500be534099603999d8fb92c184da3c38cac4256bf7c0e9cf1265adfb900cfb21c24fc253406bfb139285ff1e91774da747c2aaa 0x3b8e75b454d130e7e30857693894262146e35090e793e63292fd0a1c8d6984a1b8ca68dd68bbe0987dbc169cd4fe02da2b594266c63411c2013a9e3c6da72e9bf9d01b1416f650a5d51c0798857d62925d7bd3436585a1162af 0x82cc8a588502c7b8ebe46837ab95800bf738db3bd2cfb7e4690f177a1dc25289cd921b07dffee41364709d36d91c36053a11b075c6c59da8eced9f38770a930ae88ce0d18fb66258234e0e336e4b525369d3fac35 e9852_25 (by decide +kernel)
      have e9852_27 : Nat.Prime 0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000027aeb13 := Hex.ECPP.compact_sound 0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000027aeb13 0x3fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffddc311aeb13 0x33a97e604821f6443d8b5a59baa15455f5d6e77256e50f2eec979be56a6154f86e17d33a827ba6322159544390d832fc7ebd528ca55ec30d833bb5791adcac210bdcb3949a7b4b2a65ddab9c117e20457400bc2eb636f63509cd6d1 0xeb9732ea25aa622cda6196ce1e0bbe2aaa7403f8496bd8757714730c90f3f654d0f1c5dd4ce7e7d561fd0d9d8e07bdbacca4241472ca5bfc24a29da5381c0be1fda1c21565abdfb9f01bd7da3bec090ae0d5dd5c99218e64d3a1bf 0x16ce177921292da1e278209aa58f2d68df3d71c7be9d18b2b2ebef29d8ab9284994f7bcd4fedd3c54b79932fa30079be89594801d705c0d3537f766fee70445441fdb2ba58136b31439e707a4c39a23b242d0d6529a1dc24318d e9852_26 (by decide +kernel)
      exact OMA.R_OeisA231577_conjecture_R1.pos_of 9852 730 (by decide) (by decide) e9852_27
    · have e11519base : Nat.Prime 0x51f3b82bc76b4d2ef137ec1 := cert_sound (c := N 1585182780794238283778588353 11 [(L 2,6),(L 3,2),(N 28119517 5 [(L 2,2),(L 3,1),(N 2343293 2 [(L 2,2),(L 7,1),(N 83689 13 [(L 2,3),(L 3,1),(L 11,1),(L 317,1)],1)],1)],1),(N 97869868777578431 19 [(L 2,1),(L 5,1),(L 13,2),(L 107,1),(L 197,1),(N 2747339293 6 [(L 2,2),(L 3,1),(N 228944941 2 [(L 2,2),(L 3,1),(L 5,1),(L 7,1),(L 601,1),(L 907,1)],1)],1)],1)]) (f := 32) (by decide +kernel)
      have e11519_0 : Nat.Prime 0x3c787981955c5c27237eedf26f9df59 := Hex.ECPP.compact_sound 0x3c787981955c5c27237eedf26f9df59 0x21d720fbd2ea45b1a076656e869c685 0x961b6108769f0e5c0566179c4a6a0c 0x36e623b75a94a973be89dd7c4458d12 0x51f3b82bc76b4d2ef137ec1 e11519base (by decide +kernel)
      have e11519_1 : Nat.Prime 0xa64ab571c5e5027ef2bbf2a44e7ef8cea3c34c043 := Hex.ECPP.compact_sound 0xa64ab571c5e5027ef2bbf2a44e7ef8cea3c34c043 0xa64ab571c5e5027ef2bbf1c8127f83f106e94c043 0x18ae571a347125a0de6af279ad5e7ffb999100378 0x6f0b9d3afb7db80f9c30ac779fbb5744fb561fa25 0x3c787981955c5c27237eedf26f9df59 e11519_0 (by decide +kernel)
      have e11519_2 : Nat.Prime 0x22c622f4d378a4b10e53366d35bc7880b41a3f38f10d52d68c8869 := Hex.ECPP.compact_sound 0x22c622f4d378a4b10e53366d35bc7880b41a3f38f10d52d68c8869 0x0 0x14e48f0ab212a0dbdb0fa6a158ae81861620b34e7f3deb4b64576d 0x1587f9f379f36420ba847a6a50bdebacbd495cc6b3ea9c942aa621 0xa64ab571c5e5027ef2bbf2a44e7ef8cea3c34c043 e11519_1 (by decide +kernel)
      have e11519_3 : Nat.Prime 0x4045edde39d96d8ecd352789eca1370cab9d250f51bfed039a18fabae3 := Hex.ECPP.compact_sound 0x4045edde39d96d8ecd352789eca1370cab9d250f51bfed039a18fabae3 0x0 0xf5a085c56541e11262a7bca134b2b9fdbcd62641bdac8eadf48501fee 0x199343934927dee39e6286646b0bbbd943cd4e20023c04eefe20d67f49 0x22c622f4d378a4b10e53366d35bc7880b41a3f38f10d52d68c8869 e11519_2 (by decide +kernel)
      have e11519_4 : Nat.Prime 0x4de61666166208255b15e8f48479b6ea2c6c514ce1efdf03509e14d1dd9d42c693c5d := Hex.ECPP.compact_sound 0x4de61666166208255b15e8f48479b6ea2c6c514ce1efdf03509e14d1dd9d42c693c5d 0x0 0x1ea63f06d3f7c1bc5aec17a449fc15987d98b4ef4230609dabdaa8ff1c8b5c71d2796 0x26233a839848ab01aab1566f95104639a834b13e6aff7a65115b8ed35beba035eb7ff 0x4045edde39d96d8ecd352789eca1370cab9d250f51bfed039a18fabae3 e11519_3 (by decide +kernel)
      have e11519_5 : Nat.Prime 0x42e9498ecdab51dfb83a349221573cffaa4ab5938d69597f1653f2550b5953e80fce021e79 := Hex.ECPP.compact_sound 0x42e9498ecdab51dfb83a349221573cffaa4ab5938d69597f1653f2550b5953e80fce021e79 0x0 0x3b70e436a3f3e1993529de728b42e0fd825e66af45819ada4d995f87b993600659f4e41326 0x2c106383703e06e27184d214a6ad4677274bbc61079590da2b1bea9856246351ffe4aa98b3 0x4de61666166208255b15e8f48479b6ea2c6c514ce1efdf03509e14d1dd9d42c693c5d e11519_4 (by decide +kernel)
      have e11519_6 : Nat.Prime 0x365d8bc4071b3285c5af4ab6bb16e18fba5cb6c93cf7b0892d5c2ddca09f77572f5c96f1c7b := Hex.ECPP.compact_sound 0x365d8bc4071b3285c5af4ab6bb16e18fba5cb6c93cf7b0892d5c2ddca09f77572f5c96f1c7b 0x0 0x289971a6d9a9d6b30d377ccc9bdd7aa7653c997dcd33b88a94e8ab2c7dea9b5150087468b28 0x3305e92e6a3901f36c9fa0dea2be977c468f7fcac9fece21aa703f1a8513ebe5f9cf4c38faa 0x42e9498ecdab51dfb83a349221573cffaa4ab5938d69597f1653f2550b5953e80fce021e79 e11519_5 (by decide +kernel)
      have e11519_7 : Nat.Prime 0x2c2c018f45c6190cb09e6cb478029744c76b53b95c5c8c8e35786e5bbf53fe5ef8a71f8d3f49 := Hex.ECPP.compact_sound 0x2c2c018f45c6190cb09e6cb478029744c76b53b95c5c8c8e35786e5bbf53fe5ef8a71f8d3f49 0x0 0x21c6ba29a2c8407c61574ee7ea8ae86d4770995133714f06cf84ce5cef5268b82c6e474eb696 0x1e40b5176228434a1f0428ff27e7297d0ea6c2b6d2bf01170b82eef449d5c4c218b7db1e5ff0 0x365d8bc4071b3285c5af4ab6bb16e18fba5cb6c93cf7b0892d5c2ddca09f77572f5c96f1c7b e11519_6 (by decide +kernel)
      have e11519_8 : Nat.Prime 0x49ad6699f9616bc82a983f51042c524fb8a0049af08080865d50015ef2e5d5d456aaa25b69dd11 := Hex.ECPP.compact_sound 0x49ad6699f9616bc82a983f51042c524fb8a0049af08080865d50015ef2e5d5d456aaa25b69dd11 0x0 0x4edb4b41d9b3cdccb2f8786c2c26ba17010d9dd0b48c28f153203ed299580a99f32d3bca6853d 0x2e10c516a0ac7d171a6936fd568614aea40705c849113404fe2b59299b0e4167bc74064e402d80 0x2c2c018f45c6190cb09e6cb478029744c76b53b95c5c8c8e35786e5bbf53fe5ef8a71f8d3f49 e11519_7 (by decide +kernel)
      have e11519_9 : Nat.Prime 0x400000000000000000000000000000000000000000000000000000000000000000000000003bc9aa3 := Hex.ECPP.compact_sound 0x400000000000000000000000000000000000000000000000000000000000000000000000003bc9aa3 0x3fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffac3baa3 0xc50c242ec8cc758dc556f4d64493b3cbec5058d59958148aec376b118eb5275c3818c7f168f5fc20 0x2b0d94adab610c83fd505f9b7d932a771f6e57dd5a9be849ad5ae9964432987d90a428902baf65980 0x49ad6699f9616bc82a983f51042c524fb8a0049af08080865d50015ef2e5d5d456aaa25b69dd11 e11519_8 (by decide +kernel)
      exact OMA.R_OeisA231577_conjecture_R1.pos_of 11519 322 (by decide) (by decide) e11519_9
    · have e11800base : Nat.Prime 0x17c3da1f56080ad59d := cert_sound (c := N 438387740532001133981 2 [(L 2,2),(L 5,1),(L 5413,1),(L 44839,1),(N 90309712457 3 [(L 2,3),(L 487,1),(L 3203,1),(L 7237,1)],1)]) (f := 32) (by decide +kernel)
      have e11800_0 : Nat.Prime 0x1c28eed32319664642c906514665 := Hex.ECPP.compact_sound 0x1c28eed32319664642c906514665 0x1c28eed32319664642c906514664 0x7c80deb0656d203f16385b84eb1 0x192f135c469f59b246d1b4d249c8 0x17c3da1f56080ad59d e11800base (by decide +kernel)
      have e11800_1 : Nat.Prime 0x411ea848412abc925e977862dda071 := Hex.ECPP.compact_sound 0x411ea848412abc925e977862dda071 0x1 0x2fff017d8428c14374115b7c4511cd 0xceca3c6d2fab0af866402164cefe4 0x1c28eed32319664642c906514665 e11800_0 (by decide +kernel)
      have e11800_2 : Nat.Prime 0x10024f456266977a857e67abe1eb03066d85 := Hex.ECPP.compact_sound 0x10024f456266977a857e67abe1eb03066d85 0xee51e29ea501250abce4b908dacf5dd2d41 0x4ac0825918d95d0e3872bca75916770ad52 0xb5d460d31c3a00b2ef25316f612638cbba8 0x411ea848412abc925e977862dda071 e11800_1 (by decide +kernel)
      have e11800_3 : Nat.Prime 0x7fffffffffffffffffffffa895a7b590e2a112d9e5e73 := Hex.ECPP.compact_sound 0x7fffffffffffffffffffffa895a7b590e2a112d9e5e73 0x550005802385b210f638265729ae179a20ecd017c98b9 0x56e144bb89e16d9495fde85b1167888e620d9d931b34e 0x334d14130ce75327f94d62b734b2a6e4f170d3f1041f5 0x10024f456266977a857e67abe1eb03066d85 e11800_2 (by decide +kernel)
      have e11800_4 : Nat.Prime 0x800000000000000000000000000000000000004066b9f := Hex.ECPP.compact_sound 0x800000000000000000000000000000000000004066b9f 0x27627bd771786f11b6845a996ccb12a0d43d4b75b3ab1 0x5d94e89ef3fba9314e05b5d1533b48ae9f0c710ed2a2c 0x3a896ab712a626347dfd31809766d9aa3b5ec68bcef9e 0x7fffffffffffffffffffffa895a7b590e2a112d9e5e73 e11800_3 (by decide +kernel)
      exact OMA.R_OeisA231577_conjecture_R1.pos_of 11800 179 (by decide) (by decide) e11800_4
    · have e12414base : Nat.Prime 0x23759805e2c2d := cert_sound (c := N 623807498693677 2 [(L 2,2),(L 3,1),(L 11,1),(N 4725814384043 2 [(L 2,1),(L 43,1),(L 60703,1),(N 905249 3 [(L 2,5),(L 28289,1)],1)],1)]) (f := 32) (by decide +kernel)
      have e12414_0 : Nat.Prime 0x1e97fe374c5e1ebaccfcbb := Hex.ECPP.compact_sound 0x1e97fe374c5e1ebaccfcbb 0x0 0x8893051b04e77a081ca32 0x8ab52a7a6a81ecbcbcfd 0x23759805e2c2d e12414base (by decide +kernel)
      have e12414_1 : Nat.Prime 0x33ed3cf6e43ec2aa4decd5466a435e5 := Hex.ECPP.compact_sound 0x33ed3cf6e43ec2aa4decd5466a435e5 0x0 0x854a1442219331b5648dcd0d1d5f0 0x1ff6c1515825e5da6825ebf304a12ac 0x1e97fe374c5e1ebaccfcbb e12414_0 (by decide +kernel)
      have e12414_2 : Nat.Prime 0xf8a2a31f1d597759f002afce12cd13752b0b := Hex.ECPP.compact_sound 0xf8a2a31f1d597759f002afce12cd13752b0b 0x0 0xb7d00f3b9e1336fc714d8a8bb1620a315f5c 0x288dec8df4c0729da95b7dc152800abd2cb9 0x33ed3cf6e43ec2aa4decd5466a435e5 e12414_1 (by decide +kernel)
      have e12414_3 : Nat.Prime 0xb3ddfd040a23303d65a9444b32e4f50624b90c826ccd9aa5df := Hex.ECPP.compact_sound 0xb3ddfd040a23303d65a9444b32e4f50624b90c826ccd9aa5df 0x499486fa307fca047ec33b9629804e276a14ab9872fe1bf289 0xad543559f2091ef1d5657fa3923f1e99cadfe33fa17b94c068 0xa46a118216ef411ed758fc6f6837d18f27057160af68bab630 0xf8a2a31f1d597759f002afce12cd13752b0b e12414_2 (by decide +kernel)
      have e12414_4 : Nat.Prime 0x1e9fb2cbb11ba7c3f9c3c84ac0880aefb7b1c06507239b1f8872d08f9 := Hex.ECPP.compact_sound 0x1e9fb2cbb11ba7c3f9c3c84ac0880aefb7b1c06507239b1f8872d08f9 0x0 0x87853bfd80ebc4efc576e77218b64db19b38e1471795eef76ece7bef 0x13220ddadffc57eb0a1712a82de47366e5c645e339fe3b40c5e2eaa8e 0xb3ddfd040a23303d65a9444b32e4f50624b90c826ccd9aa5df e12414_3 (by decide +kernel)
      have e12414_5 : Nat.Prime 0x48b3bdbae6af6f24310533cb1abef3236884fbc1cbc7002a1a9832e6772fb00db := Hex.ECPP.compact_sound 0x48b3bdbae6af6f24310533cb1abef3236884fbc1cbc7002a1a9832e6772fb00db 0x0 0x36507f5620ccc0dba04ec5414d91a2630b4aa3abd39afa7ea064187ee9f3d2bdf 0x47f5eb3dd337717a4178658646cd35082fa068f425d31adad6885b959370fa06a 0x1e9fb2cbb11ba7c3f9c3c84ac0880aefb7b1c06507239b1f8872d08f9 e12414_4 (by decide +kernel)
      have e12414_6 : Nat.Prime 0x2e64b6c00eea0e27b3ca065b88eabece65dc5ac876e0f7703bb50d758ddb3202ab3d65 := Hex.ECPP.compact_sound 0x2e64b6c00eea0e27b3ca065b88eabece65dc5ac876e0f7703bb50d758ddb3202ab3d65 0x1a007c6b9b67dddbecb5fe5e088c9aa08e14100f0eac0c8b3f6c19f49d77bfd311b1c2 0x14336b6ee146de80c1456b3a7125e1c2389dc66c200c60c8ce4683581e0784ef71a706 0xc4d1d2aca97b1a0add6244d0a71558af9b16fbcfb648790c1286a6f28a0354401a4b9 0x48b3bdbae6af6f24310533cb1abef3236884fbc1cbc7002a1a9832e6772fb00db e12414_5 (by decide +kernel)
      have e12414_7 : Nat.Prime 0xe6eccea57a3c84f51ea856251e42743eda848c37c8ee86ebefc01aba91c60a68386d53fe3 := Hex.ECPP.compact_sound 0xe6eccea57a3c84f51ea856251e42743eda848c37c8ee86ebefc01aba91c60a68386d53fe3 0x0 0xe289c0ce9f4c3cad237c895b66ed468546870e0767f583652adff110876cc910171edaba0 0x5c86a33e5cf84fbc2d5845a67578bcada722735da6a84aa5df31c82e9216bc5839cb54961 0x2e64b6c00eea0e27b3ca065b88eabece65dc5ac876e0f7703bb50d758ddb3202ab3d65 e12414_6 (by decide +kernel)
      have e12414_8 : Nat.Prime 0x20000000000000000000000000000000000000000000000000000000000000000000000000045b14f5 := Hex.ECPP.compact_sound 0x20000000000000000000000000000000000000000000000000000000000000000000000000045b14f5 0x1f68a12c50fe73733a5570f9a941945794bc46b53bcab3577667383e368c427d73d44281e4a766ce3e 0x89a83df1f2978a4e9ef281763669ec25b0c90fe84519244a1fa95f3e09fef276b3a5049ebfa321253 0x16fe026743ccd21d42fb6dc4b8dd8d1d3cbed7fb8e5072f20bb7f1c8208682c7fdefd7cda563612f0f 0xe6eccea57a3c84f51ea856251e42743eda848c37c8ee86ebefc01aba91c60a68386d53fe3 e12414_7 (by decide +kernel)
      exact OMA.R_OeisA231577_conjecture_R1.pos_of 12414 325 (by decide) (by decide) e12414_8
    · have e12744base : Nat.Prime 0x9f1f000f151dbcd1 := cert_sound (c := N 11465883241087352017 7 [(L 2,4),(L 3,1),(L 1289,1),(N 185316188923703 5 [(L 2,1),(L 79,1),(N 107873 3 [(L 2,5),(L 3371,1)],1),(N 10872853 6 [(L 2,2),(L 3,1),(L 101,1),(L 8971,1)],1)],1)]) (f := 32) (by decide +kernel)
      have e12744_0 : Nat.Prime 0x7a7ae20393142dd689a7fa593ffbb := Hex.ECPP.compact_sound 0x7a7ae20393142dd689a7fa593ffbb 0x0 0x1aca9754505dc7e1001c180ad820a 0x3fc071a24fd607d4dfd16faf5c30c 0x9f1f000f151dbcd1 e12744base (by decide +kernel)
      have e12744_1 : Nat.Prime 0x24280b56259f39539331b51d0dba2d03c265f := Hex.ECPP.compact_sound 0x24280b56259f39539331b51d0dba2d03c265f 0x24280b56259f39539331b51d0dba2cd27c2bc 0x180232e8129992b5b6bcccfda633b867623d 0xaf1980446dd7168dbd28ba7ffc07e71d0ff9 0x7a7ae20393142dd689a7fa593ffbb e12744_0 (by decide +kernel)
      have e12744_2 : Nat.Prime 0x3fd6b4041a6d21378fe15027b5c91f82582f5ad := Hex.ECPP.compact_sound 0x3fd6b4041a6d21378fe15027b5c91f82582f5ad 0x31463a3 0xdd4cb6aa9665596fe32200779d18f2d9e953cd 0x3091a9e647a4d368b10699cd3d9e3182e070824 0x24280b56259f39539331b51d0dba2d03c265f e12744_1 (by decide +kernel)
      have e12744_3 : Nat.Prime 0x139749751534764cbe0dfd0aec2b48eda09d632b156c4f := Hex.ECPP.compact_sound 0x139749751534764cbe0dfd0aec2b48eda09d632b156c4f 0x139749751534764cbe0dfd0aec2b48eda09b3f59b56c4f 0x86abae0d60c3eae1e322564779da094516ae1590c5859 0x93446d53f27ca9076297db9fc5a5d496950e55773e6d0 0x3fd6b4041a6d21378fe15027b5c91f82582f5ad e12744_2 (by decide +kernel)
      have e12744_4 : Nat.Prime 0x4325c53ef368eb04325c53ef32d53e4b4bb805cd382cabb7af := Hex.ECPP.compact_sound 0x4325c53ef368eb04325c53ef32d53e4b4bb805cd382cabb7af 0x363d5f160ea2d6c35e227c9cae2559bb98ed66fbe7af800cec 0x20c8ebb0364a6b6652f45a2b6353d7fe145a938fe17a5df330 0x2a8835adf361de1df3b13b18655198cc55fc06d77502a5b548 0x139749751534764cbe0dfd0aec2b48eda09d632b156c4f e12744_3 (by decide +kernel)
      have e12744_5 : Nat.Prime 0x10c9714fbcda3ac10c9714fbcda58ba36fba98c63603c3a8f77 := Hex.ECPP.compact_sound 0x10c9714fbcda3ac10c9714fbcda58ba36fba98c63603c3a8f77 0x0 0xf61a56526b51af8801e670d371407aafb274e0bfeb2ed63a40 0xb2ea8eb8de57871dc299f1236d421d759d5a60b50358ae45e0 0x4325c53ef368eb04325c53ef32d53e4b4bb805cd382cabb7af e12744_4 (by decide +kernel)
      have e12744_6 : Nat.Prime 0x40000000000000000000000000000000000000000000004aeaead := Hex.ECPP.compact_sound 0x40000000000000000000000000000000000000000000004aeaead 0x0 0x936eaf9a321a9d1673c7151a6c3c49b60a2feab261d63cc21e08 0x268eaf8846a28b84fc46da6cdbb542901c02aa4525377a0d5d45c 0x10c9714fbcda3ac10c9714fbcda58ba36fba98c63603c3a8f77 e12744_5 (by decide +kernel)
      exact OMA.R_OeisA231577_conjecture_R1.pos_of 12744 210 (by decide) (by decide) e12744_6
    · have e13115base : Nat.Prime 0x5a0be43023dd8c3615 := cert_sound (c := N 1661063829393565824533 2 [(L 2,2),(L 1907,1),(L 14867,1),(N 860921 3 [(L 2,3),(L 5,1),(L 21523,1)],1),(N 17013317 2 [(L 2,2),(N 4253329 7 [(L 2,4),(L 3,2),(L 29537,1)],1)],1)]) (f := 32) (by decide +kernel)
      have e13115_0 : Nat.Prime 0x14ab1fbc2f02464e1d6df9d7541f1bd69 := Hex.ECPP.compact_sound 0x14ab1fbc2f02464e1d6df9d7541f1bd69 0x1 0xf36a18f5db07a04dfd21d1528a884036 0x23a204b5b8bbeeb22d86384f31e72aef 0x5a0be43023dd8c3615 e13115base (by decide +kernel)
      have e13115_1 : Nat.Prime 0x12ff8b9ba9f5c73fad7a90a594dc8d91eb2f := Hex.ECPP.compact_sound 0x12ff8b9ba9f5c73fad7a90a594dc8d91eb2f 0x12ff8b9ba9f5c73fad7a90a594dbc371eb2f 0x4e82a4250c3f12c84d6ed468d48759613f2 0x75bef08291667d1b5353d3a4a5270d39250 0x14ab1fbc2f02464e1d6df9d7541f1bd69 e13115_0 (by decide +kernel)
      have e13115_2 : Nat.Prime 0x9647675253692516b340ddccc25f60b577ee7f := Hex.ECPP.compact_sound 0x9647675253692516b340ddccc25f60b577ee7f 0x9647675253692516b340ddccc25f5feb57ee7f 0x31e1bde8e357c2694e27c55a408a534e185acd 0x87cbe317b5daf9347dedee7482659df6d347e8 0x12ff8b9ba9f5c73fad7a90a594dc8d91eb2f e13115_1 (by decide +kernel)
      have e13115_3 : Nat.Prime 0x21db34d9ae806ed674f66c357bb20f52763f9d1a01adfb := Hex.ECPP.compact_sound 0x21db34d9ae806ed674f66c357bb20f52763f9d1a01adfb 0x0 0xa1bc4ce3a87b46cf85f258449abb0086d9f41605bf393 0x1a75e355377ee5e9254ce7ca4767b268cfc7ee3a812bbd 0x9647675253692516b340ddccc25f60b577ee7f e13115_2 (by decide +kernel)
      have e13115_4 : Nat.Prime 0x31cd00ed72becb09546bb98b35891f59a87fc48692d240d15 := Hex.ECPP.compact_sound 0x31cd00ed72becb09546bb98b35891f59a87fc48692d240d15 0x0 0x14583835448b82e2cc813e4ef9ba3ff4f2339feab5ff48729 0x26664924869fa69053ced932a1cc1664370c5d35b499cb9e3 0x21db34d9ae806ed674f66c357bb20f52763f9d1a01adfb e13115_3 (by decide +kernel)
      have e13115_5 : Nat.Prime 0x1d5feb8c0eae89c280cb8a711b68fac09e9c56628d1cb9b2341 := Hex.ECPP.compact_sound 0x1d5feb8c0eae89c280cb8a711b68fac09e9c56628d1cb9b2341 0x0 0x9e75aece5d3af45f06e509bf60440aa4277d542196dd234187 0x9d36e5e3b2d78659d6574caf5b24e210c8d41ee63524d68e6e 0x31cd00ed72becb09546bb98b35891f59a87fc48692d240d15 e13115_4 (by decide +kernel)
      have e13115_6 : Nat.Prime 0xb03f854858173a8f04c53ea6a818959417f8e342c6b011f31c3 := Hex.ECPP.compact_sound 0xb03f854858173a8f04c53ea6a818959417f8e342c6b011f31c3 0xb03f854858173a8f04c53ea6a818959417f8e342c6af82651c3 0x75b2725a52aee5727466a8f7ec55acc4cadda1db1f650076c59 0x4c3617d8440ff4acb65c8b226034efb744e7f5efcb7df7e87db 0x1d5feb8c0eae89c280cb8a711b68fac09e9c56628d1cb9b2341 e13115_5 (by decide +kernel)
      have e13115_7 : Nat.Prime 0x200000000000000000000000000000000000000000000000000004f16109 := Hex.ECPP.compact_sound 0x200000000000000000000000000000000000000000000000000004f16109 0x1661708cc65a8661d426d8bc4b4c04924a30c20dc6f556b105cb0b7bbefe 0xde7e1b1f90615f8c3af5e9ea92780212cdf658fe1e1f9ddd9de5ef3257e 0x15e983b03fe9334c89f46338ce4e3eb9ebe408d9b4ee98eb3f4388be67a3 0xb03f854858173a8f04c53ea6a818959417f8e342c6b011f31c3 e13115_6 (by decide +kernel)
      exact OMA.R_OeisA231577_conjecture_R1.pos_of 13115 237 (by decide) (by decide) e13115_7
    · have e13453base : Nat.Prime 0x17e7cb020fe5e1 := cert_sound (c := N 6728783563318753 5 [(L 2,5),(L 3,2),(L 13,1),(L 691,1),(L 769,1),(N 3382177 5 [(L 2,5),(L 3,1),(L 7,2),(L 719,1)],1)]) (f := 32) (by decide +kernel)
      have e13453_0 : Nat.Prime 0x5182e6aee15904dd960a067 := Hex.ECPP.compact_sound 0x5182e6aee15904dd960a067 0x0 0x280f4d2386fd939e3d4bb55 0x1cf250e80b3c33d79ed5f09 0x17e7cb020fe5e1 e13453base (by decide +kernel)
      have e13453_1 : Nat.Prime 0x1519afe4fb2545082bdb28223904e1d7edf := Hex.ECPP.compact_sound 0x1519afe4fb2545082bdb28223904e1d7edf 0x0 0x2b2f4d80c8e7929cdfd1302b124206c262 0x12126a695c4c0563834b6791a814b52864 0x5182e6aee15904dd960a067 e13453_0 (by decide +kernel)
      have e13453_2 : Nat.Prime 0xc09c1d9c2d0302378a0f9263d59cbacd2b04c13 := Hex.ECPP.compact_sound 0xc09c1d9c2d0302378a0f9263d59cbacd2b04c13 0xc09c1d9c2d0302378a0f9261cc30950f3b04c13 0x38fccb62075f38cc7257265b108eb5f9f4797d6 0x842d3faaacec1094dc88462e2fdf057819f3859 0x1519afe4fb2545082bdb28223904e1d7edf e13453_1 (by decide +kernel)
      have e13453_3 : Nat.Prime 0x102d1c7c9dc7c0afaa185590f0b57079eb94eec523 := Hex.ECPP.compact_sound 0x102d1c7c9dc7c0afaa185590f0b57079eb94eec523 0x102d1c7c9dc7c0afaa185590f0b57079eb91da6180 0x9f4ed2b5e0b2b3bc0ca8243ddbe79d130e12466b8 0x7370b3bd8348aa76befb3ce13dd3a865199e2bf82 0xc09c1d9c2d0302378a0f9263d59cbacd2b04c13 e13453_2 (by decide +kernel)
      have e13453_4 : Nat.Prime 0x63144e7b46677c33f1d50bd5c014cecbc0a7f05fce75 := Hex.ECPP.compact_sound 0x63144e7b46677c33f1d50bd5c014cecbc0a7f05fce75 0x31463a3 0xf0497d42aa70ce6af1c284e61327902ad475f1901ae 0x41e74be860c4cd79c94e6a7e7235bb62dd7ba42d42a0 0x102d1c7c9dc7c0afaa185590f0b57079eb94eec523 e13453_3 (by decide +kernel)
      have e13453_5 : Nat.Prime 0x6d3ad10d937bf2435c29794df34ba85aa74375d540b96bc9 := Hex.ECPP.compact_sound 0x6d3ad10d937bf2435c29794df34ba85aa74375d540b96bc9 0x75d0878aaffa0326c34f7a773dd7dfdd36afe6251bb1ac9 0x51240ab89b550738230029d9374fee4eb04613839780d8f4 0x60eb3ce3d5144e17389f55dd075bcdf223fe7c5bfa91a262 0x63144e7b46677c33f1d50bd5c014cecbc0a7f05fce75 e13453_4 (by decide +kernel)
      have e13453_6 : Nat.Prime 0x9e51b62d2e7ec8099e58350fffadc78a15d3ed1b87b37dd71d9c6f1 := Hex.ECPP.compact_sound 0x9e51b62d2e7ec8099e58350fffadc78a15d3ed1b87b37dd71d9c6f1 0x1 0x6255b08da91973878c49ef53a22975571532535f7b341a59a0afb08 0x40e0c3526783aaca031001fd313cab99dc49686a82460bacf2db03e 0x6d3ad10d937bf2435c29794df34ba85aa74375d540b96bc9 e13453_5 (by decide +kernel)
      have e13453_7 : Nat.Prime 0x13ca36c5a5cfd90133cb06a1fff52b2351bf4bae16da7299b0069f75 := Hex.ECPP.compact_sound 0x13ca36c5a5cfd90133cb06a1fff52b2351bf4bae16da7299b0069f75 0x114dbbd2c4d7a17ad472017375d43e707ebd021672b620245250d6ba 0xaaee8d750523e26edc3e26ca8e04dba4b0e2ef7ff2eaee0eb2cc948 0xee5c58ffe8419624bb16f608d20527e8f2dfce0169c86a24b2a48f6 0x9e51b62d2e7ec8099e58350fffadc78a15d3ed1b87b37dd71d9c6f1 e13453_6 (by decide +kernel)
      have e13453_8 : Nat.Prime 0x82aeff3ae5407897a84a82ffd05f0a8b2b48cc776f54ceeb825909ed23f05a511 := Hex.ECPP.compact_sound 0x82aeff3ae5407897a84a82ffd05f0a8b2b48cc776f54ceeb825909ed23f05a511 0x0 0x74e8208a61c4340c75b96816e83496ef7e23982fc1181707e4b12290078742e84 0x7ebc23b88fc9a475c67c137e4991e705c2c856c0d33f0097e47fb04063dacc2ac 0x13ca36c5a5cfd90133cb06a1fff52b2351bf4bae16da7299b0069f75 e13453_7 (by decide +kernel)
      have e13453_9 : Nat.Prime 0xca2eddbf0e4e0e9221cdc74be6500a3feffb146c57bfd8caf1795162883c50453ed29 := Hex.ECPP.compact_sound 0xca2eddbf0e4e0e9221cdc74be6500a3feffb146c57bfd8caf1795162883c50453ed29 0x175f11741762b0673228c98127937d909c309ced58245fd4efadfd72b6f11776a66da 0x4f6f5c32aa17f183a197a0a4aa6b17184766ae947a400218bf5e1085babb91fd41e67 0x10372d746e605f185907245886a706fc11253d35a8e3abcd95bc0010757af674529b1 0x82aeff3ae5407897a84a82ffd05f0a8b2b48cc776f54ceeb825909ed23f05a511 e13453_8 (by decide +kernel)
      have e13453_10 : Nat.Prime 0x100000000000000000000000000000000000000000000000000000000000000000000527ff11 := Hex.ECPP.compact_sound 0x100000000000000000000000000000000000000000000000000000000000000000000527ff11 0xa8c5720fdc98d24f61d52366fc278fa2e83097e8351f86aba4c38e37db4c2b7756907554256 0x2665d292844ab4a0cf2755b68f364db0fc51edb9c237b6d8729c2f8184a6611824be3183bb0 0x81e9f3d5c90c76ae8f1830c05e021dee30c2b62041c4a00452011ede7142b3e40dbde3ce72f 0xca2eddbf0e4e0e9221cdc74be6500a3feffb146c57bfd8caf1795162883c50453ed29 e13453_9 (by decide +kernel)
      exact OMA.R_OeisA231577_conjecture_R1.pos_of 13453 300 (by decide) (by decide) e13453_10
    · have e13972base : Nat.Prime 0x10d6532d34dc2530573f9d665 := cert_sound (c := N 83373809165913176237875517029 2 [(L 2,2),(L 3,2),(N 2315939143497588228829875473 3 [(L 2,4),(L 17,1),(L 59,1),(L 131,1),(L 1451,1),(L 13043,1),(L 17573,1),(N 3312410221 6 [(L 2,2),(L 3,3),(L 5,1),(L 7,1),(L 17,1),(L 19,1),(L 2713,1)],1)],1)]) (f := 32) (by decide +kernel)
      have e13972_0 : Nat.Prime 0x518f8c78e4d70a5dcbf2cf18a8df6a4634ec83 := Hex.ECPP.compact_sound 0x518f8c78e4d70a5dcbf2cf18a8df6a4634ec83 0x0 0x3e79be61fe54ce733e27f6cfef084b80f56b6a 0x4646dcf512698a0897f2ae0dc552d6185a06a9 0x10d6532d34dc2530573f9d665 e13972base (by decide +kernel)
      have e13972_1 : Nat.Prime 0x400000000000000000000000000000000000005abc8b3 := Hex.ECPP.compact_sound 0x400000000000000000000000000000000000005abc8b3 0x0 0x12542c00d0e5e7d904ec7988d9fed78a850f7ca329e63 0x2a3487c1ed9763211148e03e7f513a109fbbafd8391a 0x518f8c78e4d70a5dcbf2cf18a8df6a4634ec83 e13972_0 (by decide +kernel)
      exact OMA.R_OeisA231577_conjecture_R1.pos_of 13972 178 (by decide) (by decide) e13972_1
  by_cases hb9058 : n < 9058
  · by_cases hb6466 : n < 6466
    · by_cases hb5170 : n < 5170
      · by_cases hb4498 : n < 4498
        · by_cases hb4162 : n < 4162
          · by_cases hb4018 : n < 4018
            · by_cases hb3922 : n < 3922
              · exact rows_sound gaps 3874 rs3874 (by decide +kernel) n (by omega) (by simpa only [show rs3874.length = 48 from rfl] using (by omega : n < 3922)) he
              · by_cases hb3970 : n < 3970
                · exact rows_sound gaps 3922 rs3922 (by decide +kernel) n (by omega) (by simpa only [show rs3922.length = 48 from rfl] using (by omega : n < 3970)) he
                · exact rows_sound gaps 3970 rs3970 (by decide +kernel) n (by omega) (by simpa only [show rs3970.length = 48 from rfl] using (by omega : n < 4018)) he
            · by_cases hb4066 : n < 4066
              · exact rows_sound gaps 4018 rs4018 (by decide +kernel) n (by omega) (by simpa only [show rs4018.length = 48 from rfl] using (by omega : n < 4066)) he
              · by_cases hb4114 : n < 4114
                · exact rows_sound gaps 4066 rs4066 (by decide +kernel) n (by omega) (by simpa only [show rs4066.length = 48 from rfl] using (by omega : n < 4114)) he
                · exact rows_sound gaps 4114 rs4114 (by decide +kernel) n (by omega) (by simpa only [show rs4114.length = 48 from rfl] using (by omega : n < 4162)) he
          · by_cases hb4306 : n < 4306
            · by_cases hb4210 : n < 4210
              · exact rows_sound gaps 4162 rs4162 (by decide +kernel) n (by omega) (by simpa only [show rs4162.length = 48 from rfl] using (by omega : n < 4210)) he
              · by_cases hb4258 : n < 4258
                · exact rows_sound gaps 4210 rs4210 (by decide +kernel) n (by omega) (by simpa only [show rs4210.length = 48 from rfl] using (by omega : n < 4258)) he
                · exact rows_sound gaps 4258 rs4258 (by decide +kernel) n (by omega) (by simpa only [show rs4258.length = 48 from rfl] using (by omega : n < 4306)) he
            · by_cases hb4402 : n < 4402
              · by_cases hb4354 : n < 4354
                · exact rows_sound gaps 4306 rs4306 (by decide +kernel) n (by omega) (by simpa only [show rs4306.length = 48 from rfl] using (by omega : n < 4354)) he
                · exact rows_sound gaps 4354 rs4354 (by decide +kernel) n (by omega) (by simpa only [show rs4354.length = 48 from rfl] using (by omega : n < 4402)) he
              · by_cases hb4450 : n < 4450
                · exact rows_sound gaps 4402 rs4402 (by decide +kernel) n (by omega) (by simpa only [show rs4402.length = 48 from rfl] using (by omega : n < 4450)) he
                · exact rows_sound gaps 4450 rs4450 (by decide +kernel) n (by omega) (by simpa only [show rs4450.length = 48 from rfl] using (by omega : n < 4498)) he
        · by_cases hb4834 : n < 4834
          · by_cases hb4642 : n < 4642
            · by_cases hb4546 : n < 4546
              · exact rows_sound gaps 4498 rs4498 (by decide +kernel) n (by omega) (by simpa only [show rs4498.length = 48 from rfl] using (by omega : n < 4546)) he
              · by_cases hb4594 : n < 4594
                · exact rows_sound gaps 4546 rs4546 (by decide +kernel) n (by omega) (by simpa only [show rs4546.length = 48 from rfl] using (by omega : n < 4594)) he
                · exact rows_sound gaps 4594 rs4594 (by decide +kernel) n (by omega) (by simpa only [show rs4594.length = 48 from rfl] using (by omega : n < 4642)) he
            · by_cases hb4738 : n < 4738
              · by_cases hb4690 : n < 4690
                · exact rows_sound gaps 4642 rs4642 (by decide +kernel) n (by omega) (by simpa only [show rs4642.length = 48 from rfl] using (by omega : n < 4690)) he
                · exact rows_sound gaps 4690 rs4690 (by decide +kernel) n (by omega) (by simpa only [show rs4690.length = 48 from rfl] using (by omega : n < 4738)) he
              · by_cases hb4786 : n < 4786
                · exact rows_sound gaps 4738 rs4738 (by decide +kernel) n (by omega) (by simpa only [show rs4738.length = 48 from rfl] using (by omega : n < 4786)) he
                · exact rows_sound gaps 4786 rs4786 (by decide +kernel) n (by omega) (by simpa only [show rs4786.length = 48 from rfl] using (by omega : n < 4834)) he
          · by_cases hb4978 : n < 4978
            · by_cases hb4882 : n < 4882
              · exact rows_sound gaps 4834 rs4834 (by decide +kernel) n (by omega) (by simpa only [show rs4834.length = 48 from rfl] using (by omega : n < 4882)) he
              · by_cases hb4930 : n < 4930
                · exact rows_sound gaps 4882 rs4882 (by decide +kernel) n (by omega) (by simpa only [show rs4882.length = 48 from rfl] using (by omega : n < 4930)) he
                · exact rows_sound gaps 4930 rs4930 (by decide +kernel) n (by omega) (by simpa only [show rs4930.length = 48 from rfl] using (by omega : n < 4978)) he
            · by_cases hb5074 : n < 5074
              · by_cases hb5026 : n < 5026
                · exact rows_sound gaps 4978 rs4978 (by decide +kernel) n (by omega) (by simpa only [show rs4978.length = 48 from rfl] using (by omega : n < 5026)) he
                · exact rows_sound gaps 5026 rs5026 (by decide +kernel) n (by omega) (by simpa only [show rs5026.length = 48 from rfl] using (by omega : n < 5074)) he
              · by_cases hb5122 : n < 5122
                · exact rows_sound gaps 5074 rs5074 (by decide +kernel) n (by omega) (by simpa only [show rs5074.length = 48 from rfl] using (by omega : n < 5122)) he
                · exact rows_sound gaps 5122 rs5122 (by decide +kernel) n (by omega) (by simpa only [show rs5122.length = 48 from rfl] using (by omega : n < 5170)) he
      · by_cases hb5794 : n < 5794
        · by_cases hb5458 : n < 5458
          · by_cases hb5314 : n < 5314
            · by_cases hb5218 : n < 5218
              · exact rows_sound gaps 5170 rs5170 (by decide +kernel) n (by omega) (by simpa only [show rs5170.length = 48 from rfl] using (by omega : n < 5218)) he
              · by_cases hb5266 : n < 5266
                · exact rows_sound gaps 5218 rs5218 (by decide +kernel) n (by omega) (by simpa only [show rs5218.length = 48 from rfl] using (by omega : n < 5266)) he
                · exact rows_sound gaps 5266 rs5266 (by decide +kernel) n (by omega) (by simpa only [show rs5266.length = 48 from rfl] using (by omega : n < 5314)) he
            · by_cases hb5362 : n < 5362
              · exact rows_sound gaps 5314 rs5314 (by decide +kernel) n (by omega) (by simpa only [show rs5314.length = 48 from rfl] using (by omega : n < 5362)) he
              · by_cases hb5410 : n < 5410
                · exact rows_sound gaps 5362 rs5362 (by decide +kernel) n (by omega) (by simpa only [show rs5362.length = 48 from rfl] using (by omega : n < 5410)) he
                · exact rows_sound gaps 5410 rs5410 (by decide +kernel) n (by omega) (by simpa only [show rs5410.length = 48 from rfl] using (by omega : n < 5458)) he
          · by_cases hb5602 : n < 5602
            · by_cases hb5506 : n < 5506
              · exact rows_sound gaps 5458 rs5458 (by decide +kernel) n (by omega) (by simpa only [show rs5458.length = 48 from rfl] using (by omega : n < 5506)) he
              · by_cases hb5554 : n < 5554
                · exact rows_sound gaps 5506 rs5506 (by decide +kernel) n (by omega) (by simpa only [show rs5506.length = 48 from rfl] using (by omega : n < 5554)) he
                · exact rows_sound gaps 5554 rs5554 (by decide +kernel) n (by omega) (by simpa only [show rs5554.length = 48 from rfl] using (by omega : n < 5602)) he
            · by_cases hb5698 : n < 5698
              · by_cases hb5650 : n < 5650
                · exact rows_sound gaps 5602 rs5602 (by decide +kernel) n (by omega) (by simpa only [show rs5602.length = 48 from rfl] using (by omega : n < 5650)) he
                · exact rows_sound gaps 5650 rs5650 (by decide +kernel) n (by omega) (by simpa only [show rs5650.length = 48 from rfl] using (by omega : n < 5698)) he
              · by_cases hb5746 : n < 5746
                · exact rows_sound gaps 5698 rs5698 (by decide +kernel) n (by omega) (by simpa only [show rs5698.length = 48 from rfl] using (by omega : n < 5746)) he
                · exact rows_sound gaps 5746 rs5746 (by decide +kernel) n (by omega) (by simpa only [show rs5746.length = 48 from rfl] using (by omega : n < 5794)) he
        · by_cases hb6130 : n < 6130
          · by_cases hb5938 : n < 5938
            · by_cases hb5842 : n < 5842
              · exact rows_sound gaps 5794 rs5794 (by decide +kernel) n (by omega) (by simpa only [show rs5794.length = 48 from rfl] using (by omega : n < 5842)) he
              · by_cases hb5890 : n < 5890
                · exact rows_sound gaps 5842 rs5842 (by decide +kernel) n (by omega) (by simpa only [show rs5842.length = 48 from rfl] using (by omega : n < 5890)) he
                · exact rows_sound gaps 5890 rs5890 (by decide +kernel) n (by omega) (by simpa only [show rs5890.length = 48 from rfl] using (by omega : n < 5938)) he
            · by_cases hb6034 : n < 6034
              · by_cases hb5986 : n < 5986
                · exact rows_sound gaps 5938 rs5938 (by decide +kernel) n (by omega) (by simpa only [show rs5938.length = 48 from rfl] using (by omega : n < 5986)) he
                · exact rows_sound gaps 5986 rs5986 (by decide +kernel) n (by omega) (by simpa only [show rs5986.length = 48 from rfl] using (by omega : n < 6034)) he
              · by_cases hb6082 : n < 6082
                · exact rows_sound gaps 6034 rs6034 (by decide +kernel) n (by omega) (by simpa only [show rs6034.length = 48 from rfl] using (by omega : n < 6082)) he
                · exact rows_sound gaps 6082 rs6082 (by decide +kernel) n (by omega) (by simpa only [show rs6082.length = 48 from rfl] using (by omega : n < 6130)) he
          · by_cases hb6274 : n < 6274
            · by_cases hb6178 : n < 6178
              · exact rows_sound gaps 6130 rs6130 (by decide +kernel) n (by omega) (by simpa only [show rs6130.length = 48 from rfl] using (by omega : n < 6178)) he
              · by_cases hb6226 : n < 6226
                · exact rows_sound gaps 6178 rs6178 (by decide +kernel) n (by omega) (by simpa only [show rs6178.length = 48 from rfl] using (by omega : n < 6226)) he
                · exact rows_sound gaps 6226 rs6226 (by decide +kernel) n (by omega) (by simpa only [show rs6226.length = 48 from rfl] using (by omega : n < 6274)) he
            · by_cases hb6370 : n < 6370
              · by_cases hb6322 : n < 6322
                · exact rows_sound gaps 6274 rs6274 (by decide +kernel) n (by omega) (by simpa only [show rs6274.length = 48 from rfl] using (by omega : n < 6322)) he
                · exact rows_sound gaps 6322 rs6322 (by decide +kernel) n (by omega) (by simpa only [show rs6322.length = 48 from rfl] using (by omega : n < 6370)) he
              · by_cases hb6418 : n < 6418
                · exact rows_sound gaps 6370 rs6370 (by decide +kernel) n (by omega) (by simpa only [show rs6370.length = 48 from rfl] using (by omega : n < 6418)) he
                · exact rows_sound gaps 6418 rs6418 (by decide +kernel) n (by omega) (by simpa only [show rs6418.length = 48 from rfl] using (by omega : n < 6466)) he
    · by_cases hb7762 : n < 7762
      · by_cases hb7090 : n < 7090
        · by_cases hb6754 : n < 6754
          · by_cases hb6610 : n < 6610
            · by_cases hb6514 : n < 6514
              · exact rows_sound gaps 6466 rs6466 (by decide +kernel) n (by omega) (by simpa only [show rs6466.length = 48 from rfl] using (by omega : n < 6514)) he
              · by_cases hb6562 : n < 6562
                · exact rows_sound gaps 6514 rs6514 (by decide +kernel) n (by omega) (by simpa only [show rs6514.length = 48 from rfl] using (by omega : n < 6562)) he
                · exact rows_sound gaps 6562 rs6562 (by decide +kernel) n (by omega) (by simpa only [show rs6562.length = 48 from rfl] using (by omega : n < 6610)) he
            · by_cases hb6658 : n < 6658
              · exact rows_sound gaps 6610 rs6610 (by decide +kernel) n (by omega) (by simpa only [show rs6610.length = 48 from rfl] using (by omega : n < 6658)) he
              · by_cases hb6706 : n < 6706
                · exact rows_sound gaps 6658 rs6658 (by decide +kernel) n (by omega) (by simpa only [show rs6658.length = 48 from rfl] using (by omega : n < 6706)) he
                · exact rows_sound gaps 6706 rs6706 (by decide +kernel) n (by omega) (by simpa only [show rs6706.length = 48 from rfl] using (by omega : n < 6754)) he
          · by_cases hb6898 : n < 6898
            · by_cases hb6802 : n < 6802
              · exact rows_sound gaps 6754 rs6754 (by decide +kernel) n (by omega) (by simpa only [show rs6754.length = 48 from rfl] using (by omega : n < 6802)) he
              · by_cases hb6850 : n < 6850
                · exact rows_sound gaps 6802 rs6802 (by decide +kernel) n (by omega) (by simpa only [show rs6802.length = 48 from rfl] using (by omega : n < 6850)) he
                · exact rows_sound gaps 6850 rs6850 (by decide +kernel) n (by omega) (by simpa only [show rs6850.length = 48 from rfl] using (by omega : n < 6898)) he
            · by_cases hb6994 : n < 6994
              · by_cases hb6946 : n < 6946
                · exact rows_sound gaps 6898 rs6898 (by decide +kernel) n (by omega) (by simpa only [show rs6898.length = 48 from rfl] using (by omega : n < 6946)) he
                · exact rows_sound gaps 6946 rs6946 (by decide +kernel) n (by omega) (by simpa only [show rs6946.length = 48 from rfl] using (by omega : n < 6994)) he
              · by_cases hb7042 : n < 7042
                · exact rows_sound gaps 6994 rs6994 (by decide +kernel) n (by omega) (by simpa only [show rs6994.length = 48 from rfl] using (by omega : n < 7042)) he
                · exact rows_sound gaps 7042 rs7042 (by decide +kernel) n (by omega) (by simpa only [show rs7042.length = 48 from rfl] using (by omega : n < 7090)) he
        · by_cases hb7426 : n < 7426
          · by_cases hb7234 : n < 7234
            · by_cases hb7138 : n < 7138
              · exact rows_sound gaps 7090 rs7090 (by decide +kernel) n (by omega) (by simpa only [show rs7090.length = 48 from rfl] using (by omega : n < 7138)) he
              · by_cases hb7186 : n < 7186
                · exact rows_sound gaps 7138 rs7138 (by decide +kernel) n (by omega) (by simpa only [show rs7138.length = 48 from rfl] using (by omega : n < 7186)) he
                · exact rows_sound gaps 7186 rs7186 (by decide +kernel) n (by omega) (by simpa only [show rs7186.length = 48 from rfl] using (by omega : n < 7234)) he
            · by_cases hb7330 : n < 7330
              · by_cases hb7282 : n < 7282
                · exact rows_sound gaps 7234 rs7234 (by decide +kernel) n (by omega) (by simpa only [show rs7234.length = 48 from rfl] using (by omega : n < 7282)) he
                · exact rows_sound gaps 7282 rs7282 (by decide +kernel) n (by omega) (by simpa only [show rs7282.length = 48 from rfl] using (by omega : n < 7330)) he
              · by_cases hb7378 : n < 7378
                · exact rows_sound gaps 7330 rs7330 (by decide +kernel) n (by omega) (by simpa only [show rs7330.length = 48 from rfl] using (by omega : n < 7378)) he
                · exact rows_sound gaps 7378 rs7378 (by decide +kernel) n (by omega) (by simpa only [show rs7378.length = 48 from rfl] using (by omega : n < 7426)) he
          · by_cases hb7570 : n < 7570
            · by_cases hb7474 : n < 7474
              · exact rows_sound gaps 7426 rs7426 (by decide +kernel) n (by omega) (by simpa only [show rs7426.length = 48 from rfl] using (by omega : n < 7474)) he
              · by_cases hb7522 : n < 7522
                · exact rows_sound gaps 7474 rs7474 (by decide +kernel) n (by omega) (by simpa only [show rs7474.length = 48 from rfl] using (by omega : n < 7522)) he
                · exact rows_sound gaps 7522 rs7522 (by decide +kernel) n (by omega) (by simpa only [show rs7522.length = 48 from rfl] using (by omega : n < 7570)) he
            · by_cases hb7666 : n < 7666
              · by_cases hb7618 : n < 7618
                · exact rows_sound gaps 7570 rs7570 (by decide +kernel) n (by omega) (by simpa only [show rs7570.length = 48 from rfl] using (by omega : n < 7618)) he
                · exact rows_sound gaps 7618 rs7618 (by decide +kernel) n (by omega) (by simpa only [show rs7618.length = 48 from rfl] using (by omega : n < 7666)) he
              · by_cases hb7714 : n < 7714
                · exact rows_sound gaps 7666 rs7666 (by decide +kernel) n (by omega) (by simpa only [show rs7666.length = 48 from rfl] using (by omega : n < 7714)) he
                · exact rows_sound gaps 7714 rs7714 (by decide +kernel) n (by omega) (by simpa only [show rs7714.length = 48 from rfl] using (by omega : n < 7762)) he
      · by_cases hb8386 : n < 8386
        · by_cases hb8050 : n < 8050
          · by_cases hb7906 : n < 7906
            · by_cases hb7810 : n < 7810
              · exact rows_sound gaps 7762 rs7762 (by decide +kernel) n (by omega) (by simpa only [show rs7762.length = 48 from rfl] using (by omega : n < 7810)) he
              · by_cases hb7858 : n < 7858
                · exact rows_sound gaps 7810 rs7810 (by decide +kernel) n (by omega) (by simpa only [show rs7810.length = 48 from rfl] using (by omega : n < 7858)) he
                · exact rows_sound gaps 7858 rs7858 (by decide +kernel) n (by omega) (by simpa only [show rs7858.length = 48 from rfl] using (by omega : n < 7906)) he
            · by_cases hb7954 : n < 7954
              · exact rows_sound gaps 7906 rs7906 (by decide +kernel) n (by omega) (by simpa only [show rs7906.length = 48 from rfl] using (by omega : n < 7954)) he
              · by_cases hb8002 : n < 8002
                · exact rows_sound gaps 7954 rs7954 (by decide +kernel) n (by omega) (by simpa only [show rs7954.length = 48 from rfl] using (by omega : n < 8002)) he
                · exact rows_sound gaps 8002 rs8002 (by decide +kernel) n (by omega) (by simpa only [show rs8002.length = 48 from rfl] using (by omega : n < 8050)) he
          · by_cases hb8194 : n < 8194
            · by_cases hb8098 : n < 8098
              · exact rows_sound gaps 8050 rs8050 (by decide +kernel) n (by omega) (by simpa only [show rs8050.length = 48 from rfl] using (by omega : n < 8098)) he
              · by_cases hb8146 : n < 8146
                · exact rows_sound gaps 8098 rs8098 (by decide +kernel) n (by omega) (by simpa only [show rs8098.length = 48 from rfl] using (by omega : n < 8146)) he
                · exact rows_sound gaps 8146 rs8146 (by decide +kernel) n (by omega) (by simpa only [show rs8146.length = 48 from rfl] using (by omega : n < 8194)) he
            · by_cases hb8290 : n < 8290
              · by_cases hb8242 : n < 8242
                · exact rows_sound gaps 8194 rs8194 (by decide +kernel) n (by omega) (by simpa only [show rs8194.length = 48 from rfl] using (by omega : n < 8242)) he
                · exact rows_sound gaps 8242 rs8242 (by decide +kernel) n (by omega) (by simpa only [show rs8242.length = 48 from rfl] using (by omega : n < 8290)) he
              · by_cases hb8338 : n < 8338
                · exact rows_sound gaps 8290 rs8290 (by decide +kernel) n (by omega) (by simpa only [show rs8290.length = 48 from rfl] using (by omega : n < 8338)) he
                · exact rows_sound gaps 8338 rs8338 (by decide +kernel) n (by omega) (by simpa only [show rs8338.length = 48 from rfl] using (by omega : n < 8386)) he
        · by_cases hb8722 : n < 8722
          · by_cases hb8530 : n < 8530
            · by_cases hb8434 : n < 8434
              · exact rows_sound gaps 8386 rs8386 (by decide +kernel) n (by omega) (by simpa only [show rs8386.length = 48 from rfl] using (by omega : n < 8434)) he
              · by_cases hb8482 : n < 8482
                · exact rows_sound gaps 8434 rs8434 (by decide +kernel) n (by omega) (by simpa only [show rs8434.length = 48 from rfl] using (by omega : n < 8482)) he
                · exact rows_sound gaps 8482 rs8482 (by decide +kernel) n (by omega) (by simpa only [show rs8482.length = 48 from rfl] using (by omega : n < 8530)) he
            · by_cases hb8626 : n < 8626
              · by_cases hb8578 : n < 8578
                · exact rows_sound gaps 8530 rs8530 (by decide +kernel) n (by omega) (by simpa only [show rs8530.length = 48 from rfl] using (by omega : n < 8578)) he
                · exact rows_sound gaps 8578 rs8578 (by decide +kernel) n (by omega) (by simpa only [show rs8578.length = 48 from rfl] using (by omega : n < 8626)) he
              · by_cases hb8674 : n < 8674
                · exact rows_sound gaps 8626 rs8626 (by decide +kernel) n (by omega) (by simpa only [show rs8626.length = 48 from rfl] using (by omega : n < 8674)) he
                · exact rows_sound gaps 8674 rs8674 (by decide +kernel) n (by omega) (by simpa only [show rs8674.length = 48 from rfl] using (by omega : n < 8722)) he
          · by_cases hb8866 : n < 8866
            · by_cases hb8770 : n < 8770
              · exact rows_sound gaps 8722 rs8722 (by decide +kernel) n (by omega) (by simpa only [show rs8722.length = 48 from rfl] using (by omega : n < 8770)) he
              · by_cases hb8818 : n < 8818
                · exact rows_sound gaps 8770 rs8770 (by decide +kernel) n (by omega) (by simpa only [show rs8770.length = 48 from rfl] using (by omega : n < 8818)) he
                · exact rows_sound gaps 8818 rs8818 (by decide +kernel) n (by omega) (by simpa only [show rs8818.length = 48 from rfl] using (by omega : n < 8866)) he
            · by_cases hb8962 : n < 8962
              · by_cases hb8914 : n < 8914
                · exact rows_sound gaps 8866 rs8866 (by decide +kernel) n (by omega) (by simpa only [show rs8866.length = 48 from rfl] using (by omega : n < 8914)) he
                · exact rows_sound gaps 8914 rs8914 (by decide +kernel) n (by omega) (by simpa only [show rs8914.length = 48 from rfl] using (by omega : n < 8962)) he
              · by_cases hb9010 : n < 9010
                · exact rows_sound gaps 8962 rs8962 (by decide +kernel) n (by omega) (by simpa only [show rs8962.length = 48 from rfl] using (by omega : n < 9010)) he
                · exact rows_sound gaps 9010 rs9010 (by decide +kernel) n (by omega) (by simpa only [show rs9010.length = 48 from rfl] using (by omega : n < 9058)) he
  · by_cases hb11650 : n < 11650
    · by_cases hb10354 : n < 10354
      · by_cases hb9682 : n < 9682
        · by_cases hb9346 : n < 9346
          · by_cases hb9202 : n < 9202
            · by_cases hb9106 : n < 9106
              · exact rows_sound gaps 9058 rs9058 (by decide +kernel) n (by omega) (by simpa only [show rs9058.length = 48 from rfl] using (by omega : n < 9106)) he
              · by_cases hb9154 : n < 9154
                · exact rows_sound gaps 9106 rs9106 (by decide +kernel) n (by omega) (by simpa only [show rs9106.length = 48 from rfl] using (by omega : n < 9154)) he
                · exact rows_sound gaps 9154 rs9154 (by decide +kernel) n (by omega) (by simpa only [show rs9154.length = 48 from rfl] using (by omega : n < 9202)) he
            · by_cases hb9250 : n < 9250
              · exact rows_sound gaps 9202 rs9202 (by decide +kernel) n (by omega) (by simpa only [show rs9202.length = 48 from rfl] using (by omega : n < 9250)) he
              · by_cases hb9298 : n < 9298
                · exact rows_sound gaps 9250 rs9250 (by decide +kernel) n (by omega) (by simpa only [show rs9250.length = 48 from rfl] using (by omega : n < 9298)) he
                · exact rows_sound gaps 9298 rs9298 (by decide +kernel) n (by omega) (by simpa only [show rs9298.length = 48 from rfl] using (by omega : n < 9346)) he
          · by_cases hb9490 : n < 9490
            · by_cases hb9394 : n < 9394
              · exact rows_sound gaps 9346 rs9346 (by decide +kernel) n (by omega) (by simpa only [show rs9346.length = 48 from rfl] using (by omega : n < 9394)) he
              · by_cases hb9442 : n < 9442
                · exact rows_sound gaps 9394 rs9394 (by decide +kernel) n (by omega) (by simpa only [show rs9394.length = 48 from rfl] using (by omega : n < 9442)) he
                · exact rows_sound gaps 9442 rs9442 (by decide +kernel) n (by omega) (by simpa only [show rs9442.length = 48 from rfl] using (by omega : n < 9490)) he
            · by_cases hb9586 : n < 9586
              · by_cases hb9538 : n < 9538
                · exact rows_sound gaps 9490 rs9490 (by decide +kernel) n (by omega) (by simpa only [show rs9490.length = 48 from rfl] using (by omega : n < 9538)) he
                · exact rows_sound gaps 9538 rs9538 (by decide +kernel) n (by omega) (by simpa only [show rs9538.length = 48 from rfl] using (by omega : n < 9586)) he
              · by_cases hb9634 : n < 9634
                · exact rows_sound gaps 9586 rs9586 (by decide +kernel) n (by omega) (by simpa only [show rs9586.length = 48 from rfl] using (by omega : n < 9634)) he
                · exact rows_sound gaps 9634 rs9634 (by decide +kernel) n (by omega) (by simpa only [show rs9634.length = 48 from rfl] using (by omega : n < 9682)) he
        · by_cases hb10018 : n < 10018
          · by_cases hb9826 : n < 9826
            · by_cases hb9730 : n < 9730
              · exact rows_sound gaps 9682 rs9682 (by decide +kernel) n (by omega) (by simpa only [show rs9682.length = 48 from rfl] using (by omega : n < 9730)) he
              · by_cases hb9778 : n < 9778
                · exact rows_sound gaps 9730 rs9730 (by decide +kernel) n (by omega) (by simpa only [show rs9730.length = 48 from rfl] using (by omega : n < 9778)) he
                · exact rows_sound gaps 9778 rs9778 (by decide +kernel) n (by omega) (by simpa only [show rs9778.length = 48 from rfl] using (by omega : n < 9826)) he
            · by_cases hb9922 : n < 9922
              · by_cases hb9874 : n < 9874
                · exact rows_sound gaps 9826 rs9826 (by decide +kernel) n (by omega) (by simpa only [show rs9826.length = 48 from rfl] using (by omega : n < 9874)) he
                · exact rows_sound gaps 9874 rs9874 (by decide +kernel) n (by omega) (by simpa only [show rs9874.length = 48 from rfl] using (by omega : n < 9922)) he
              · by_cases hb9970 : n < 9970
                · exact rows_sound gaps 9922 rs9922 (by decide +kernel) n (by omega) (by simpa only [show rs9922.length = 48 from rfl] using (by omega : n < 9970)) he
                · exact rows_sound gaps 9970 rs9970 (by decide +kernel) n (by omega) (by simpa only [show rs9970.length = 48 from rfl] using (by omega : n < 10018)) he
          · by_cases hb10162 : n < 10162
            · by_cases hb10066 : n < 10066
              · exact rows_sound gaps 10018 rs10018 (by decide +kernel) n (by omega) (by simpa only [show rs10018.length = 48 from rfl] using (by omega : n < 10066)) he
              · by_cases hb10114 : n < 10114
                · exact rows_sound gaps 10066 rs10066 (by decide +kernel) n (by omega) (by simpa only [show rs10066.length = 48 from rfl] using (by omega : n < 10114)) he
                · exact rows_sound gaps 10114 rs10114 (by decide +kernel) n (by omega) (by simpa only [show rs10114.length = 48 from rfl] using (by omega : n < 10162)) he
            · by_cases hb10258 : n < 10258
              · by_cases hb10210 : n < 10210
                · exact rows_sound gaps 10162 rs10162 (by decide +kernel) n (by omega) (by simpa only [show rs10162.length = 48 from rfl] using (by omega : n < 10210)) he
                · exact rows_sound gaps 10210 rs10210 (by decide +kernel) n (by omega) (by simpa only [show rs10210.length = 48 from rfl] using (by omega : n < 10258)) he
              · by_cases hb10306 : n < 10306
                · exact rows_sound gaps 10258 rs10258 (by decide +kernel) n (by omega) (by simpa only [show rs10258.length = 48 from rfl] using (by omega : n < 10306)) he
                · exact rows_sound gaps 10306 rs10306 (by decide +kernel) n (by omega) (by simpa only [show rs10306.length = 48 from rfl] using (by omega : n < 10354)) he
      · by_cases hb10978 : n < 10978
        · by_cases hb10642 : n < 10642
          · by_cases hb10498 : n < 10498
            · by_cases hb10402 : n < 10402
              · exact rows_sound gaps 10354 rs10354 (by decide +kernel) n (by omega) (by simpa only [show rs10354.length = 48 from rfl] using (by omega : n < 10402)) he
              · by_cases hb10450 : n < 10450
                · exact rows_sound gaps 10402 rs10402 (by decide +kernel) n (by omega) (by simpa only [show rs10402.length = 48 from rfl] using (by omega : n < 10450)) he
                · exact rows_sound gaps 10450 rs10450 (by decide +kernel) n (by omega) (by simpa only [show rs10450.length = 48 from rfl] using (by omega : n < 10498)) he
            · by_cases hb10546 : n < 10546
              · exact rows_sound gaps 10498 rs10498 (by decide +kernel) n (by omega) (by simpa only [show rs10498.length = 48 from rfl] using (by omega : n < 10546)) he
              · by_cases hb10594 : n < 10594
                · exact rows_sound gaps 10546 rs10546 (by decide +kernel) n (by omega) (by simpa only [show rs10546.length = 48 from rfl] using (by omega : n < 10594)) he
                · exact rows_sound gaps 10594 rs10594 (by decide +kernel) n (by omega) (by simpa only [show rs10594.length = 48 from rfl] using (by omega : n < 10642)) he
          · by_cases hb10786 : n < 10786
            · by_cases hb10690 : n < 10690
              · exact rows_sound gaps 10642 rs10642 (by decide +kernel) n (by omega) (by simpa only [show rs10642.length = 48 from rfl] using (by omega : n < 10690)) he
              · by_cases hb10738 : n < 10738
                · exact rows_sound gaps 10690 rs10690 (by decide +kernel) n (by omega) (by simpa only [show rs10690.length = 48 from rfl] using (by omega : n < 10738)) he
                · exact rows_sound gaps 10738 rs10738 (by decide +kernel) n (by omega) (by simpa only [show rs10738.length = 48 from rfl] using (by omega : n < 10786)) he
            · by_cases hb10882 : n < 10882
              · by_cases hb10834 : n < 10834
                · exact rows_sound gaps 10786 rs10786 (by decide +kernel) n (by omega) (by simpa only [show rs10786.length = 48 from rfl] using (by omega : n < 10834)) he
                · exact rows_sound gaps 10834 rs10834 (by decide +kernel) n (by omega) (by simpa only [show rs10834.length = 48 from rfl] using (by omega : n < 10882)) he
              · by_cases hb10930 : n < 10930
                · exact rows_sound gaps 10882 rs10882 (by decide +kernel) n (by omega) (by simpa only [show rs10882.length = 48 from rfl] using (by omega : n < 10930)) he
                · exact rows_sound gaps 10930 rs10930 (by decide +kernel) n (by omega) (by simpa only [show rs10930.length = 48 from rfl] using (by omega : n < 10978)) he
        · by_cases hb11314 : n < 11314
          · by_cases hb11122 : n < 11122
            · by_cases hb11026 : n < 11026
              · exact rows_sound gaps 10978 rs10978 (by decide +kernel) n (by omega) (by simpa only [show rs10978.length = 48 from rfl] using (by omega : n < 11026)) he
              · by_cases hb11074 : n < 11074
                · exact rows_sound gaps 11026 rs11026 (by decide +kernel) n (by omega) (by simpa only [show rs11026.length = 48 from rfl] using (by omega : n < 11074)) he
                · exact rows_sound gaps 11074 rs11074 (by decide +kernel) n (by omega) (by simpa only [show rs11074.length = 48 from rfl] using (by omega : n < 11122)) he
            · by_cases hb11218 : n < 11218
              · by_cases hb11170 : n < 11170
                · exact rows_sound gaps 11122 rs11122 (by decide +kernel) n (by omega) (by simpa only [show rs11122.length = 48 from rfl] using (by omega : n < 11170)) he
                · exact rows_sound gaps 11170 rs11170 (by decide +kernel) n (by omega) (by simpa only [show rs11170.length = 48 from rfl] using (by omega : n < 11218)) he
              · by_cases hb11266 : n < 11266
                · exact rows_sound gaps 11218 rs11218 (by decide +kernel) n (by omega) (by simpa only [show rs11218.length = 48 from rfl] using (by omega : n < 11266)) he
                · exact rows_sound gaps 11266 rs11266 (by decide +kernel) n (by omega) (by simpa only [show rs11266.length = 48 from rfl] using (by omega : n < 11314)) he
          · by_cases hb11458 : n < 11458
            · by_cases hb11362 : n < 11362
              · exact rows_sound gaps 11314 rs11314 (by decide +kernel) n (by omega) (by simpa only [show rs11314.length = 48 from rfl] using (by omega : n < 11362)) he
              · by_cases hb11410 : n < 11410
                · exact rows_sound gaps 11362 rs11362 (by decide +kernel) n (by omega) (by simpa only [show rs11362.length = 48 from rfl] using (by omega : n < 11410)) he
                · exact rows_sound gaps 11410 rs11410 (by decide +kernel) n (by omega) (by simpa only [show rs11410.length = 48 from rfl] using (by omega : n < 11458)) he
            · by_cases hb11554 : n < 11554
              · by_cases hb11506 : n < 11506
                · exact rows_sound gaps 11458 rs11458 (by decide +kernel) n (by omega) (by simpa only [show rs11458.length = 48 from rfl] using (by omega : n < 11506)) he
                · exact rows_sound gaps 11506 rs11506 (by decide +kernel) n (by omega) (by simpa only [show rs11506.length = 48 from rfl] using (by omega : n < 11554)) he
              · by_cases hb11602 : n < 11602
                · exact rows_sound gaps 11554 rs11554 (by decide +kernel) n (by omega) (by simpa only [show rs11554.length = 48 from rfl] using (by omega : n < 11602)) he
                · exact rows_sound gaps 11602 rs11602 (by decide +kernel) n (by omega) (by simpa only [show rs11602.length = 48 from rfl] using (by omega : n < 11650)) he
    · by_cases hb12946 : n < 12946
      · by_cases hb12274 : n < 12274
        · by_cases hb11938 : n < 11938
          · by_cases hb11794 : n < 11794
            · by_cases hb11698 : n < 11698
              · exact rows_sound gaps 11650 rs11650 (by decide +kernel) n (by omega) (by simpa only [show rs11650.length = 48 from rfl] using (by omega : n < 11698)) he
              · by_cases hb11746 : n < 11746
                · exact rows_sound gaps 11698 rs11698 (by decide +kernel) n (by omega) (by simpa only [show rs11698.length = 48 from rfl] using (by omega : n < 11746)) he
                · exact rows_sound gaps 11746 rs11746 (by decide +kernel) n (by omega) (by simpa only [show rs11746.length = 48 from rfl] using (by omega : n < 11794)) he
            · by_cases hb11842 : n < 11842
              · exact rows_sound gaps 11794 rs11794 (by decide +kernel) n (by omega) (by simpa only [show rs11794.length = 48 from rfl] using (by omega : n < 11842)) he
              · by_cases hb11890 : n < 11890
                · exact rows_sound gaps 11842 rs11842 (by decide +kernel) n (by omega) (by simpa only [show rs11842.length = 48 from rfl] using (by omega : n < 11890)) he
                · exact rows_sound gaps 11890 rs11890 (by decide +kernel) n (by omega) (by simpa only [show rs11890.length = 48 from rfl] using (by omega : n < 11938)) he
          · by_cases hb12082 : n < 12082
            · by_cases hb11986 : n < 11986
              · exact rows_sound gaps 11938 rs11938 (by decide +kernel) n (by omega) (by simpa only [show rs11938.length = 48 from rfl] using (by omega : n < 11986)) he
              · by_cases hb12034 : n < 12034
                · exact rows_sound gaps 11986 rs11986 (by decide +kernel) n (by omega) (by simpa only [show rs11986.length = 48 from rfl] using (by omega : n < 12034)) he
                · exact rows_sound gaps 12034 rs12034 (by decide +kernel) n (by omega) (by simpa only [show rs12034.length = 48 from rfl] using (by omega : n < 12082)) he
            · by_cases hb12178 : n < 12178
              · by_cases hb12130 : n < 12130
                · exact rows_sound gaps 12082 rs12082 (by decide +kernel) n (by omega) (by simpa only [show rs12082.length = 48 from rfl] using (by omega : n < 12130)) he
                · exact rows_sound gaps 12130 rs12130 (by decide +kernel) n (by omega) (by simpa only [show rs12130.length = 48 from rfl] using (by omega : n < 12178)) he
              · by_cases hb12226 : n < 12226
                · exact rows_sound gaps 12178 rs12178 (by decide +kernel) n (by omega) (by simpa only [show rs12178.length = 48 from rfl] using (by omega : n < 12226)) he
                · exact rows_sound gaps 12226 rs12226 (by decide +kernel) n (by omega) (by simpa only [show rs12226.length = 48 from rfl] using (by omega : n < 12274)) he
        · by_cases hb12610 : n < 12610
          · by_cases hb12418 : n < 12418
            · by_cases hb12322 : n < 12322
              · exact rows_sound gaps 12274 rs12274 (by decide +kernel) n (by omega) (by simpa only [show rs12274.length = 48 from rfl] using (by omega : n < 12322)) he
              · by_cases hb12370 : n < 12370
                · exact rows_sound gaps 12322 rs12322 (by decide +kernel) n (by omega) (by simpa only [show rs12322.length = 48 from rfl] using (by omega : n < 12370)) he
                · exact rows_sound gaps 12370 rs12370 (by decide +kernel) n (by omega) (by simpa only [show rs12370.length = 48 from rfl] using (by omega : n < 12418)) he
            · by_cases hb12514 : n < 12514
              · by_cases hb12466 : n < 12466
                · exact rows_sound gaps 12418 rs12418 (by decide +kernel) n (by omega) (by simpa only [show rs12418.length = 48 from rfl] using (by omega : n < 12466)) he
                · exact rows_sound gaps 12466 rs12466 (by decide +kernel) n (by omega) (by simpa only [show rs12466.length = 48 from rfl] using (by omega : n < 12514)) he
              · by_cases hb12562 : n < 12562
                · exact rows_sound gaps 12514 rs12514 (by decide +kernel) n (by omega) (by simpa only [show rs12514.length = 48 from rfl] using (by omega : n < 12562)) he
                · exact rows_sound gaps 12562 rs12562 (by decide +kernel) n (by omega) (by simpa only [show rs12562.length = 48 from rfl] using (by omega : n < 12610)) he
          · by_cases hb12754 : n < 12754
            · by_cases hb12658 : n < 12658
              · exact rows_sound gaps 12610 rs12610 (by decide +kernel) n (by omega) (by simpa only [show rs12610.length = 48 from rfl] using (by omega : n < 12658)) he
              · by_cases hb12706 : n < 12706
                · exact rows_sound gaps 12658 rs12658 (by decide +kernel) n (by omega) (by simpa only [show rs12658.length = 48 from rfl] using (by omega : n < 12706)) he
                · exact rows_sound gaps 12706 rs12706 (by decide +kernel) n (by omega) (by simpa only [show rs12706.length = 48 from rfl] using (by omega : n < 12754)) he
            · by_cases hb12850 : n < 12850
              · by_cases hb12802 : n < 12802
                · exact rows_sound gaps 12754 rs12754 (by decide +kernel) n (by omega) (by simpa only [show rs12754.length = 48 from rfl] using (by omega : n < 12802)) he
                · exact rows_sound gaps 12802 rs12802 (by decide +kernel) n (by omega) (by simpa only [show rs12802.length = 48 from rfl] using (by omega : n < 12850)) he
              · by_cases hb12898 : n < 12898
                · exact rows_sound gaps 12850 rs12850 (by decide +kernel) n (by omega) (by simpa only [show rs12850.length = 48 from rfl] using (by omega : n < 12898)) he
                · exact rows_sound gaps 12898 rs12898 (by decide +kernel) n (by omega) (by simpa only [show rs12898.length = 48 from rfl] using (by omega : n < 12946)) he
      · by_cases hb13618 : n < 13618
        · by_cases hb13282 : n < 13282
          · by_cases hb13090 : n < 13090
            · by_cases hb12994 : n < 12994
              · exact rows_sound gaps 12946 rs12946 (by decide +kernel) n (by omega) (by simpa only [show rs12946.length = 48 from rfl] using (by omega : n < 12994)) he
              · by_cases hb13042 : n < 13042
                · exact rows_sound gaps 12994 rs12994 (by decide +kernel) n (by omega) (by simpa only [show rs12994.length = 48 from rfl] using (by omega : n < 13042)) he
                · exact rows_sound gaps 13042 rs13042 (by decide +kernel) n (by omega) (by simpa only [show rs13042.length = 48 from rfl] using (by omega : n < 13090)) he
            · by_cases hb13186 : n < 13186
              · by_cases hb13138 : n < 13138
                · exact rows_sound gaps 13090 rs13090 (by decide +kernel) n (by omega) (by simpa only [show rs13090.length = 48 from rfl] using (by omega : n < 13138)) he
                · exact rows_sound gaps 13138 rs13138 (by decide +kernel) n (by omega) (by simpa only [show rs13138.length = 48 from rfl] using (by omega : n < 13186)) he
              · by_cases hb13234 : n < 13234
                · exact rows_sound gaps 13186 rs13186 (by decide +kernel) n (by omega) (by simpa only [show rs13186.length = 48 from rfl] using (by omega : n < 13234)) he
                · exact rows_sound gaps 13234 rs13234 (by decide +kernel) n (by omega) (by simpa only [show rs13234.length = 48 from rfl] using (by omega : n < 13282)) he
          · by_cases hb13426 : n < 13426
            · by_cases hb13330 : n < 13330
              · exact rows_sound gaps 13282 rs13282 (by decide +kernel) n (by omega) (by simpa only [show rs13282.length = 48 from rfl] using (by omega : n < 13330)) he
              · by_cases hb13378 : n < 13378
                · exact rows_sound gaps 13330 rs13330 (by decide +kernel) n (by omega) (by simpa only [show rs13330.length = 48 from rfl] using (by omega : n < 13378)) he
                · exact rows_sound gaps 13378 rs13378 (by decide +kernel) n (by omega) (by simpa only [show rs13378.length = 48 from rfl] using (by omega : n < 13426)) he
            · by_cases hb13522 : n < 13522
              · by_cases hb13474 : n < 13474
                · exact rows_sound gaps 13426 rs13426 (by decide +kernel) n (by omega) (by simpa only [show rs13426.length = 48 from rfl] using (by omega : n < 13474)) he
                · exact rows_sound gaps 13474 rs13474 (by decide +kernel) n (by omega) (by simpa only [show rs13474.length = 48 from rfl] using (by omega : n < 13522)) he
              · by_cases hb13570 : n < 13570
                · exact rows_sound gaps 13522 rs13522 (by decide +kernel) n (by omega) (by simpa only [show rs13522.length = 48 from rfl] using (by omega : n < 13570)) he
                · exact rows_sound gaps 13570 rs13570 (by decide +kernel) n (by omega) (by simpa only [show rs13570.length = 48 from rfl] using (by omega : n < 13618)) he
        · by_cases hb13954 : n < 13954
          · by_cases hb13762 : n < 13762
            · by_cases hb13666 : n < 13666
              · exact rows_sound gaps 13618 rs13618 (by decide +kernel) n (by omega) (by simpa only [show rs13618.length = 48 from rfl] using (by omega : n < 13666)) he
              · by_cases hb13714 : n < 13714
                · exact rows_sound gaps 13666 rs13666 (by decide +kernel) n (by omega) (by simpa only [show rs13666.length = 48 from rfl] using (by omega : n < 13714)) he
                · exact rows_sound gaps 13714 rs13714 (by decide +kernel) n (by omega) (by simpa only [show rs13714.length = 48 from rfl] using (by omega : n < 13762)) he
            · by_cases hb13858 : n < 13858
              · by_cases hb13810 : n < 13810
                · exact rows_sound gaps 13762 rs13762 (by decide +kernel) n (by omega) (by simpa only [show rs13762.length = 48 from rfl] using (by omega : n < 13810)) he
                · exact rows_sound gaps 13810 rs13810 (by decide +kernel) n (by omega) (by simpa only [show rs13810.length = 48 from rfl] using (by omega : n < 13858)) he
              · by_cases hb13906 : n < 13906
                · exact rows_sound gaps 13858 rs13858 (by decide +kernel) n (by omega) (by simpa only [show rs13858.length = 48 from rfl] using (by omega : n < 13906)) he
                · exact rows_sound gaps 13906 rs13906 (by decide +kernel) n (by omega) (by simpa only [show rs13906.length = 48 from rfl] using (by omega : n < 13954)) he
          · by_cases hb14098 : n < 14098
            · by_cases hb14002 : n < 14002
              · exact rows_sound gaps 13954 rs13954 (by decide +kernel) n (by omega) (by simpa only [show rs13954.length = 48 from rfl] using (by omega : n < 14002)) he
              · by_cases hb14050 : n < 14050
                · exact rows_sound gaps 14002 rs14002 (by decide +kernel) n (by omega) (by simpa only [show rs14002.length = 48 from rfl] using (by omega : n < 14050)) he
                · exact rows_sound gaps 14050 rs14050 (by decide +kernel) n (by omega) (by simpa only [show rs14050.length = 48 from rfl] using (by omega : n < 14098)) he
            · by_cases hb14194 : n < 14194
              · by_cases hb14146 : n < 14146
                · exact rows_sound gaps 14098 rs14098 (by decide +kernel) n (by omega) (by simpa only [show rs14098.length = 48 from rfl] using (by omega : n < 14146)) he
                · exact rows_sound gaps 14146 rs14146 (by decide +kernel) n (by omega) (by simpa only [show rs14146.length = 48 from rfl] using (by omega : n < 14194)) he
              · by_cases hb14242 : n < 14242
                · exact rows_sound gaps 14194 rs14194 (by decide +kernel) n (by omega) (by simpa only [show rs14194.length = 48 from rfl] using (by omega : n < 14242)) he
                · exact rows_sound gaps 14242 rs14242 (by decide +kernel) n (by omega) (by simpa only [show rs14242.length = 3 from rfl] using (by omega : n < 14245)) he
