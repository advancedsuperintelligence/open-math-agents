import OMAStatements.S_mo_215848

/-!
A quadrilateral with horizontal radii 1 and 2 has lifted vertices
at alternating heights 0 and 4. The geometric median above the origin
is attained at height 4/3. The Hausdorff area of the fan is minimized
at the different height 4/5.
-/

namespace MedianDiamond

open OMA.S_mo_215848
open MeasureTheory Set
open scoped ENNReal Matrix

noncomputable def length (x y z : ℝ) := Real.sqrt (x^2 + y^2 + z^2)

noncomputable def total (x y z : ℝ) :=
  length (1-x) y (-z) + length x (2-y) (4-z) +
  length (1+x) y (-z) + length x (2+y) (4-z)

private lemma support (x y z : ℝ) : 3*x + 4*z ≤ 5*length x y z := by
  have h := Real.sq_sqrt (show 0 ≤ x^2 + y^2 + z^2 by positivity)
  have hn : 0 ≤ length x y z := Real.sqrt_nonneg _
  change length x y z ^ 2 = _ at h
  by_contra! hh
  have hprod := mul_pos (sub_pos.mpr hh)
    (show 0 < 3*x + 4*z + 5*length x y z by linarith)
  nlinarith [sq_nonneg (4*x-3*z), sq_nonneg y]

private lemma supportY (x y z : ℝ) : 3*y + 4*z ≤ 5*length x y z := by
  simpa [length, add_comm (y^2) (x^2)] using support y x z

theorem min_distance (x y z : ℝ) : 10 ≤ total x y z := by
  have a := support (1-x) y z
  have b := supportY x (2-y) (4-z)
  have c := support (1+x) y z
  have d := supportY x (2+y) (4-z)
  unfold total
  simp only [length, neg_sq] at *
  linarith

theorem median_value : total 0 0 (4/3) = 10 := by
  unfold total length
  norm_num

def areaRadicand (h : ℝ) := 4 + 4*h^2 + (4-h)^2

theorem area_gap (h : ℝ) :
    areaRadicand h - areaRadicand (4/5) = 5*(h-4/5)^2 := by
  unfold areaRadicand
  ring

theorem minimizes_areaRadicand (h : ℝ) :
    areaRadicand (4/5) ≤ areaRadicand h := by
  nlinarith [area_gap h, sq_nonneg (h-4/5)]

theorem discrepancy : total 0 0 (4/3) < total 0 0 (4/5) := by
  rw [median_value]
  norm_num [total, length]
  have h1 : (32/5 : ℝ) < Real.sqrt 41 := (Real.lt_sqrt (by norm_num)).2 (by norm_num)
  have h2 : (93/5 : ℝ) < Real.sqrt 356 := (Real.lt_sqrt (by norm_num)).2 (by norm_num)
  linarith

noncomputable def v : Fin 4 → EuclideanSpace ℝ (Fin 2) :=
  ![WithLp.toLp 2 ![1,0], WithLp.toLp 2 ![0,2], WithLp.toLp 2 ![-1,0], WithLp.toLp 2 ![0,-2]]

noncomputable def u : Fin 4 → ℝ := ![0,4,0,4]

noncomputable def piece (i : Fin 4) : Set (EuclideanSpace ℝ (Fin 2)) :=
  convexHull ℝ {0, v i, v (finRotate 4 i)}

noncomputable def Fx (h : ℝ) (p : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 3) :=
  lift p (h - h * |p 0| + (4 - h) * |p 1| / 2)

lemma Fx_injective (h : ℝ) : Function.Injective (Fx h) := by
  intro p q e
  ext j
  fin_cases j
  · exact congrArg (fun z : EuclideanSpace ℝ (Fin 3) => z 0) e
  · exact congrArg (fun z : EuclideanSpace ℝ (Fin 3) => z 1) e

noncomputable def sx : Fin 4 → ℝ := ![1,-1,-1,1]
noncomputable def sy : Fin 4 → ℝ := ![1,1,-1,-1]

private def coordL (j : Fin 2) : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ :=
  { toFun := fun x => x j
    map_add' := fun x y => rfl
    map_smul' := fun r x => rfl }

private lemma half (j : Fin 2) (s : ℝ) :
    Convex ℝ {p : EuclideanSpace ℝ (Fin 2) | 0 ≤ s * p j} :=
  convex_halfSpace_ge ((s • coordL j).isLinear) 0

lemma piece_signs (i : Fin 4) {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ piece i) :
    0 ≤ sx i * p 0 ∧ 0 ≤ sy i * p 1 := by
  apply convexHull_min (s := ({0, v i, v (finRotate 4 i)} : Set (EuclideanSpace ℝ (Fin 2))))
    (t := {p | 0 ≤ sx i * p 0} ∩ {p | 0 ≤ sy i * p 1}) ?_ ((half 0 _).inter (half 1 _)) hp
  intro q hq
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq
  have rot : finRotate 4 i = (![1,2,3,0] : Fin 4 → Fin 4) i := by
    fin_cases i <;> decide
  rw [rot] at hq
  rcases hq with rfl | rfl | rfl <;> fin_cases i <;>
    norm_num [sx, sy, v, Set.mem_inter_iff, Set.mem_ofPred_eq, PiLp.toLp_apply]
  · change (-1 : ℝ) ≤ 0 ∧ 0 ≤ (0 : ℝ)
    norm_num
  · change (0 : ℝ) ≤ 0 ∧ (-2 : ℝ) ≤ 0
    norm_num

lemma piece_abs (i : Fin 4) :
    ∃ s t : ℝ, s^2 = 1 ∧ t^2 = 1 ∧
      ∀ p ∈ piece i, |p 0| = s * p 0 ∧ |p 1| = t * p 1 := by
  refine ⟨sx i, sy i, ?_, ?_, ?_⟩
  · fin_cases i <;> norm_num [sx]
  · fin_cases i <;> norm_num [sy]
  · intro p hp
    obtain ⟨hx, hy⟩ := piece_signs i hp
    fin_cases i <;> norm_num [sx, sy] at hx hy ⊢ <;>
      simp_all only [abs_of_nonneg, abs_of_nonpos, and_self]

lemma piece_compact (i : Fin 4) : IsCompact (piece i) :=
  (Set.toFinite ({0, v i, v (finRotate 4 i)} : Set (EuclideanSpace ℝ (Fin 2)))).isCompact_convexHull ℝ

lemma piece_measurable (i : Fin 4) : MeasurableSet (piece i) := (piece_compact i).measurableSet

private noncomputable def linearQuarter (a b : ℝ) :
    EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) where
  toFun p := lift p (a * p 0 + b * p 1)
  map_add' p q := by
    ext j
    fin_cases j <;> simp [lift, PiLp.toLp_apply, PiLp.add_apply] <;> ring
  map_smul' r p := by
    ext j
    fin_cases j <;> simp [lift, PiLp.toLp_apply, PiLp.smul_apply] <;> ring

private noncomputable def affineQuarter (a b h : ℝ) :
    EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] EuclideanSpace ℝ (Fin 3) :=
  (AffineMap.const ℝ _ (lift 0 h)) + (linearQuarter a b).toAffineMap

private lemma affineQuarter_eq (a b h : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    affineQuarter a b h p = lift p (h + a*p 0 + b*p 1) := by
  ext j
  fin_cases j <;> simp [affineQuarter, linearQuarter, lift, PiLp.toLp_apply, PiLp.add_apply] <;> ring

private lemma Fx_aff (i : Fin 4) (h : ℝ) {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ piece i) :
    Fx h p = affineQuarter (-h * sx i) ((4-h)*sy i/2) h p := by
  rw [affineQuarter_eq]
  obtain ⟨hx,hy⟩ := piece_signs i hp
  simp only [Fx]
  congr 1
  fin_cases i <;> norm_num [sx, sy] at hx hy ⊢ <;>
    simp only [abs_of_nonneg, abs_of_nonpos, hx, hy] <;> ring

private lemma Fx_v (h : ℝ) (i : Fin 4) : Fx h (v i) = lift (v i) (u i) := by
  fin_cases i <;> simp [Fx, v, u, PiLp.toLp_apply] <;> congr 1 <;> ring

private lemma Fx_zero (h : ℝ) : Fx h 0 = lift 0 h := by simp [Fx]

lemma fanGraph_eq_image (h : ℝ) : fanGraph 4 v u 0 h = Fx h '' (⋃ i, piece i) := by
  rw [Set.image_iUnion]
  apply Set.iUnion_congr
  intro i
  let A := affineQuarter (-h * sx i) ((4-h)*sy i/2) h
  have eq : Set.EqOn (Fx h) A (piece i) := fun _ hp => Fx_aff i h hp
  rw [Set.EqOn.image_eq eq, piece, A.image_convexHull]
  have vert (p) (hp : p ∈ ({0, v i, v (finRotate 4 i)} : Set (EuclideanSpace ℝ (Fin 2)))) :
      A p = Fx h p := (eq (subset_convexHull ℝ _ hp)).symm
  simp only [Set.image_insert_eq, Set.image_singleton]
  rw [vert 0 (by simp), vert (v i) (by simp), vert (v (finRotate 4 i)) (by simp), Fx_zero, Fx_v, Fx_v]

abbrev Plane := EuclideanSpace ℝ (Fin 2)
abbrev Space := EuclideanSpace ℝ (Fin 3)

noncomputable def slope (a b : ℝ) : Plane →ₗ[ℝ] Space :=
  (!![1, 0; 0, 1; a, b] : Matrix (Fin 3) (Fin 2) ℝ).toEuclideanLin

theorem slope_apply (a b : ℝ) (p : Plane) :
    slope a b p = WithLp.toLp 2 ![p 0, p 1, a*p 0 + b*p 1] := by
  ext i
  fin_cases i <;> simp [slope, Matrix.toEuclideanLin_apply, Matrix.mulVec, dotProduct,
    Fin.sum_univ_two]

theorem slope_gram (a b : ℝ) : (slope a b).normDet ^ 2 = 1 + a^2 + b^2 := by
  have h := (slope a b).normDet_sq_eq_det_gram (EuclideanSpace.basisFun (Fin 2) ℝ)
  simp [Matrix.det_fin_two, Matrix.gram, slope_apply, EuclideanSpace.basisFun_apply,
    EuclideanSpace.single_apply, PiLp.inner_apply, Fin.sum_univ_three] at h
  rw [h]
  ring

noncomputable def factor (h : ℝ) : ℝ := Real.sqrt (1+h^2+((4-h)/2)^2)

theorem factor_min (h : ℝ) : factor (4/5) ≤ factor h := by
  apply Real.sqrt_le_sqrt
  nlinarith [sq_nonneg (h-4/5)]

noncomputable def sheet (a b h : ℝ) (p : Plane) : Space :=
  WithLp.toLp 2 ![p 0, p 1, h+a*p 0+b*p 1]

theorem sheet_measure (a b h : ℝ) (S : Set Plane) :
    μHE[2] (sheet a b h '' S) = ENNReal.ofReal (slope a b).normDet * volume S := by
  let c : Space := WithLp.toLp 2 ![0,0,h]
  have hi : Isometry (fun q : Space => c + q) := by
    intro p q
    simp
  have eqn : sheet a b h = (fun q : Space => c + q) ∘ slope a b := by
    funext p
    rw [Function.comp_apply,slope_apply]
    ext i
    fin_cases i <;> simp [sheet,c,add_assoc]
  rw [eqn, Set.image_comp, hi.euclideanHausdorffMeasure_image]
  simpa only [finrank_euclideanSpace_fin] using
    (slope a b).euclideanHausdorffMeasure_image_eq_normDet_mul_volume S

theorem signed_measure (h s t : ℝ) (hs : s^2=1) (ht : t^2=1) (S : Set Plane) :
    μHE[2] (sheet (-h*s) ((4-h)*t/2) h '' S) = ENNReal.ofReal (factor h) * volume S := by
  rw [sheet_measure]
  congr 2
  rw [factor, ← Real.sqrt_sq ((slope (-h*s) ((4-h)*t/2)).normDet_nonneg), slope_gram]
  congr 1
  ring_nf at hs ht ⊢
  rw [hs,ht]
  ring

theorem measure_image_glue {X Y I : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {f : X → Y} (hf : MeasurableEmbedding f) (μ : Measure X) (ν : Measure Y)
    (pieces : I → Set X) (hm : ∀ i, MeasurableSet (pieces i)) (c : ℝ≥0∞)
    (hc : ∀ i (T : Set X), T ⊆ pieces i → ν (f '' T) = c * μ T)
    (indices : Finset I) (T : Set X) (hT : MeasurableSet T)
    (cover : T ⊆ ⋃ i ∈ indices, pieces i) : ν (f '' T) = c * μ T := by
  classical
  induction indices using Finset.induction_on generalizing T with
  | empty =>
    have : T = ∅ := by simpa using cover
    simp [this]
  | insert i indices hi ih =>
    let U := T ∩ pieces i
    let V := T \ pieces i
    have split : U ∪ V = T := by exact Set.inter_union_sdiff _ _
    have hd : Disjoint U V := disjoint_left.mpr fun x hu hv => hv.2 hu.2
    have hdf : Disjoint (f '' U) (f '' V) := by
      apply disjoint_left.mpr
      rintro _ ⟨u,hu,rfl⟩ ⟨v,hv,h⟩
      exact (disjoint_left.mp hd hu) (hf.injective h ▸ hv)
    have hVm : MeasurableSet V := hT.diff (hm i)
    have hcv : V ⊆ ⋃ j ∈ indices, pieces j := by
      intro x hx
      have H := cover hx.1
      simp only [Finset.mem_insert, iUnion_iUnion_eq_or_left] at H
      exact H.resolve_left hx.2
    calc
      ν (f '' T) = ν (f '' U ∪ f '' V) := by rw [← Set.image_union, split]
      _ = ν (f '' U) + ν (f '' V) := measure_union hdf (hf.measurableSet_image.mpr hVm)
      _ = c * μ U + c * μ V := by rw [hc i U (fun _ h => h.2), ih V hVm hcv]
      _ = c * μ T := by rw [← mul_add, ← measure_union hd hVm, split]

theorem dist_sum (q : EuclideanSpace ℝ (Fin 3)) :
    (∑ i : Fin 4, dist q (lift (v i) (u i))) = total (q 0) (q 1) (q 2) := by
  simp [Fin.sum_univ_succ, EuclideanSpace.dist_eq, Real.dist_eq, sq_abs,
    lift, v, u, total, length, PiLp.toLp_apply]
  <;> ring_nf

theorem is_geom_median :
    IsGeometricMedian (fun i => lift (v i) (u i)) (lift 0 (4 / 3)) := by
  intro q
  rw [dist_sum, dist_sum]
  change total 0 0 (4/3) ≤ _
  rw [median_value]
  exact min_distance _ _ _

theorem not_geom_median :
    ¬ IsGeometricMedian (fun i => lift (v i) (u i)) (lift 0 (4 / 5)) := by
  intro h
  have hle := h (lift 0 (4 / 3))
  rw [dist_sum, dist_sum] at hle
  exact (not_le_of_gt discrepancy) hle

private lemma diamondV0 : v 0 = WithLp.toLp 2 ![1,0] := rfl
private lemma diamondU0 : u 0 = 0 := rfl
private lemma diamondR0 : finRotate 4 0 = 1 := by decide
private lemma diamondV1 : v 1 = WithLp.toLp 2 ![0,2] := rfl
private lemma diamondU1 : u 1 = 4 := rfl
private lemma diamondR1 : finRotate 4 1 = 2 := by decide
private lemma diamondV2 : v 2 = WithLp.toLp 2 ![-1,0] := rfl
private lemma diamondU2 : u 2 = 0 := rfl
private lemma diamondR2 : finRotate 4 2 = 3 := by decide
private lemma diamondV3 : v 3 = WithLp.toLp 2 ![0,-2] := rfl
private lemma diamondU3 : u 3 = 4 := rfl
private lemma diamondR3 : finRotate 4 3 = 0 := by decide

theorem convex_vertices : IsConvexPolygon 4 v := by
  intro i j hji hjn
  fin_cases i <;> fin_cases j
  · exact (hji rfl).elim
  · exact (hjn rfl).elim
  · change (0:ℝ) < ((0) - (1)) * ((0) - (0)) - ((2) - (0)) * ((-1) - (1))
    norm_num
  · change (0:ℝ) < ((0) - (1)) * ((-2) - (0)) - ((2) - (0)) * ((0) - (1))
    norm_num
  · change (0:ℝ) < ((-1) - (0)) * ((0) - (2)) - ((0) - (2)) * ((1) - (0))
    norm_num
  · exact (hji rfl).elim
  · exact (hjn rfl).elim
  · change (0:ℝ) < ((-1) - (0)) * ((-2) - (2)) - ((0) - (2)) * ((0) - (0))
    norm_num
  · change (0:ℝ) < ((0) - (-1)) * ((0) - (0)) - ((-2) - (0)) * ((1) - (-1))
    norm_num
  · change (0:ℝ) < ((0) - (-1)) * ((2) - (0)) - ((-2) - (0)) * ((0) - (-1))
    norm_num
  · exact (hji rfl).elim
  · exact (hjn rfl).elim
  · exact (hjn rfl).elim
  · change (0:ℝ) < ((1) - (0)) * ((2) - (-2)) - ((0) - (-2)) * ((0) - (0))
    norm_num
  · change (0:ℝ) < ((1) - (0)) * ((0) - (-2)) - ((0) - (-2)) * ((-1) - (0))
    norm_num
  · exact (hji rfl).elim

theorem interior_center : (0 : EuclideanSpace ℝ (Fin 2)) ∈ interior (convexHull ℝ (Set.range v)) := by
  let U : Set (EuclideanSpace ℝ (Fin 2)) := {q | q 0 ∈ Set.Ioo (-(1/2:ℝ)) (1/2)} ∩
    {q | q 1 ∈ Set.Ioo (-(1/2:ℝ)) (1/2)}
  have hOpen : IsOpen U := by
    exact (isOpen_Ioo.preimage (by fun_prop : Continuous (fun q : EuclideanSpace ℝ (Fin 2) => q 0))).inter
      (isOpen_Ioo.preimage (by fun_prop : Continuous (fun q : EuclideanSpace ℝ (Fin 2) => q 1)))
  have hz : 0 ∈ U := by norm_num [U]
  refine mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset (hOpen.mem_nhds hz) ?_)
  intro q hq
  obtain ⟨⟨hx1,hx2⟩,⟨hy1,hy2⟩⟩ := hq
  have hv (i : Fin 4) := (subset_convexHull ℝ (Set.range v)) (Set.mem_range_self i)
  have hcv := convex_convexHull ℝ (Set.range v)
  have ha := hcv (hv 0) (hv 2)
    (show 0 ≤ 1/2 + q 0 by linarith) (show 0 ≤ 1/2 - q 0 by linarith)
    (show (1/2 + q 0) + (1/2 - q 0) = 1 by ring)
  have hb := hcv (hv 1) (hv 3)
    (show 0 ≤ (1 + q 1)/2 by linarith) (show 0 ≤ (1 - q 1)/2 by linarith)
    (show (1 + q 1)/2 + (1 - q 1)/2 = 1 by ring)
  have hc := hcv ha hb (show (0:ℝ) ≤ 1/2 by norm_num) (show (0:ℝ) ≤ 1/2 by norm_num)
    (show (1/2 : ℝ) + 1/2 = 1 by norm_num)
  convert hc using 1
  ext i
  fin_cases i <;> norm_num [diamondV0, diamondU0, diamondR0, diamondV1, diamondU1, diamondR1, diamondV2, diamondU2, diamondR2, diamondV3, diamondU3, diamondR3] <;> ring

theorem noncoplanar_vertices : ¬ Coplanar ℝ (Set.range fun i => lift (v i) (u i)) := by
  have ha : AffineIndependent ℝ (fun i => lift (v i) (u i)) := by
    rw [affineIndependent_iff_of_fintype]
    intro w hw hsum i
    rw [Finset.weightedVSub_eq_linear_combination _ hw] at hsum
    simp only [Fin.sum_univ_four] at hw hsum
    have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 3) => z 0) hsum
    have h1 := congrArg (fun z : EuclideanSpace ℝ (Fin 3) => z 1) hsum
    have h2 := congrArg (fun z : EuclideanSpace ℝ (Fin 3) => z 2) hsum
    norm_num [lift, diamondV0, diamondU0, diamondR0, diamondV1, diamondU1, diamondR1, diamondV2, diamondU2, diamondR2, diamondV3, diamondU3, diamondR3] at h0 h1 h2
    change w 0 * 0 + w 1 * 4 + w 2 * 0 + w 3 * 4 = 0 at h2
    have hz0 : w 0 = 0 := by linarith only [h0,h1,h2,hw]
    have hz1 : w 1 = 0 := by linarith only [h0,h1,h2,hw]
    have hz2 : w 2 = 0 := by linarith only [h0,h1,h2,hw]
    have hz3 : w 3 = 0 := by linarith only [h0,h1,h2,hw]
    fin_cases i <;> first | exact hz0 | exact hz1 | exact hz2 | exact hz3
  have hd := ha.finrank_vectorSpan (n := 3) (by decide)
  intro hc
  have := hc.finrank_le_two
  omega

theorem fan_formula (h : ℝ) :
    fanArea 4 v u 0 h = ENNReal.ofReal (factor h) * volume (⋃ i, piece i) := by
  classical
  have hcont : Continuous (Fx h) := by
    unfold Fx lift
    apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
    apply continuous_pi
    intro i
    fin_cases i <;> simp only [Function.comp_def, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_succ] <;> fun_prop
  rw [fanArea, fanGraph_eq_image]
  refine measure_image_glue (hcont.measurableEmbedding (Fx_injective h))
    volume _ piece piece_measurable _ ?_ Finset.univ _ (.iUnion piece_measurable) (by simp)
  intro i T hT
  obtain ⟨s,t,hs,ht,habs⟩ := piece_abs i
  have eq : Set.EqOn (Fx h) (sheet (-h*s) ((4-h)*t/2) h) T := by
    intro p hp
    obtain ⟨hx,hy⟩ := habs p (hT hp)
    change lift p _ = lift p _
    rw [hx, hy]
    congr 1 <;> ring
  rw [eq.image_eq]
  exact signed_measure h s t hs ht T

theorem fan_min : ∀ h' : ℝ, fanArea 4 v u 0 (4 / 5) ≤ fanArea 4 v u 0 h' := by
  intro h
  rw [fan_formula, fan_formula]
  exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (factor_min h)) (by positivity)

end MedianDiamond

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_215848.main) := by
  intro claim
  apply MedianDiamond.not_geom_median
  exact claim 4 MedianDiamond.v MedianDiamond.u 0 (by norm_num)
    MedianDiamond.convex_vertices MedianDiamond.interior_center MedianDiamond.noncoplanar_vertices
    ⟨4/3, MedianDiamond.is_geom_median⟩ (4/5) MedianDiamond.fan_min
