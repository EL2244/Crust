import HelpersCores.Statement.Values
import NunatakCores.Proof.Local.Basic
import Common.Tools.Mean
/-! # The stored value, weights and sums -/
noncomputable section
namespace HelpersCores
open Classical Finset Function Common Common.KeyOnly Common.Slots Polynomial
open Nunatak.Protocol (ModPair)
open NunatakCores (Profile Draw Chal up)
open NunatakCores.Plain (Widths Scene shift)

theorem app_nsmul (A : Mat) (n : ℕ) (v : Vec 5 Fq) : A.app (n • v) = n • A.app v := map_nsmul A.lin n v
theorem scale_nsmul {m : ℕ} (c : Chal) (n : ℕ) (v : Vec m Fq) : scale c (n • v) = n • scale c v := map_nsmul (scaleLin Fq m c) n v

theorem low_eq {p : Profile} (κ : Scene p) (A : Mat) (x : Draw p) (s : Pair) (c : Chal) :
    κ.low x s c = 2 • A.app (x.resp s c) - 16 • scale c (image A s) + StagedHelpers.offset A κ.arc.g + stored κ A x.items := by
  funext i
  simp only [Scene.low, Draw.resp, stored, Draw.xi', Common.image, app_add, app_smul, app_scale, scale_add, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
    smul_eq_mul, nsmul_eq_mul, Pi.mul_apply, Pi.natCast_apply]
  push_cast; ring

theorem identity : Identity := fun p w κ A x => ⟨fun h => by
  have g : modq (fun i => 2 * ((κ.arc.g i).val : ℤ) + 1) = (2 : Fq) • up κ.arc.g + fun _ => 1 := funext fun i => by simp [modq, up]
  have G : modq (fun _ : Fin (5 * 256) => ((NunatakCores.G : ℕ) : ℤ)) = (523776 : Fq) • fun _ => 1 := funext fun i => by simp [modq]
  have z : (16 * 523776 + 1 : Fq) = 0 := by decide +kernel
  funext i
  simp only [stored, h, Draw.term, shift, StagedHelpers.offset, g, G, modq_add, modq_sub, app_add, app_sub, app_smul, app_nsmul]
  simp only [Draw.xi', Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, nsmul_eq_mul, Pi.mul_apply, Pi.natCast_apply, Pi.zero_apply]
  have c : modq (fun _ : Fin (6 * 256) => (261888 : ℤ)) i = 261888 := by simp [modq]
  rw [c]; push_cast
  linear_combination (2 * (A.app x.items.1.xi i - A.app (up x.items.1.u) i + A.app (up κ.arc.g) i - A.app (modq κ.arc.U) i)) * NunatakCores.Local.inv8 +
    (up x.dither i - (x.items.2 (p.slot i)).xi i + modq κ.known.U' i) * NunatakCores.Local.inv16 - A.app (fun _ => 1) i * z,
  low_eq κ A x⟩

section Points
variable {k ι M N P : Type} [Field k] [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k N] [AddCommGroup P] [Module k P] {h : ℕ}
theorem weight_pow {pt : ι → k} (inj : Injective pt) (R : Finset ι) {e : ℕ} (he : e < #R) : ∑ a ∈ R, weightAt pt R a * pt a ^ e = 0 ^ e := by
  have := congrArg (Polynomial.eval 0) (Lagrange.eq_interpolate (s := R) (v := pt) (f := X ^ e) inj.injOn (by rw [degree_X_pow]; exact_mod_cast he))
  simp only [eval_pow, eval_X, Lagrange.interpolate_apply, eval_finsetSum, eval_mul, eval_C, Lagrange.basis, eval_prod, Lagrange.basisDivisor,
    eval_sub] at this
  rw [this]
  refine sum_congr rfl fun a _ => (mul_comm ..).trans (congrArg _ (prod_congr rfl fun b _ => ?_))
  rw [zero_sub, ← neg_sub (pt a), div_neg, div_eq_inv_mul, mul_neg]
theorem weight_points {pt : ι → k} (inj : Injective pt) {R : Finset ι} (hR : h < #R) (f : Fin (h + 1) → M) :
    ∑ a ∈ R, weightAt pt R a • pointAt f (pt a) = f 0 := by
  simp only [pointAt, smul_sum, smul_smul]
  rw [sum_comm, Fin.sum_univ_succ, sum_eq_zero (s := univ) fun e _ => by
    rw [← sum_smul, weight_pow inj R (by have := e.2; simp only [Fin.val_succ]; omega)]; simp]
  rw [← sum_smul, weight_pow inj R (by simp only [Fin.val_zero]; omega)]; simp
theorem weight_products {pt : ι → k} (inj : Injective pt) {R : Finset ι} (hR : 2 * h < #R) (β : M →ₗ[k] N →ₗ[k] P) (f : Fin (h + 1) → M)
    (g : Fin (h + 1) → N) : ∑ a ∈ R, weightAt pt R a • β (pointAt f (pt a)) (pointAt g (pt a)) = β (f 0) (g 0) := by
  have e (a) : weightAt pt R a • β (pointAt f (pt a)) (pointAt g (pt a)) =
      ∑ y : Fin (h + 1) × Fin (h + 1), (weightAt pt R a * pt a ^ (y.1.val + y.2.val)) • β (f y.1) (g y.2) := by
    simp only [pointAt, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_sum, smul_smul, Fintype.sum_prod_type_right, pow_add]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring_nf
  simp only [e]
  rw [sum_comm, sum_eq_single (0, 0) (fun y _ hy => ?_) (by simp)]
  · rw [← sum_smul, weight_pow inj R (by simp only [Fin.val_zero]; omega)]; simp
  · rw [← sum_smul, weight_pow inj R (by have := y.1.2; have := y.2.2; omega), zero_pow, zero_smul]
    exact fun z => hy (Prod.ext (Fin.ext (by simp only [Fin.val_zero]; omega)) (Fin.ext (by simp only [Fin.val_zero]; omega)))
theorem points_follow {pt : ι → k} (inj : Injective pt) {R : Finset ι} (hR : #R = h) {f f' : Fin (h + 1) → M}
    (same : ∀ a ∈ R, pt a ≠ 0 ∧ pointAt f (pt a) = pointAt f' (pt a)) (zero : f 0 = f' 0) (x : k) : pointAt f x = pointAt f' x := by
  refine sub_eq_zero.1 ((Module.forall_dual_apply_eq_zero_iff k _).1 fun φ => ?_)
  let F : k[X] := ∑ e : Fin (h + 1), C (φ (f e - f' e)) * X ^ e.val
  have ev (y : k) : F.eval y = φ (pointAt f y - pointAt f' y) := by
    simp only [F, pointAt, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, ← sum_sub_distrib, ← smul_sub, map_sum, map_smul, smul_eq_mul, mul_comm]
  have z : F = 0 := eq_zero_of_degree_lt_of_eval_finset_eq_zero (insert 0 (R.image pt)) (by
      rw [card_insert_of_notMem (by simpa using fun a ha => (same a ha).1), card_image_of_injective _ inj, hR]
      exact degree_sum_fin_lt _) (by
      simp only [mem_insert, mem_image]
      rintro _ (rfl | ⟨a, ha, rfl⟩) <;> rw [ev]
      · simp [pointAt, Fin.sum_univ_succ, zero]
      · rw [(same a ha).2, sub_self, map_zero])
  rw [← ev, z, eval_zero]
end Points

theorem weights : Weights := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ f _ g inj =>
  ⟨fun hR out => by rw [← map_sum, weight_points inj (by omega)], fun hR β => weight_products inj (by omega) β f g,
    fun hR same zero => points_follow inj hR same zero⟩

/-- The inner product, as a bilinear map. -/
def inner {k F : Type} [Field k] [Field F] [Algebra k F] {n : ℕ} : (Fin n → F) →ₗ[k] (Fin n → F) →ₗ[k] F :=
  LinearMap.mk₂ k (fun u v => ∑ i, u i * v i) (fun _ _ _ => by simp [add_mul, sum_add_distrib]) (fun _ _ _ => by simp [smul_sum])
    (fun _ _ _ => by simp [mul_add, sum_add_distrib]) fun _ _ _ => by simp [smul_sum]
theorem pointAt_pair {k M N : Type} [Field k] [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k N] {h : ℕ} (f : Fin (h + 1) → M)
    (g : Fin (h + 1) → N) (x : k) : (pointAt f x, pointAt g x) = pointAt (fun e => (f e, g e)) x := by
  simp only [pointAt, Prod.ext_iff, Prod.fst_sum, Prod.snd_sum, Prod.smul_fst, Prod.smul_snd, and_self]

theorem sums : Sums := fun L ε h ι J _ D A p c s W ok inj inj' hR hP top hs hσ z z' z'' => by
  have one : ∑ a ∈ D.R, weightAt D.pt D.R a = 1 := by simpa using weight_pow inj D.R (e := 0) (by omega)
  have xi := weight_points inj (R := D.R) (by omega) D.xi
  have resp : ∑ a ∈ D.R, D.rowXi a + ∑ j, D.resp c j = D.xi 0 + 8 • scale c (modq s.1) := by
    simp only [HandOff.rowXi, HandOff.resp, sum_add_distrib, sum_sub_distrib, xi, ← smul_sum, ← scale_sum, hs]
    rw [sum_comm (s := univ)]; abel
  have V : ∑ a ∈ D.R, D.rowV A p a + ∑ j, ∑ a ∈ D.R, D.V a j = D.x 0 - 2 • A.app (D.xi 0) - p := by
    simp only [HandOff.rowV, smul_sub, sum_sub_distrib, weight_points inj (R := D.R) (by omega) D.x, ← sum_smul, one, one_smul, ← app_nsmul,
      ← app_smul, ← app_sum, smul_comm _ 2, ← smul_sum, xi]
    rw [sum_comm (s := univ)]; abel
  refine ⟨by rw [sum_add_distrib, z, add_zero, resp], ?_, ?_⟩
  · have := congrArg (fun v => 2 • A.app v) resp
    simp only [app_add, app_sum, smul_add, smul_sum, app_nsmul, app_scale, smul_smul] at this
    simp only [HandOff.low, sum_add_distrib, z', add_zero, Common.image, scale_add, smul_add]
    rw [show (2 * 8 : ℕ) = 16 from rfl] at this
    linear_combination (exp := 1) this + V
  · have first := weight_products inj (R := D.panel) (by omega) (inner.compl₂ L.pack) D.K fun e => (D.xi e, D.x e)
    have second := weight_products inj' (R := D.panel) (by omega) inner D.K' D.top
    have key : ∑ j, StagedHelpers.along c (D.σ j) = ∑ i, D.K 0 i * L.pack (8 • scale c (modq s.1), 16 • scale c (A.app (modq s.1))) i := by
      simp only [StagedHelpers.along]
      rw [sum_comm]
      refine sum_congr rfl fun i _ => ?_
      rw [← smul_sum, ← Finset.sum_apply, hσ, ← scale_nsmul, ← scale_nsmul, ok.first.acts c (8 • modq s.1, 16 • A.app (modq s.1)), Pi.mul_apply,
        mul_smul_comm]
    simp only [← pointAt_pair, inner, LinearMap.compl₂_apply, LinearMap.mk₂_apply, smul_eq_mul] at first second
    simp only [HandOff.rowTag, HandOff.lock, sum_add_distrib, sum_sub_distrib, z'', add_zero]
    rw [sum_comm (s := univ), sum_ite_eq', if_pos (mem_univ _), ← add_assoc, ← add_assoc, sub_add_cancel, add_sub, add_comm _ D.g]
    refine congrArg (D.g + · - _) ?_
    refine Prod.ext ?_ ?_ <;> simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sum, Prod.snd_sum, Locks.tag]
    · rw [first, key, ← sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      rw [← mul_add, ← Pi.add_apply (L.pack _), ← map_add]
      refine congrArg (fun v => D.K 0 i * L.pack v i) (Prod.ext rfl ?_)
      simp only [Common.image, scale_add, smul_add, Prod.snd_add]; abel
    · rw [second, top, sum_const_zero, add_zero]

theorem release : Release := fun W I _ _ => ⟨by
    rw [← unif_map_equiv (finProdFinEquiv (m := I) (n := W)), PMF.map_comp]; rfl, fun m hm u hu j => by
  have lt : 8 * m + u < 8 * W := by omega
  have e : 8 * (m + W * j) + u = 8 * m + u + 8 * W * j := by ring
  simp only [e]
  exact ⟨by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt lt], by rw [Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt lt, zero_add],
    lt.trans_le (Nat.le_pow_clog (by norm_num) _)⟩⟩
theorem sizes : Sizes := by unfold Sizes; norm_num [q]
end HelpersCores
