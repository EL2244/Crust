import LargeTables.Proof.Rings.Fill

/-! # The ring of the check: T, ε, and sharings over it -/
noncomputable section
namespace LargeTables
open Finset Function Classical SeedEngine
open scoped TensorProduct
namespace Kind
variable {H σ : Type} (k : Kind H σ)
/-- Points in the ring Λ~, as a map of rings. -/
def rightHom : k.P →+* k.Wide := (Algebra.TensorProduct.includeRight (R := ZMod k.N) (A := k.Λ) (B := k.P)).toRingHom
@[simp] theorem rightHom_apply (y : k.P) : k.rightHom y = k.right y := rfl
/-- Points in the check ring. -/
abbrev up : k.P →+* k.Λ := algebraMap k.P k.Λ
theorem right_mul (x y : k.P) : k.right (x * y) = k.right x * k.right y := k.rightHom.map_mul x y
theorem right_add (x y : k.P) : k.right (x + y) = k.right x + k.right y := k.rightHom.map_add x y
theorem right_one : k.right 1 = 1 := k.rightHom.map_one
theorem right_zero : k.right 0 = 0 := k.rightHom.map_zero
theorem T_tmul (u : k.Λ) (y : k.P) : k.T (u ⊗ₜ y) = k.tr y • u := by simp [T]
theorem tmul_mul_right (u : k.Λ) (x y : k.P) : (u ⊗ₜ x : k.Wide) * k.right y = u ⊗ₜ (x * y) := by simp [right]
theorem right_mul_tmul (u : k.Λ) (x y : k.P) : k.right y * (u ⊗ₜ x : k.Wide) = u ⊗ₜ (y * x) := by simp [right]
theorem smul_eq (u : k.Λ) (x : k.Wide) : u • x = (u ⊗ₜ 1 : k.Wide) * x := by rw [Algebra.smul_def]; rfl
theorem T_left (u : k.Λ) (x : k.Wide) : k.T ((u ⊗ₜ 1 : k.Wide) * x) = u * k.T x := by rw [← smul_eq, map_smul, smul_eq_mul]
/-- ε (1 ⊗ a) = ε (a ⊗ 1). -/
theorem eps_right (a : k.P) : k.eps * k.right a = k.eps * (k.up a ⊗ₜ 1) := by
  have l (t : Fin k.w) : k.dual t * a = ∑ u, k.tr (k.basis u * (k.dual t * a)) • k.dual u := by
    simp only [k.tr_dual_basis, k.dual.sum_repr]
  have r (t : Fin k.w) : k.basis t * a = ∑ u, k.tr (k.basis t * a * k.dual u) • k.basis u := by
    simp only [k.tr_basis_dual, k.basis.sum_repr]
  simp only [eps, sum_mul, tmul_mul_right, Algebra.TensorProduct.tmul_mul_tmul, mul_one, ← map_mul]
  calc _ = ∑ t, ∑ u, k.tr (k.basis u * (k.dual t * a)) • (k.up (k.basis t) ⊗ₜ k.dual u : k.Wide) := sum_congr rfl fun t _ => by
        conv_lhs => rw [l t, TensorProduct.tmul_sum]
        simp only [TensorProduct.tmul_smul]
    _ = ∑ t, ∑ u, k.tr (k.basis t * a * k.dual u) • (k.up (k.basis u) ⊗ₜ k.dual t : k.Wide) := by
        rw [sum_comm]; exact sum_congr rfl fun t _ => sum_congr rfl fun u _ => by congr 2; ring
    _ = _ := sum_congr rfl fun t _ => by
        conv_rhs => rw [r t, map_sum, TensorProduct.sum_tmul]
        refine sum_congr rfl fun u _ => ?_
        rw [Algebra.smul_def (A := k.P), map_mul (algebraMap k.P k.Λ), ← IsScalarTower.algebraMap_apply, ← Algebra.smul_def, TensorProduct.smul_tmul']
theorem T_eps : k.T k.eps = 1 := by
  have : ∑ t, k.tr (1 * k.dual t) • k.basis t = 1 := by simp only [k.tr_basis_dual, k.basis.sum_repr]
  simp only [eps, map_sum, T_tmul]
  rw [← map_one k.up, ← this, map_sum]
  exact sum_congr rfl fun t _ => by rw [one_mul, Algebra.smul_def (A := k.P), map_mul, ← IsScalarTower.algebraMap_apply, ← Algebra.smul_def]
theorem T_eps_left (u : k.Λ) : k.T (k.eps * (u ⊗ₜ 1)) = u := by rw [mul_comm, T_left, T_eps, mul_one]
/-- The basis 1 ⊗ b_t of Λ~ over Λ, and its dual under T. -/
def wideBasis : Module.Basis (Fin k.w) k.Λ k.Wide := Algebra.TensorProduct.basis k.Λ k.basis
def wideDual : Module.Basis (Fin k.w) k.Λ k.Wide := Algebra.TensorProduct.basis k.Λ k.dual
theorem wideBasis_apply (t : Fin k.w) : k.wideBasis t = k.right (k.basis t) := Algebra.TensorProduct.basis_apply ..
theorem wideDual_apply (t : Fin k.w) : k.wideDual t = k.right (k.dual t) := Algebra.TensorProduct.basis_apply ..
theorem T_pairs (t u : Fin k.w) : k.T (k.wideBasis t * k.wideDual u) = if t = u then 1 else 0 := by
  rw [wideBasis_apply, wideDual_apply, ← right_mul, right, T_tmul, k.pairs]; split_ifs <;> simp
theorem T_dual (x : k.Wide) (t : Fin k.w) : k.T (x * k.wideDual t) = k.wideBasis.repr x t := by
  conv_lhs => rw [← k.wideBasis.sum_repr x]
  simp only [sum_mul, smul_mul_assoc, map_sum, map_smul, T_pairs, smul_eq_mul, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, if_true]
theorem T_basis (x : k.Wide) (t : Fin k.w) : k.T (k.wideBasis t * x) = k.wideDual.repr x t := by
  conv_lhs => rw [← k.wideDual.sum_repr x]
  simp only [mul_sum, mul_smul_comm, map_sum, map_smul, T_pairs, smul_eq_mul, mul_ite, mul_one, mul_zero, sum_ite_eq, mem_univ, if_true]
/-- T of a product, in coordinates. -/
theorem T_mul (x y : k.Wide) : k.T (x * y) = ∑ t, k.wideBasis.repr x t * k.wideDual.repr y t := by
  conv_lhs => rw [← k.wideBasis.sum_repr x]
  simp only [sum_mul, smul_mul_assoc, map_sum, map_smul, T_basis, smul_eq_mul]
theorem join_add (x y : Fin k.ℓ → k.P) : k.join (fun t => x t + y t) = k.join x + k.join y := by simp [join, TensorProduct.tmul_add, sum_add_distrib]
theorem join_sub (x y : Fin k.ℓ → k.P) : k.join (fun t => x t - y t) = k.join x - k.join y := by simp [join, TensorProduct.tmul_sub, sum_sub_distrib]
theorem join_zero : k.join (fun _ => 0) = 0 := by simp [join]
theorem join_mul (c : k.P) (x : Fin k.ℓ → k.P) : k.join (fun t => c * x t) = k.right c * k.join x := by simp [join, mul_sum, right_mul_tmul]
theorem join_algebraMap (a : Fin k.ℓ → ZMod k.N) : k.join (fun t => algebraMap _ k.P (a t)) = (∑ t, a t • k.coords t) ⊗ₜ 1 := by
  simp [join, TensorProduct.sum_tmul, Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul']
/-- The points of ℓ wires and elements of Λ~ correspond one to one. -/
theorem join_bijective : Bijective k.join := by
  let e := (TensorProduct.equivFinsuppOfBasisLeft (N := k.P) k.coords).symm
  have : k.join = e ∘ Finsupp.equivFunOnFinite.symm := funext fun y => by
    simp [e, join, TensorProduct.equivFinsuppOfBasisLeft_symm_apply, Finsupp.sum_fintype]
  rw [this]; exact e.bijective.comp Finsupp.equivFunOnFinite.symm.bijective
theorem glue_add (x y : Fin k.d → k.P) : k.glue (fun t => x t + y t) = k.glue x + k.glue y := by simp [glue, add_smul, sum_add_distrib]
theorem glue_sub (x y : Fin k.d → k.P) : k.glue (fun t => x t - y t) = k.glue x - k.glue y := by simp [glue, sub_smul, sum_sub_distrib]
theorem glue_zero : k.glue (fun _ => 0) = 0 := by simp [glue]
theorem glue_mul (c : k.P) (x : Fin k.d → k.P) : k.glue (fun t => c * x t) = c • k.glue x := by simp [glue, smul_sum, mul_smul]
theorem glue_bijective : Bijective k.glue := by
  have : k.glue = k.whole.equivFun.symm := funext fun y => by simp [glue]
  rw [this]; exact k.whole.equivFun.symm.bijective

variable {k} {S : Finset H} {d : ℕ}
theorem has_tmul (u : k.Λ) {y : H → k.P} {m : σ → k.P} (h : k.Has (.id _) S d y m) :
    k.Has k.rightHom S d (fun j => (u ⊗ₜ y j : k.Wide)) fun s => u ⊗ₜ m s :=
  h.map (k' := k.toRing) (TensorProduct.mk (ZMod k.N) k.Λ k.P u).toAddMonoidHom (fun _ _ => (k.right_mul_tmul ..).symm) fun _ _ => (k.right_mul_tmul ..).symm
theorem has_right {y : H → k.P} {m : σ → k.P} (h : k.Has (.id _) S d y m) : k.Has k.rightHom S d (fun j => k.right (y j)) fun s => k.right (m s) :=
  has_tmul 1 h
theorem has_join {y : Fin k.ℓ → H → k.P} {m : Fin k.ℓ → σ → k.P} (h : ∀ t, k.Has (.id _) S d (y t) (m t)) :
    k.Has k.rightHom S d (fun j => k.join (y · j)) fun s => k.join (m · s) := Ring.Has.sum univ fun t _ => has_tmul _ (h t)
theorem has_smul (u : k.Λ) {y : H → k.P} {m : σ → k.P} (h : k.Has (.id _) S d y m) : k.Has k.up S d (fun j => y j • u) fun s => m s • u :=
  h.map (k' := k.toRing) (LinearMap.toSpanSingleton k.P k.Λ u).toAddMonoidHom (fun _ _ => by simp [mul_smul, Algebra.smul_def, mul_assoc])
    fun _ _ => by simp [mul_smul, Algebra.smul_def, mul_assoc]
theorem has_glue {y : Fin k.d → H → k.P} {m : Fin k.d → σ → k.P} (h : ∀ t, k.Has (.id _) S d (y t) (m t)) :
    k.Has k.up S d (fun j => k.glue (y · j)) fun s => k.glue (m · s) := Ring.Has.sum univ fun t _ => has_smul _ (h t)
/-- ε times a whole sharing is a sharing over Λ~. -/
theorem has_eps {y : H → k.Λ} {m : σ → k.Λ} (h : k.Has k.up S d y m) :
    k.Has k.rightHom S d (fun j => k.eps * (y j ⊗ₜ 1)) fun s => k.eps * (m s ⊗ₜ 1) := by
  have key (a : k.P) (z : k.Λ) : k.eps * ((k.up a * z) ⊗ₜ 1) = k.right a * (k.eps * (z ⊗ₜ 1)) := by
    rw [mul_left_comm, ← mul_assoc, mul_comm k.eps (k.right a), mul_comm (k.right a), eps_right, mul_assoc]; simp
  exact h.map (k' := k.toRing) ((AddMonoidHom.mulLeft k.eps).comp ((TensorProduct.mk (ZMod k.N) k.Λ k.P).flip 1).toAddMonoidHom)
    (fun _ _ => key ..) fun _ _ => key ..
theorem has_fold (b B : ℕ) (z : k.Λ) {X : H → ℕ → k.Wide} {M : σ → ℕ → k.Wide} (h : ∀ n, k.Has k.rightHom S d (X · n) (M · n)) (n : ℕ) :
    k.Has k.rightHom S d (fun j => k.fold b B (X j) z n) fun s => k.fold b B (M s) z n := Ring.Has.sum _ fun _ _ => (h _).smul _
end Kind
end LargeTables
