import Quantum.Proof.Compressed.LiftCell

/-!
# The program's side

Operations on the program's own state keep each quadratic quantity of the function's side. The
weights of all databases sum to the norm of the joint state, and before any call the database is empty.
-/

open Classical Finset
open scoped ComplexConjugate

namespace Compressed

variable {C V B B' W L : Type} [Fintype C] [Fintype V] [Fintype B] [Fintype B'] [Fintype W] {K : ℕ}

/-- An act keeps the norm, summed over its outcomes. -/
theorem kraus_vec [DecidableEq B] {ι : Type} [Fintype ι] (op : ι → Matrix B' B ℂ)
    (hop : ∑ o, (op o).conjTranspose * op o = 1) (z : B → ℂ) :
    ∑ o, ∑ b', ‖(op o).mulVec z b'‖ ^ 2 = ∑ b, ‖z b‖ ^ 2 := by
  have e1 : ∀ {X : Type} [Fintype X] (y : X → ℂ), ((∑ x, ‖y x‖ ^ 2 : ℝ) : ℂ) = star y ⬝ᵥ y := by
    intro X _ y
    simp only [Complex.ofReal_sum, dotProduct, Pi.star_apply, Complex.star_def, Complex.conj_mul']
    push_cast; rfl
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum, e1 z]
  simp only [e1, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
  rw [← dotProduct_sum, ← Matrix.sum_mulVec, hop, Matrix.one_mulVec]

omit [Fintype C] [Fintype V] in
/-- An act keeps the squared size of each linear form on the function's side. -/
theorem kraus [DecidableEq B] {ι : Type} [Fintype ι] (op : ι → Matrix B' B ℂ)
    (hop : ∑ o, (op o).conjTranspose * op o = 1) (Ψ : B → (C → V) → ℂ)
    (ℓ : ((C → V) → ℂ) →ₗ[ℂ] ℂ) :
    ∑ o, ∑ b', ‖ℓ (app (op o) Ψ b')‖ ^ 2 = ∑ b, ‖ℓ (Ψ b)‖ ^ 2 := by
  rw [← kraus_vec op hop fun b => ℓ (Ψ b)]
  refine sum_congr rfl fun o _ => sum_congr rfl fun b' _ => ?_
  have : app (op o) Ψ b' = ∑ b, op o b' b • Ψ b := by
    funext h; simp [app, Matrix.mulVec, dotProduct]
  rw [this, map_sum]
  simp [Matrix.mulVec, dotProduct]

/-- The amplitude at D, as a linear form. -/
noncomputable def compL (θ : C → ℝ) (D : DB C V) : ((C → V) → ℂ) →ₗ[ℂ] ℂ where
  toFun f := comp θ f D
  map_add' f g := by simp [comp, mul_add, sum_add_distrib]
  map_smul' a f := by simp [comp, mul_sum, mul_left_comm]

/-- The part that reads cell c, at h, as a linear form. -/
noncomputable def roughL (c : C) (h : C → V) : ((C → V) → ℂ) →ₗ[ℂ] ℂ where
  toFun f := f h - avg c f h
  map_add' f g := by simp [avg, sum_add_distrib, add_div]; ring
  map_smul' a f := by simp [avg, ← mul_sum, mul_div_assoc, mul_sub]

theorem sum_rho [Nonempty V] (θ : C → ℝ) (Ψ : B → (C → V) → ℂ) : ∑ D, rho θ Ψ D = nrm Ψ := by
  simp only [rho, nrm]
  rw [sum_comm]
  exact sum_congr rfl fun b _ => comp_iso θ (Ψ b)

/-- Before any call the database is empty. -/
theorem start_rho [Nonempty V] (ψ : B → ℂ) (D : DB C V)
    (hD : rho (angle (fun _ => none : DB C V)) (fun z _ => ψ z) D ≠ 0) : D = fun _ => none := by
  by_contra hne
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hne
  obtain ⟨u, hu⟩ := Option.ne_none_iff_exists'.mp hj
  apply hD
  refine sum_eq_zero fun b _ => ?_
  have h1 := held_le (angle (fun _ => none : DB C V)) (fun _ : C → V => ψ b) j (by simp [angle])
  have h2 : rough j (fun _ : C → V => ψ b) = 0 := by simp [rough, avg]
  rw [h2] at h1
  have h3 := (sum_eq_zero_iff_of_nonneg fun E _ => by split_ifs <;> positivity).mp
    (le_antisymm h1 (sum_nonneg fun E _ => by split_ifs <;> positivity)) (D.drop j) (mem_univ _)
  rw [if_pos (by simp [DB.drop])] at h3
  have h4 := (sum_eq_zero_iff_of_nonneg fun _ _ => by positivity).mp h3 u (mem_univ _)
  have : (D.drop j).put j u = D := by simp [DB.put, DB.drop, ← hu]
  rwa [this] at h4

end Compressed
