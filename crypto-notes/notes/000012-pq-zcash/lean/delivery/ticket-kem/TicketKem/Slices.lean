import TicketKem.KeySwitchTelescope
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Topology.Instances.AddCircle.Defs
import Mathlib.LinearAlgebra.TensorProduct.Tower

/-! The rings, the tori and the slices of the scheme meet the hypotheses of tk_identity. -/
open Polynomial TensorProduct

noncomputable section
namespace TicketKem

section
variable {R₀ : Type*} [CommRing R₀] [Nontrivial R₀] (Y : R₀) (T₀ : Type*) [AddCommGroup T₀] [Module R₀ T₀]

/-- R = R₀[X]/(X^4 - Y). -/
abbrev Ext := AdjoinRoot (X ^ 4 - C Y)
def root : Ext Y := AdjoinRoot.root _

omit [Nontrivial R₀] in
theorem root_pow (h : Y ^ 64 = -1) : root Y ^ 256 = -1 := by
  have h1 : root Y ^ 4 = AdjoinRoot.of _ Y := by
    have := AdjoinRoot.eval₂_root (X ^ 4 - C Y)
    rw [eval₂_sub, eval₂_X_pow, eval₂_C] at this
    exact sub_eq_zero.1 this
  rw [show 256 = 4 * 64 from rfl, pow_mul, h1, ← map_pow, h, map_neg, map_one]

/-- The basis 1, X, X^2, X^3 of R over R₀. -/
def basis : Module.Basis (Fin 4) R₀ (Ext Y) :=
  (AdjoinRoot.powerBasis' (monic_X_pow_sub_C Y (n := 4) (by norm_num))).basis.reindex (finCongr (by simp))

theorem basis_apply (k : Fin 4) : basis Y k = root Y ^ (k : ℕ) := by
  simp [basis, root, PowerBasis.coe_basis]

/-- Multiplication by X^k, and the slice [.]_k. -/
def emb (k : Fin 4) (t : T₀) : Ext Y ⊗[R₀] T₀ := (root Y ^ (k : ℕ)) ⊗ₜ t
def slice (k : Fin 4) : Ext Y ⊗[R₀] T₀ →ₗ[R₀] T₀ := TensorProduct.lid R₀ T₀ ∘ₗ ((basis Y).coord k).rTensor T₀

theorem slice_emb (k k' : Fin 4) (t : T₀) : slice Y T₀ k (emb Y T₀ k' t) = if k' = k then t else 0 := by
  simp only [slice, emb, ← basis_apply]
  split_ifs with h <;> simp [h]

/-- tk_identity applies to these rings and to slice k. What remains are the equations that define keys, nodes and
errors. -/
example (κ : Type) [Fintype κ] (k : Fin 4) :=
  tk_identity (R := Ext Y) (κ := κ) (emb Y T₀) (slice Y T₀ k) k (fun t => by simp [slice_emb])
    fun k' h t => by simp [slice_emb, h]
end

/-- The ring of the tickets, R' = ℤ[Y]/(Y^64 + 1), and the real polynomials modulo 1 over it. -/
abbrev R' := AdjoinRoot (X ^ 64 + 1 : ℤ[X])
abbrev T' := R' ⊗[ℤ] AddCircle (1 : ℝ)

instance : Nontrivial R' := AdjoinRoot.nontrivial _ (by
  rw [show (1 : ℤ[X]) = C 1 from rfl, degree_X_pow_add_C (by norm_num)]; norm_num)

/-- Over R', the ring of the tree has X^256 = -1, and its four slices undo the interleaving of four tickets. -/
theorem slices (k k' : Fin 4) (t : T') :
    root (AdjoinRoot.root _ : R') ^ 256 = -1 ∧
      slice (AdjoinRoot.root _ : R') T' k (emb _ T' k' t) = if k' = k then t else 0 := by
  refine ⟨root_pow _ ?_, slice_emb _ _ _ _ _⟩
  have := AdjoinRoot.eval₂_root (X ^ 64 + 1 : ℤ[X])
  rw [eval₂_add, eval₂_X_pow, eval₂_one] at this
  exact eq_neg_of_add_eq_zero_left this

#print axioms slices
end TicketKem
