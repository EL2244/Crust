import Mathlib.RingTheory.AdjoinRoot
/-! The extension `F[Y]/(Y^e - β)` and its power basis. -/
open Polynomial
namespace Sylvanite

/-- `F[Y]/(Y^e - β)`. It is a field when `Fact (Irreducible (X ^ e - C β))` is in scope. -/
abbrev Kx {F : Type} [Field F] (e : ℕ) (β : F) := AdjoinRoot (X ^ e - C β : F[X])

namespace Kx
variable {F : Type} [Field F] (e : ℕ) (β : F)

/-- The class of `Y`. -/
noncomputable abbrev y : Kx e β := AdjoinRoot.root _

theorem y_pow : y e β ^ e = algebraMap F _ β := by
  have h := AdjoinRoot.eval₂_root (X ^ e - C β : F[X])
  simp only [eval₂_sub, eval₂_pow, eval₂_X, eval₂_C] at h
  exact sub_eq_zero.1 h

/-- The basis `1, Y, ..., Y^(e-1)`. -/
noncomputable def basis [NeZero e] : Module.Basis (Fin e) F (Kx e β) :=
  (AdjoinRoot.powerBasis' (monic_X_pow_sub_C β (NeZero.ne e))).basis.reindex
    (finCongr natDegree_X_pow_sub_C)

@[simp] theorem basis_apply [NeZero e] (i : Fin e) : basis e β i = y e β ^ (i : ℕ) := by
  simp only [basis, Module.Basis.reindex_apply, PowerBasis.basis_eq_pow]; rfl

end Kx
end Sylvanite
