import Rime.Estimates.Proof.GridRows
import Rime.Estimates.Proof.GridVec
namespace Rime.Estimates.Grid
theorem lemmas : Lemmas := fun vp1 vp2 l h =>
  ⟨posterior_of h, covers_of h, blinds vp1 vp2 l, (covers_of h).reduces h.factor_nonneg⟩
theorem at_rows : ∀ ρ ∈ rows, ∀ a b, ρ.dist = .gauss a b → Posterior a b ρ.family ∧ Covers a b ρ.family (1 + 1 / 2 ^ 14) ∧
    Blinds a b ρ.family ∧ Reduces a b ρ.family (1 + 1 / 2 ^ 14) := fun ρ h a b e =>
  have s : Sound a b ρ.family ∧ factor a b ρ.family ≤ 1 + 1 / 2 ^ 14 := by have := rows_sound ρ h; rwa [e] at this
  have c := (covers_of s.1).mono s.2
  ⟨posterior_of s.1, c, blinds _ _ _, c.reduces (by norm_num)⟩
end Rime.Estimates.Grid
