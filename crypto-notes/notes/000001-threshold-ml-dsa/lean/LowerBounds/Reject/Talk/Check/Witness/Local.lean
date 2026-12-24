import LowerBounds.Reject.Talk.Check.Statement
import LowerBounds.Reject.Gauss.Witness.Local
/-! # Each local test is a local test with a check, so the premises of `LocalTests` can be met -/
noncomputable section
namespace LowerBounds.Reject.Talk.Check
open Common
open scoped ENNReal

theorem localThenCheck_of_local {T R n : ℕ} {D : Type} {M : Gauss.Model T R n D} (h : M.Local) : LocalThenCheck M :=
  let ⟨l, hl, ha⟩ := h
  ⟨l, fun _ => Set.univ, hl, fun _ => .univ, fun d x => by rw [Set.indicator_univ, ha]⟩

/-- At 17 parties the local cut, with the check that all responses meet, passes at least once in 1,950,000 attempts. -/
theorem witness_local {D : Type} (data : PMF D) (c : D → Fin 256 → ℤ) (hc : ∀ d, IsChallenge (c d)) :
    let M := Gauss.local65 17 data c 0.4267
    Gauss.Mldsa65 M ∧ LocalThenCheck M ∧ M.KeyFreeChecked (1 / 2 ^ 64) ∧ 1 / ((1950000 : ℕ) : ℝ≥0∞) ≤ M.passHonest :=
  let ⟨_, _, h1, h2, h3⟩ := Gauss.witness data c hc
  ⟨h1, localThenCheck_of_local (Gauss.local65_local 17 data c (by norm_num)), h2.checked, h3⟩

end LowerBounds.Reject.Talk.Check
