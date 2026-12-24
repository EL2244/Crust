import Rust.PingoParts.Funs
import Refine.Pingo.Proof.Rows.Tables
/-! # The test of the layout in start_on -/
namespace Refine.Pingo.Eng
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust pingo
open pingo.engine

theorem allowed_eq (ℓ : Layout) : Layout.allowed ℓ = ok (decide (0 < ℓ.blocks.val * ℓ.attempts.val ∧ ℓ.blocks.val * ℓ.attempts.val ≤ 2 ^ 16)) := by
  obtain ⟨m, em, hm⟩ := spec_imp_exists MOST_ATTEMPTS_spec
  have c := Usize.checked_mul_bv_spec ℓ.blocks ℓ.attempts
  unfold Layout.allowed
  simp only [lift, bind_tc_ok, em]
  generalize Usize.checked_mul _ _ = o at c ⊢
  rcases o with _ | n <;> dsimp only at c ⊢
  · rw [decide_eq_false (by scalar_tac)]
  · split
    · congr 1; exact decide_eq_decide.2 (by scalar_tac)
    · rw [decide_eq_false (by scalar_tac)]

end Refine.Pingo.Eng
