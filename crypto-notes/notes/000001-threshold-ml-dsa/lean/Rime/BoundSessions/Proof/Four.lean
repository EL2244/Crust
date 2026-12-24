import Rime.BoundSessions.Proof.Recorded.Zero
import Rime.BoundSessions.Proof.Sessions.Four
import Rime.BoundSessions.Statement.Inner
namespace Rime.BoundSessions.Recorded
export Rime.Recorded (Released ends_any eval_new eval_old head_point last_le mem_heads mem_points true_le zero)
end Rime.BoundSessions.Recorded
noncomputable section
namespace Rime.BoundSessions
open Classical Finset Function Shared.Games Common Rime.Tool Rime.BoundSessions.Recorded
variable {ρ : Row} {W : World ρ.n}
theorem four (ρ : Row) (W : World ρ.n) (A : Attacker (Sg ρ W)) (v : Gains) (N : ℕ) (b : v.Bounds Call.isOra A) (m : Sends Call.isOra A N) :
    (Recorded.game (Sg ρ W) Released).chance A ≤ (game (Sg ρ W) .released).chance A +
      max 0 (v.search 1 ((16 * ρ.K + 12) * (N + 2)) (1 / 2 ^ 384)) := by
  have k (x) : Countable ((Sg ρ W).A x) := by cases x <;> infer_instance
  have (z : Ora (Sg ρ W)) : Countable z.Ans := countable_ora k z
  refine le_trans ?_ (add_le_add le_rfl (naught_le Masked.calls_four (by omega) A v N b m))
  rw [old_eq, new_eq]
  refine last_le _ (fun _ _ => True) (fun _ => ends_any _) (fun _ _ _ _ => ends_any _) (fun τ f s _ =>
    true_le (noDraw_ending (n_new _) ..) (noDraw_ending (n_old _) ..) (noDraw_ending n_naught ..) fun e => ?_) A
  obtain ⟨p, hp, g, hg, e⟩ := (eval_ending τ).1 e
  obtain ⟨c, v, w⟩ := (eval_new τ).1 e
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 v
  by_cases z : f.first.take 48 = zero
  · exact .inr ((eval_ending τ).2 ⟨p, hp, g, hg, (eval_naught τ).2 ⟨x, hx, (head_point τ hx).symm.trans z⟩⟩)
  · refine .inl ((eval_ending τ).2 ⟨p, hp, g, hg, (eval_old τ).2 ⟨c, x, hx, fun ⟨S, ct, k, b, all⟩ => w ⟨z, S, ct, k, b, fun j hj o => ?_⟩⟩⟩)
    obtain ⟨pts, hg', hk⟩ := all j hj o
    exact ⟨pts, x, hg', hk, (mem_heads τ).2 ⟨mem_points hg' hk, head_point τ hx⟩⟩
end Rime.BoundSessions
