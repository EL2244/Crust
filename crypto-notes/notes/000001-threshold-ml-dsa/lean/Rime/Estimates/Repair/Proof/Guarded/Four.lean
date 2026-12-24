import Rime.Estimates.Repair.Proof.Guarded.MaskTop
import Rime.Estimates.Repair.Proof.Recorded.Zero
open Common Rime.Estimates.Repair.Recorded
noncomputable section
namespace Rime.Estimates.Repair.Strict
open Rime.Estimates.Strict
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.Tool Rime.Estimates.Repair.Recorded
theorem calls_strict {ρ : Row} {W : World ρ.n} (g a room x l) :
    Law.Calls askF (Masked.step (ρ := ρ) (W := W) g a room x l) (16 * ρ.K + 12) :=
  Law.calls_mono (Masked.spared_strict (e := 1) g a ⟨fun _ => rfl, fun _ _ => rfl, fun _ _ _ _ => rfl⟩ (fun _ => Hop.calls_one _) room x l)
    (by omega)
end Rime.Estimates.Repair.Strict
namespace Rime.Estimates.Repair.Recorded
open Rime.Estimates.Recorded
variable [Caps]
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.Tool
theorem strict (ρ : Row) (W : World ρ.n) (A : Attacker (Strict.Masked.signer ρ W)) (v : Gains) (N : ℕ) (b : v.Bounds Call.isOra A)
    (m : Sends Call.isOra A N) : (game (Strict.Masked.signer ρ W) Released).chance A ≤
      (Repair.game (Strict.Masked.signer ρ W) .released).chance A + max 0 (v.search 1 ((16 * ρ.K + 12) * (N + 2)) (1 / 2 ^ 384)) := by
  have k (x) : Countable ((Strict.Masked.signer ρ W).A x) := by cases x <;> infer_instance
  have (z : Ora (Strict.Masked.signer ρ W)) : Countable z.Ans := countable_ora k z
  refine le_trans ?_ (add_le_add le_rfl (naught_le Strict.calls_strict (by omega) A v N b m))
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
end Rime.Estimates.Repair.Recorded
namespace Rime.Estimates.Repair.Strict
variable [Caps]
theorem fourMasked (ρ : Row) (W : World ρ.n) (A : Attacker (Masked.signer ρ W)) (v : Gains) (N : ℕ) (b : v.Bounds Call.isOra A)
    (m : Sends Call.isOra A N) : (Recorded.game (Masked.signer ρ W) Released).chance A ≤ (game (Masked.signer ρ W) .released).chance A +
      max 0 (v.search 1 ((16 * ρ.K + 12) * (N + 2)) (1 / 2 ^ 384)) := strict ρ W A v N b m
end Rime.Estimates.Repair.Strict
