import Pingo.Statement.Solvers
import Pingo.Game.Engine.Counts
import Common.Ladder.Pruned
/-! # Pingo: from the calls of a forger to those of its solvers -/
noncomputable section
namespace Pingo.Game
open Common JointTest
set_option exponentiation.threshold 500

theorem counted {K : Type} {B : K → (Rho × Mat) × Vec 6 Fq → Common.P (Bytes × Sig)} {Q : ℕ} (h : ∀ o key, Law.Calls (fun _ => true) (B o key) Q) :
    Counted B Q := by
  refine ⟨h, fun o a t => Engine.calls_bind (p := B o (a, t)) (h o (a, t)) fun x =>
    ⟨by simp, fun _ => ⟨by simp, fun _ => ⟨by simp, fun _ => ⟨by simp, fun _ => trivial⟩⟩⟩⟩, fun known => ?_⟩
  have H : ∀ a t, Law.Calls (fun _ => true) (solving known B a t) (Q + 3) := fun a t o _ =>
    Engine.calls_bind (p := B o (a, t)) (h o (a, t)) fun x => ⟨by simp, fun _ => ⟨by simp, fun _ => ⟨by simp, fun _ => trivial⟩⟩⟩
  exact ⟨H, (Ladder.pruned _ _ H).2, (Ladder.pruned _ _ H).1⟩
theorem oracleLoss_mono {n m : ℕ} (h : n ≤ m) : Ladder.oracleLoss n ≤ Ladder.oracleLoss m := by
  unfold Ladder.oracleLoss
  gcongr
theorem publishedPrice : PublishedPrice := fun N hm hw ha => by
  have up : 14 * N.forging ≤ 14 * N.q + 15 * 2 ^ 96 := by
    simp only [Budget.forging, Budget.calls, Budget.relayed]; omega
  refine ⟨up, fun hq => (oracleLoss_mono (m := 2 ^ 128 + 2 ^ 97) (by omega)).trans ?_,
    fun e => lt_of_lt_of_le ?_ (oracleLoss_mono (n := 2 ^ 96) ?_),
    fun e => lt_of_le_of_lt (oracleLoss_mono (m := 2 ^ 96 + 2 ^ 93) (by omega)) ?_⟩
  · norm_num [Ladder.oracleLoss]
  · norm_num [Ladder.oracleLoss]
  · simp only [Budget.forging, e]; omega
  · norm_num [Ladder.oracleLoss]
end Pingo.Game
