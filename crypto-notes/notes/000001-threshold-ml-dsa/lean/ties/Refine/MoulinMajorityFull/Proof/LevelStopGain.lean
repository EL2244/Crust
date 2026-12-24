import Refine.MoulinMajorityFull.Proof.LevelStopGame
import MoulinMajority.Proof.Combined.WatchSteps
open MoulinMajority MoulinMajority.OnBytes
noncomputable section
namespace Refine.MoulinMajorityFull.Level
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinMajority.Approvals MoulinMajority.Approvals.Join
open Common (Layer Game Nothing onBelow onSide)
open Common.Hop (tools)
variable {G : Setup} (k : Kit G)

theorem small_testedE : Approvals.Small (G := G) fun o : EndE G => OnBytes.tested o.1 := fun o s => by
  rcases o with ⟨w | o | o, y⟩
  exacts [(cnt_pure (N := s.seen.length) _).out s le_rfl, small_cert o s, small_trust o s]
theorem gameE_steps (ok : k.Ok) : ∃ Inv, (gameE k).Steps isOra OnBytes.sides Inv (2 ^ 41 + 2 ^ 6) := by
  obtain ⟨Inv, s⟩ := bare_steps k (α := LayerOutput G (EndE G)) ok
  have one (x : ByteMove G) : x.isOra.toNat ≤ true.toNat := Bool.toNat_le _
  have s1 := gate_steps k (fun o : EndE G => OnBytes.tested o.1) ByteMove.isOra 32
    (fun x s => Law.calls_mono (calls_less (answer_cnt k x s).1 one) (by norm_num)) fun a s => calls_less (small_testedE a s).1 one
  have s2 := gate_steps k (fun o : EndE G => OnBytes.tested o.1) (!ByteMove.isOra ·) 1 (fun x s => (answer_cnt k x s).2.1)
    fun a s => Law.calls_mono (small_testedE a s).2.1 (Nat.zero_le _)
  exact ⟨_, ByteMove.steps_mono (tools.steps _ _ _ _ _ _ _ _ _ _ _ _ (approvalLayer k _) (OnBytes.bare k _) isOra ByteMove.isOra (fun _ => false) (fun _ => 2)
    _ Inv 32 1 (2 ^ 40) (bare_profile k) ((all_below ByteMove.isOra).symm ▸ s1) s2 s) (by norm_num)⟩
theorem gameE_profile : (gameE k).Profile isOra (fun _ => false) fun _ => 2 :=
  (tools.passes _ _ _ _ _ _ _ _ _ _ _ _ (gate_profile k _)).2.2 _ _ _ _ _ _ _ (bare_profile k)
end Refine.MoulinMajorityFull.Level
