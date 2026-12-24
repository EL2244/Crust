import Refine.MoulinMajorityFull.Proof.RelayCosts
open MoulinMajority MoulinMajority.Approvals
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Finset Function Shared.Games Moulin.Proof Common
open Common (Layer Sends onBelow)
variable {G : Setup} {α β : Type}

set_option maxHeartbeats 1000000 in
theorem host_msgs2 (k : Kit G) (N : ℕ) (x : Move G) (s : St G) : Law.Calls (msgs (G := G)) (St.host k N x s) 2 := by
  cases x <;>
  simp only [St.host, St.ask, St.start, St.sign, St.step, St.disclose, St.finish, Proc.word, Proc.approveKey, Proc.approve,
    Proc.vouch, Proc.reshare, passing, fileIn, RunOf.digest, keyHashing, certRead, approvalRead, real, below, saying, hashing,
    Law.map_eq, bind, pure, Prog.bind] <;>
  repeat (first
    | exact calls_ret
    | (apply calls_ask_free rfl; intro _)
    | (apply calls_ask_one; intro _)
    | split
    | simp only [Prog.bind]
    | rw [prog_bind_assoc]
    | (refine Hop.calls_le (m := 2) (withdrawReads_msgs _ _) (fun _ => ?_) (by norm_num)))

theorem relay_steps_calls (k : Kit G) (N : ℕ) (fin : α → St G → Dn G β) (hfin : ∀ a s, Law.Calls (fun _ => true) (fin a s) 0) :
    (relay k N fin).Steps Move.isOra (Sum.elim isOra fun _ => true) (fun _ => True) 549755813896 :=
  ⟨fun _ => trivial, fun x s _ _ => Law.calls_iff.1 (calls_all _ (host_calls k N x s)),
    fun a s _ => Law.calls_mono (calls_all _ (hfin a s)) (Nat.zero_le _)⟩
theorem relay_steps_msgs (k : Kit G) (N : ℕ) (fin : α → St G → Dn G β) (hfin : ∀ a s, Law.Calls (fun _ => true) (fin a s) 0) :
    (relay k N fin).Steps Move.isOra (onBelow fun y => !isOra y) (fun _ => True) 2 :=
  ⟨fun _ => trivial, fun x s _ _ => Law.calls_iff.1 (host_msgs2 k N x s),
    fun a s _ => Law.calls_mono (calls_all _ (hfin a s)) (Nat.zero_le _)⟩
end Refine.MoulinMajorityFull
