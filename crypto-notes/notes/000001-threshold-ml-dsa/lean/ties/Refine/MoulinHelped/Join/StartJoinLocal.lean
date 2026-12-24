import Quantum.Proof.BuiltOwn
import Quantum.Proof.WalkChainRuleCut
import Refine.MoulinHelped.Join.StartOpen
import Refine.MoulinHelped.Join.StartOpenWire
import Refine.MoulinHelped.Join.StartSend
import Refine.MoulinHelped.Join.StartSetup
open MoulinHelped
noncomputable section
namespace Refine.Helped
open Classical Finset Shared.Games Moulin.Proof Common MoulinHelped
variable {G : Setup} {β : Type} (X : Tables)

def firstH (K : Kem) (d : Duty G) (j : Party G) (t : MoulinHelped.Task G) (parts : List Bytes) (u u2 : MoulinHelped.Stream) : Here G :=
  let H1 := setupH K d (Here.begin j t parts) u u2
  { H1 with l := { H1.l with last := {} }, echo := ∅, lists := false, spread := false }

theorem local_start (K : Kem) (d : Duty G) (rest : Last (PrepResult G) → Run G β) (j : Party G) (t : MoulinHelped.Task G) (parts : List Bytes)
    (L0 : Line)
    (hk : ∀ i ∈ openTargets t j, K.key (d.hostKey i)) (m : Bytes)
    (hm : EndsP X ((setupH K d (Here.begin j t parts) (L0.host.source X) (L0.host.later.source X)).message {})
      (if t.attempts = 0 then L0.later.later else L0.later) (.ok m) (if t.attempts = 0 then L0.later.later else L0.later))
    (hnl : let H1 := setupH K d (Here.begin j t parts) (L0.host.source X) (L0.host.later.source X)
      H1.l.fields.any (fun | .echo w _ to' .. => decide (H1.l.party ∉ to' ∧ (H1.l.task.slots = 0 ∨ w = "locked")) | .toCoordinator .. => decide (H1.l.attempts ≠ 0) | .sum .. => if H1.l.fast then decide (H1.l.n = H1.l.start + 3) else if H1.l.task.receivers = ∅ then decide (H1.l.n = 19 ∧ H1.l.task.attempts ≠ 0) else decide (H1.l.party ∈ H1.l.task.parties) | _ => false) = false) :
    next X (Run.prog (startRun K d rest) (Here.begin j t parts)) L0 =
      .wait (if (setupH K d (Here.begin j t parts) (L0.host.source X) (L0.host.later.source X)).Sends then some m else none)
        (fun got => Run.prog (Here.answer K false got >>= Here.onward (fun r l => early K (firstK t j r l)) >>= rest)
          (firstH K d j t parts (L0.host.source X) (L0.host.later.source X))) (if t.attempts = 0 then L0.later.later else L0.later) := by
  unfold startRun
  rw [next_run_ends X (setup_ends X K d (Here.begin j t parts) L0 hk)]
  rw [next_run_ends X (endsR_get _ _)]
  have e1 : (setupH K d (Here.begin j t parts) (L0.host.source X) (L0.host.later.source X)).l.task = t := rfl
  have e2 : (setupH K d (Here.begin j t parts) (L0.host.source X) (L0.host.later.source X)).l.party = j := rfl
  have e3 : (Here.begin j t parts).l.task.attempts = t.attempts := rfl
  rw [e1, e2, e3, member_send]
  simp only [early, LawfulMonad.bind_assoc]
  rw [next_run_ends X (endsR_get _ _)]
  erw [send_wait X K _ {} ∅ false false _ _ m hm hnl rfl]
  congr 1
end Refine.Helped
