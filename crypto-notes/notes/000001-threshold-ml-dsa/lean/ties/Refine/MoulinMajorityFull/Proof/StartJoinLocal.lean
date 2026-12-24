import Quantum.Proof.BuiltOwn
import Quantum.Proof.WalkChainRuleCut
import Refine.MoulinMajorityFull.Proof.StartOpen
import Refine.MoulinMajorityFull.Proof.StartOpenWire
import Refine.MoulinMajorityFull.Proof.StartSend
import Refine.MoulinMajorityFull.Proof.StartSetup
open MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Finset Shared.Games Moulin.Proof Common MoulinMajority
variable {G : Setup} {β : Type} (X : Tables)

def firstH (K : Kem) (d : Duty G) (j : Party G) (t : MoulinMajority.Task G) (parts : List Bytes) (u u2 : MoulinMajority.Stream) : Here G :=
  let H1 := setupH K d (Here.begin j t parts) u u2
  { H1 with l := { H1.l with last := {} }, echo := ∅, lists := false, spread := false }

theorem local_start (K : Kem) (d : Duty G) (rest : Last (PrepResult G) → Run G β) (j : Party G) (t : MoulinMajority.Task G) (parts : List Bytes)
    (L0 L1 L2 : Line) (y1 y2 : Bytes)
    (h1 : L0.fresh (if t.attempts = 0 then 0 else 2) = (some (.fresh (some y1)), L1))
    (h2 : t.attempts = 0 → L1.fresh 1 = (some (.fresh (some y2)), L2))
    (hk : ∀ i ∈ openTargets t j, K.key (d.hostKey i)) (m : Bytes)
    (hm : EndsP X ((setupH K d (Here.begin j t parts) (X.source y1) (X.source y2)).message {})
      (if t.attempts = 0 then L2 else L1) (.ok m) (if t.attempts = 0 then L2 else L1))
    (hnl : let H1 := setupH K d (Here.begin j t parts) (X.source y1) (X.source y2)
      H1.l.fields.any (fun | .echo w _ to' .. => decide (H1.l.party ∉ to' ∧ (H1.l.task.slots = 0 ∨ w = "locked")) | .toCoordinator .. => decide (H1.l.attempts ≠ 0) | _ => false) = false) :
    next X (Run.prog (startRun K d rest) (Here.begin j t parts)) L0 =
      .wait (if (setupH K d (Here.begin j t parts) (X.source y1) (X.source y2)).Sends then some m else none)
        (fun got => Run.prog (Here.answer K false got >>= Here.onward (fun r l => early K (firstK t j r l)) >>= rest)
          (firstH K d j t parts (X.source y1) (X.source y2))) (if t.attempts = 0 then L2 else L1) := by
  unfold startRun
  rw [next_run_ends X (setup_ends X K d (Here.begin j t parts) L0 L1 L2 y1 y2 h1 h2 hk)]
  rw [next_run_ends X (endsR_get _ _)]
  have e1 : (setupH K d (Here.begin j t parts) (X.source y1) (X.source y2)).l.task = t := rfl
  have e2 : (setupH K d (Here.begin j t parts) (X.source y1) (X.source y2)).l.party = j := rfl
  have e3 : (Here.begin j t parts).l.task.attempts = t.attempts := rfl
  rw [e1, e2, e3, party_send]
  simp only [early, earlyP, LawfulMonad.bind_assoc]
  rw [next_run_ends X (endsR_get _ _)]
  erw [send_wait X K _ {} ∅ false false _ _ m hm hnl rfl]
  congr 1
end Refine.MoulinMajorityFull
