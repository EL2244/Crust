import Refine.MoulinMajorityFull.Proof.PartyRefines
import Refine.MoulinMajorityFull.Proof.PartySound
import Refine.MoulinMajorityFull.Witness.Top.StartLive
noncomputable section
namespace Refine.MoulinMajorityFull.TopWitness

theorem keeps_starter (hw : System.Platform.numBits = 64) (N : ℕ) (r : Rest) :
    Keeps kitB N (signerProgram (G := big) extOf) r 4 (sideB N) (fun _ _ _ => False) :=
  keeps_of_refines (signerProgram_refines hw extOf (fun _ => rfl) topMet.2.1) (good_kitB hw r) (fun _ _ _ _ _ h => h.elim)
    (keeps_partyQ (win := fun _ _ _ => False) kitB N finEnd outEnd (MoulinMajority.OnBytes.lost 0) (qParts extOf) r 4 big_ok kitB_ok (fun y hy => (kitB_takes.1 y).2 hy) hw
      (partyQParts_sound hw extOf (fun _ => rfl) topMet.2.1) reach_four (fun _ _ _ _ _ _ _ h => False.elim h))

theorem start_shows' (hw : System.Platform.numBits = 64) (N : ℕ) (hN : 2 ≤ N) (r : Rest) : 0 < startChance N r :=
  start_shows_live big_ok kitB_ok (fun y hy => (kitB_takes.1 y).2 hy) hw (partyQParts_sound hw extOf (fun _ => rfl) topMet.2.1)
    N hN r (keeps_starter hw N r)
end Refine.MoulinMajorityFull.TopWitness
