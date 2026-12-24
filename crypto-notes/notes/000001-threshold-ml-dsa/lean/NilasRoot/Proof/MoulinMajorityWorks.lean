import NilasRoot.Proof.MoulinMajorityCalls
import MoulinMajority.Threshold.Main
/-! # The count of calls and the bound under majority Moulin -/
noncomputable section
namespace NilasRoot
open Classical Common Common.Threshold
theorem moulinMajorityWorks : MoulinMajorityWorks := by
  intro G level own
  refine ⟨fun g => MoulinMajority.Threshold.Port.Inv g.shared, ⟨trivial, MoulinMajority.calm_init⟩, fun x g i => within_iff.2
    (Ends.via (c := fun _ => true) (Full.ends (MoulinMajority.Threshold.Port.answer_spends _ x.1 g x.2 i)) fun y => ?_)⟩
  unfold Oracles.Among.place; split_ifs
  exacts [⟨Bool.toNat_le _, fun _ => trivial⟩, ⟨Bool.toNat_le _, fun _ => trivial⟩]
theorem moulinMajorityBound : MoulinMajorityBound := by
  intro G level M n B ok sz hn h
  have caps := (inScheme_holds _ _ _ majorityHash (MoulinMajority.Threshold.model G) G.corrupt id level B).2 false
  refine (underMoulinMajority G level B).trans (MoulinMajority.Threshold.unforgeable G M n level _ ok sz hn (fun i => ?_) fun i => ?_)
  · refine (within_iff.1 (caps Threshold.Move.isOracle n (fun j => ?_) i)).calls
    convert (h j).1 using 2 with z
    rcases z with (z | z) | ⟨z, hz⟩
    exacts [rfl, rfl, by simpa using hz]
  · refine (within_iff.1 (caps (!·.isOracle) M (fun j => ?_) i)).calls
    convert (h j).2 using 2 with z
    rcases z with (z | z) | ⟨z, hz⟩
    exacts [rfl, rfl, by simpa using hz]
end NilasRoot
