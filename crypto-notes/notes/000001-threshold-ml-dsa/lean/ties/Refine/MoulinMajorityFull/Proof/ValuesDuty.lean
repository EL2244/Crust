import Refine.MoulinMajorityFull.Proof.KeyShareBytes
import Refine.MoulinMajorityFull.Proof.PartyWords
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Shared.Games Moulin.Proof Common
variable {X : Tables}

theorem certifies_of_on {d rep c : Bytes} {x : MoulinMajority.Approvals.Report} (h : reportOn X d rep = some x) :
    Words.verifies X x (X.holding rep) c ↔ ∃ σ ∈ readSig c, Certifies X x σ := by
  obtain ⟨reads, rfl, -⟩ := reportOn_eq_some.1 h
  exact exists_congr fun σ => and_congr_right fun _ => (and_iff_right reads).symm
end Refine.MoulinMajorityFull
