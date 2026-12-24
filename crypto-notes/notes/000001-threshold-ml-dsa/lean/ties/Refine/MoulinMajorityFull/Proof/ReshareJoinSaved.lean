import Refine.MoulinMajorityFull.Proof.AuditDraw
import Refine.MoulinMajorityFull.Proof.CheckOddFill
import Refine.MoulinMajorityFull.Proof.CheckTests
import Refine.MoulinMajorityFull.Proof.CircuitHot
import Refine.MoulinMajorityFull.Proof.CoordinatorLocal
import Refine.MoulinMajorityFull.Proof.DealTakeFinal
import Refine.MoulinMajorityFull.Proof.FieldRootsCode
import Refine.MoulinMajorityFull.Proof.FipsBase
import Refine.MoulinMajorityFull.Proof.IdentifyBase
import Refine.MoulinMajorityFull.Proof.KeyShareGame
import Refine.MoulinMajorityFull.Proof.KeyStaged
import Refine.MoulinMajorityFull.Proof.LinkSendWait
import Refine.MoulinMajorityFull.Proof.Mixer
import Refine.MoulinMajorityFull.Proof.MovedEntry
import Refine.MoulinMajorityFull.Proof.PackedShapeSizes
import Refine.MoulinMajorityFull.Proof.ProgramNodeAt
import Refine.MoulinMajorityFull.Proof.ProgramRoundWeighLeft
import Refine.MoulinMajorityFull.Proof.QuorumOf
import Refine.MoulinMajorityFull.Proof.Slots
import Refine.MoulinMajorityFull.Proof.Task
import Refine.MoulinMajorityFull.Proof.WireReaders
import Refine.MoulinMajorityFull.Proof.WireRounds
import MoulinMajority.Proof.PostPlan
open Common MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_majority_full
variable {G : Setup} [X : MoulinMajority.Rust.Ext]

omit X in
theorem saved_fits_at {sv : Saved} {t : MoulinMajority.Task G} {i : Party G}
    {keys : Party G → Bytes} {row : Bytes} (hnp : NewPoints t) (hi : i ∈ t.receiverList)
    (hcalled : sv.called.length = 64) (hroster : CommitteeFits sv.committee) (hN : committeeSize sv.committee = t.receiverList.length)
    (hseat : sv.party = G.point i) (horigin : sv.origin = [] ∨ sv.origin.length = 64)
    (hkeys : sv.keys = row.drop (64 * t.partyList.length)) (hrow : row.length = 64 * (allParties t).length)
    (hblk : ∀ p j, partyOfPlace t p = some j → j ≠ i → blockAt 64 p row = keys j)
    (hon : ∀ j ∈ G.members (G.committee i), j ∈ t.receiverList) (hcount : #(G.members (G.committee i)) = t.receiverList.length) :
    sv.Fits ∧ sv.At i keys := by
  obtain ⟨k, hk', rfl⟩ := List.getElem_of_mem hi
  have hpt := hnp k hk'
  refine ⟨⟨hcalled, hroster, ⟨by rw [hseat, hpt]; omega, by rw [hseat, hpt, hN]; omega⟩, horigin, ?_⟩,
    ⟨by rw [hN, hcount], by rw [hseat], ?_⟩⟩
  · rw [hkeys, List.length_drop, hrow, hN]; simp [allParties]; ring_nf; omega
  · intro j hj hne
    obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem (hon j hj)
    rw [hnp m hm]
    have hs : partyOfPlace t (t.partyList.length + m) = some t.receiverList[m] := by
      simp [partyOfPlace, List.getElem?_append_right]
    rw [← hblk _ _ hs hne, Saved.pair, hkeys, blockAt, List.drop_drop]
    congr 2
    omega

end Refine.MoulinMajorityFull
