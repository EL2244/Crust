import Refine.MoulinMajorityFull.Proof.AuditDraw
import Refine.MoulinMajorityFull.Proof.CheckOddFill
import Refine.MoulinMajorityFull.Proof.CheckTests
import Refine.MoulinMajorityFull.Proof.CircuitHot
import Refine.MoulinMajorityFull.Proof.CoordinatorLocal
import Refine.MoulinMajorityFull.Proof.DealTakeFinal
import Refine.MoulinMajorityFull.Proof.FieldRootsCode
import Refine.MoulinMajorityFull.Proof.FipsBase
import Refine.MoulinMajorityFull.Proof.IdentifyBase
import Refine.MoulinMajorityFull.Proof.KeyStaged
import Refine.MoulinMajorityFull.Proof.LinkSendWait
import Refine.MoulinMajorityFull.Proof.Mixer
import Refine.MoulinMajorityFull.Proof.MovedEntry
import Refine.MoulinMajorityFull.Proof.MovedSpec
import Refine.MoulinMajorityFull.Proof.PackedShapeCommit
import Refine.MoulinMajorityFull.Proof.PackedShapeSizes
import Refine.MoulinMajorityFull.Proof.ProgramNodeAt
import Refine.MoulinMajorityFull.Proof.ProgramRoundWeighLeft
import Refine.MoulinMajorityFull.Proof.QuorumOf
import Refine.MoulinMajorityFull.Proof.Slots
import Refine.MoulinMajorityFull.Proof.Task
import Refine.MoulinMajorityFull.Proof.WireReaders
import Refine.MoulinMajorityFull.Proof.WireRounds
import MoulinMajority.Proof.PostPlan
open Common
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_majority_full MoulinMajority
variable [X : MoulinMajority.Rust.Ext] {G : Setup}

omit X in
theorem dealer_weight {t : MoulinMajority.Task G} (ht : t.Ok) {p : ℕ} {i : Party G} (hp : partyOfPlace t p = some i) :
    weightOf Moulin.P t .Dealers p = (weightIn t.dealers.toFinset i).1 ∧
      weightOf q t .Dealers p = (weightIn t.dealers.toFinset i).2 := by
  obtain ⟨hl, e⟩ := List.getElem?_eq_some_iff.1 (show (allParties t)[p]? = _ from hp)
  have w {m} [Fact m.Prime] := weightOf_game (m := m) ht .Dealers (p := p) hl
  simp only [e, sideParties] at w
  by_cases hi : i ∈ t.dealers
  · have hi' : i ∈ t.dealers.toFinset := List.mem_toFinset.2 hi
    rw [w, w, weightIn, if_pos hi', if_pos hi, if_pos hi, MoulinMajority.weight, Prod.fst_prod, Prod.snd_prod]
    exact ⟨Finset.prod_congr (by convert rfl) fun c _ => by simp, Finset.prod_congr (by convert rfl) fun c _ => by simp⟩
  · have hi' : i ∉ t.dealers.toFinset := fun h => hi (List.mem_toFinset.1 h)
    rw [w, w, weightIn, if_neg hi', if_neg hi, if_neg hi]
    simp

omit X in
theorem key_weightP (ok : G.Ok) {x : link.Link} {H : Here G} {s : Stage} (hx : LinkIs x H s) (ht : H.l.task.Ok)
    (hnp : NewPoints H.l.task) (hs : Small H.l.task) :
    quorum.Quorum.weight field.Fp.Insts.Moulin_majority_fullFieldScalar x.quorum.val .Dealers x.place ⦃ r =>
      FpOk r ∧ fpOf r = (weightIn H.l.task.dealers.toFinset H.l.party).1 ⦄ := by
  have hp := hx.place
  have hl : x.place.val < (allParties H.l.task).length := (List.getElem?_eq_some_iff.1 hp).1
  exact spec_mono (quorum_weight_spec fpLaws ok hnp hx.group hs .Dealers x.place hl) fun r ⟨g, v⟩ =>
    ⟨g, v.trans (dealer_weight ht hp).1⟩

omit X in
theorem key_weightQ (ok : G.Ok) {x : link.Link} {H : Here G} {s : Stage} (hx : LinkIs x H s) (ht : H.l.task.Ok)
    (hnp : NewPoints H.l.task) (hs : Small H.l.task) :
    quorum.Quorum.weight field.Fq.Insts.Moulin_majority_fullFieldScalar x.quorum.val .Dealers x.place ⦃ r =>
      FqOk r ∧ fqOf r = (weightIn H.l.task.dealers.toFinset H.l.party).2 ⦄ := by
  have hp := hx.place
  have hl : x.place.val < (allParties H.l.task).length := (List.getElem?_eq_some_iff.1 hp).1
  exact spec_mono (quorum_weight_spec fqLaws ok hnp hx.group hs .Dealers x.place hl) fun r ⟨g, v⟩ =>
    ⟨g, v.trans (dealer_weight ht hp).2⟩
end Refine.MoulinMajorityFull
