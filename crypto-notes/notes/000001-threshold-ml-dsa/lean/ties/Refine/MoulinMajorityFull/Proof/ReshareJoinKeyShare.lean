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
import Refine.MoulinMajorityFull.Proof.PackedShapeSizes
import Refine.MoulinMajorityFull.Proof.ProgramNodeAt
import Refine.MoulinMajorityFull.Proof.ProgramRoundWeighLeft
import Refine.MoulinMajorityFull.Proof.QuorumOf
import Refine.MoulinMajorityFull.Proof.Slots
import Refine.MoulinMajorityFull.Proof.Task
import Refine.MoulinMajorityFull.Proof.WireReaders
import Refine.MoulinMajorityFull.Proof.WireRounds
import MoulinMajority.Proof.PostPlan
open MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_majority_full
variable [X : MoulinMajority.Rust.Ext]

omit X in
theorem shifted_holdsP {r m s : List field.Fp} {a b : Vals}
    (hr : r.length = min (m.length - 16) s.length ∧ (∀ x ∈ r, fpLaws.good x) ∧
      ∀ i < min (m.length - 16) s.length, valAt fpLaws.val r i = valAt fpLaws.val m i + valAt fpLaws.val s i)
    (hm : Check.Tab Check.IsP m 2960 fun k => (a k).1) (hs : Check.Tab Check.IsP s 2960 fun k => (b k).1) :
    HoldsP r 2944 (cut (2944, 1280) (a + b)) := by
  obtain ⟨hl, hg, hv⟩ := hr
  rw [hm.1, hs.1] at hl hv
  rw [Check.holdsP_tab]
  refine ⟨by rw [hl]; rfl, fun i hi => ⟨hg _ (List.getElem_mem hi), ?_⟩⟩
  have hi' : i < 2944 := by rw [hl] at hi; simpa using hi
  have e := hv i (by simpa using hi')
  simp only [valAt, List.getD_eq_getElem?_getD, List.getElem?_map] at e
  rw [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem (by rw [hm.1]; omega),
    List.getElem?_eq_getElem (by rw [hs.1]; omega)] at e
  simp only [Option.map_some, Option.getD_some] at e
  have h1 := (hm.2 i (by rw [hm.1]; omega)).2
  have h2 := (hs.2 i (by rw [hs.1]; omega)).2
  show fpOf r[i] = _
  have : fpLaws.val = fpOf := rfl
  rw [this] at e
  rw [e, h1, h2]
  simp [cut, hi']

omit X in
theorem shifted_holdsQ {r m s : List field.Fq} {a b : Vals}
    (hr : r.length = min (m.length - 32) s.length ∧ (∀ x ∈ r, fqLaws.good x) ∧
      ∀ i < min (m.length - 32) s.length, valAt fqLaws.val r i = valAt fqLaws.val m i + valAt fqLaws.val s i)
    (hm : Check.Tab Check.IsQ m 1312 fun k => (a k).2) (hs : Check.Tab Check.IsQ s 1312 fun k => (b k).2) :
    HoldsQ r 1280 (cut (2944, 1280) (a + b)) := by
  obtain ⟨hl, hg, hv⟩ := hr
  rw [hm.1, hs.1] at hl hv
  rw [Check.holdsQ_tab]
  refine ⟨by rw [hl]; rfl, fun i hi => ⟨hg _ (List.getElem_mem hi), ?_⟩⟩
  have hi' : i < 1280 := by rw [hl] at hi; simpa using hi
  have e := hv i (by simpa using hi')
  simp only [valAt, List.getD_eq_getElem?_getD, List.getElem?_map] at e
  rw [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem (by rw [hm.1]; omega),
    List.getElem?_eq_getElem (by rw [hs.1]; omega)] at e
  simp only [Option.map_some, Option.getD_some] at e
  have h1 := (hm.2 i (by rw [hm.1]; omega)).2
  have h2 := (hs.2 i (by rw [hs.1]; omega)).2
  show fqOf r[i] = _
  have : fqLaws.val = fqOf := rfl
  rw [this] at e
  rw [e, h1, h2]
  simp [cut, hi']

end Refine.MoulinMajorityFull
