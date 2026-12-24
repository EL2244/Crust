import Refine.MoulinMajorityFull.Proof.PackedDealCoordinatorRoom
open Common Moulin MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull.Packed
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_majority_full MoulinMajority MoulinMajority.Packed
variable [X : MoulinMajority.Rust.Ext] {G : Setup} {t : MoulinMajority.Task G}

def entryBytes (t : MoulinMajority.Task G) (i : Party G) (b : Message G) : Bytes := ((packing t i 2 b).map fun z => MoulinMajority.pack [z.1] z.2).flatten

def toldValues (t : MoulinMajority.Task G) (B : Party G → Option (Message G)) (x : Bool × Bool × ℕ) : List Twin := t.partyList.flatMap fun i =>
  (toldAt t i x).map fun y => (B i).elim 0 fun b => b.deal x.1 y.1 y.2
def toldCoverValues (t : MoulinMajority.Task G) (B : Party G → Option (Message G)) : List Fp := t.partyList.flatMap fun i =>
  (List.range ((t.slots - 1) * coverDealings t)).map fun n => (B i).elim 0 fun b => (b.toCoordinator n).1

structure DecodedIs (d : packed.deal.Decoded) (t : MoulinMajority.Task G) (B : Party G → Option (Message G)) : Prop where
  (plain : wordsP d.plain = (toldValues t B (false, false, (count t false).1)).map (·.1))
  (kept : wordsP d.kept = (toldValues t B (true, false, (count t true).1)).map (·.1))
  (kept_q : wordsQ d.kept_q = (toldValues t B (true, true, (count t true).2)).map (·.2))
  (told : wordsP d.told = toldCoverValues t B)
  (ok : OkP d.plain ∧ OkP d.kept ∧ OkQ d.kept_q ∧ OkP d.told)

theorem toldValues_none (t : MoulinMajority.Task G) (x : Bool × Bool × ℕ) :
    toldValues t (fun _ => none) x = List.replicate ((t.partyList.map fun i => (toldAt t i x).length).sum) 0 := by
  rw [List.eq_replicate_iff]
  refine ⟨by simp [toldValues, List.length_flatMap], fun a ha => ?_⟩
  simp only [toldValues, List.mem_flatMap, List.mem_map] at ha
  obtain ⟨_, _, _, _, rfl⟩ := ha
  rfl
theorem toldCover_none (t : MoulinMajority.Task G) :
    toldCoverValues t (fun _ => none) = List.replicate (t.partyList.length * ((t.slots - 1) * coverDealings t)) 0 := by
  rw [List.eq_replicate_iff]
  refine ⟨by simp [toldCoverValues, List.length_flatMap], fun a ha => ?_⟩
  simp only [toldCoverValues, List.mem_flatMap, List.mem_map] at ha
  obtain ⟨_, _, _, _, rfl⟩ := ha
  rfl
theorem countsUpTo_all (t : MoulinMajority.Task G) (v : ℕ) (hv : v < 4) : (countsUpTo t t.partyList.length).getD v 0 =
    (t.partyList.map fun i => (packCounts t i).getD v 0).sum := by
  rw [countsUpTo, List.getD_eq_getElem _ _ (by simpa using hv), List.getElem_map, List.getElem_range, List.take_length]
theorem packCounts_eq (t : MoulinMajority.Task G) (i : Party G) : packCounts t i = [(toldAt t i (false, false, (count t false).1)).length,
    (toldAt t i (true, false, (count t true).1)).length, (toldAt t i (true, true, (count t true).2)).length,
    (t.slots - 1) * coverDealings t] := by
  unfold packCounts
  rw [show (packing t i 2 {}).map (·.1.2) = ((packing t i 2 {}).map (·.1)).map (·.2) by simp [List.map_map], packing_two_forms]
  rfl

def heard (t : MoulinMajority.Task G) (B : Party G → Message G) (i : Party G) (e : Bool) (j : Party G) (g : ℕ) : Twin :=
  (if (j, g) ∈ toldAt t i (e, false, (count t e).1) then ((B i).deal e j g).1 else 0,
    if (j, g) ∈ toldAt t i (e, true, (count t e).2) then ((B i).deal e j g).2 else 0)

def coverSums (t : MoulinMajority.Task G) (B : Party G → Message G) (part parts : ℕ) : List Fp :=
  (List.range (t.slots * coverCount t)).map fun e => let n := e / t.slots; let s := e % t.slots
    if s = 0 then 0 else (outputs t (fun i g => if t.partyList.idxOf i % parts = part then
      (B i).toCoordinator ((t.slots - 1) * g + s - 1) else 0) n).1

end Refine.MoulinMajorityFull.Packed
