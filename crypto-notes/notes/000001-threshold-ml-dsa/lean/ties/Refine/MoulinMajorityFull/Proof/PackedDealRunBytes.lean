import Refine.MoulinMajorityFull.Proof.PackedDealCoordinator
open MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull.Packed
open Classical Finset Shared.Games Moulin.Proof MoulinMajority MoulinMajority.Packed
variable {G : Setup} {t : MoulinMajority.Task G}

theorem told_words (i : Party G) (x : Bool × Bool × ℕ) (b : Message G) (h : Bool) :
    Bits.wordsOf h (toldAt t i x).length (fun e => (toldAt t i x)[e]?.elim 0 fun y => b.deal x.1 y.1 y.2) =
      (toldAt t i x).map fun y => if h then (b.deal x.1 y.1 y.2).2.val else (b.deal x.1 y.1 y.2).1.val := by
  unfold Bits.wordsOf
  apply List.ext_getElem (by simp)
  intro n h1 h2
  simp only [List.getElem_map, List.getElem_range]
  rw [List.getElem?_eq_getElem (by simpa using h1)]
  rfl

theorem entryBytes_words (i : Party G) (b : Message G) : entryBytes t i b =
    Bits.wrote 44 ((toldAt t i (false, false, (count t false).1)).map fun y => (b.deal false y.1 y.2).1.val) ++
    Bits.wrote 44 ((toldAt t i (true, false, (count t true).1)).map fun y => (b.deal true y.1 y.2).1.val) ++
    Bits.wrote 23 ((toldAt t i (true, true, (count t true).2)).map fun y => (b.deal true y.1 y.2).2.val) ++
    Bits.wrote 44 ((List.range ((t.slots - 1) * coverDealings t)).map fun n => (b.toCoordinator n).1.val) := by
  unfold entryBytes packing
  rw [if_neg (by decide), vectors_two]
  simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.flatten_cons, List.flatten_nil,
    List.append_nil, Bits.pack_one, told_words]
  simp [Bits.wordsOf, MoulinMajority.width, List.append_assoc]
end Refine.MoulinMajorityFull.Packed
