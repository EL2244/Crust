import MoulinHelped.Adaptive.Counted.Witness.AlikeBase
import MoulinHelped.Adaptive.Counted.Witness.Held
import MoulinHelped.Adaptive.Counted.Witness.PrepPacked
/-! # A party of a packed batch reads the parties of its session alone -/
noncomputable section
open MoulinMajority
namespace MoulinHelped.Adaptive.Counted.Witness.Slots
open Classical Finset Function Shared.Games Moulin.Proof Common Cost
open Front MoulinHelped.Adaptive.Packed
open Moulin.Engine (nth)
local instance : Bad := ⟨fun _ => False⟩
variable {G : Setup} {t : Task G} (i : Party G) (o : PartyState G)

theorem streams_held {j : Party G} (h : j ∈ t.parties) : (held t o).streams j = o.streams j := held_streams o (joins_party h)
theorem outputs_congr {x y : Party G → Vals} (h : ∀ j ∈ t.parties, x j = y j) : Packed.outputs t x = Packed.outputs t y :=
  funext fun _ => sum_congr rfl fun j hj => by rw [h j hj]
variable (F : Facts t)
include F
theorem holder_mem {b j} (h : j ∈ dealtTo t b) : j ∈ t.parties := by
  have := (mem_sort _).1 h
  split_ifs at this
  exacts [F.keepOld this, this]
theorem poly_held (b) : poly t i (held t o) b = poly t i o b := funext₂ fun _ _ => by
  unfold Packed.poly through
  refine sum_congr rfl fun j hj => ?_
  beta_reduce
  rw [streams_held o (holder_mem F (List.mem_toFinset.1 (mem_of_mem_erase (mem_sdiff.1 hj).1)))]
theorem entry_held (b) : entry t i (held t o) b = entry t i o b := funext fun j => congrArg (MoulinMajority.cut _) (funext fun g => by
  split_ifs with m
  · have m' : j ∈ openParties t b g := by
      unfold toldParties at m; dsimp only at m; split_ifs at m
      exacts [List.mem_of_mem_erase m, List.mem_of_mem_tail m, m]
    rw [poly_held i o F, streams_held o (holder_mem F (List.mem_rotate.1 (List.mem_of_mem_take m')))]
  · rfl)
theorem points_held (b) : points t i (held t o) b = points t i o b := by
  unfold Packed.points
  split_ifs with h
  · have e : (held t o).received b i = head (o.received b i) := heads_at (joins_party (holder_mem F h)) _
    have a := F.counts.2.2.2.2.2.2 b
    have c : (count t b).2 ≤ 2 ^ 22 := by cases b; exacts [Nat.zero_le _, F.counts.2.2.2.1.trans (by norm_num)]
    rw [e, poly_held i o F, outputs_congr (y := fun j => if j = i then poly t i o b (G.point i) else nth ((o.streams j).2 (.point b)))
      fun j hj => by rw [streams_held o hj]]
    funext n
    simp only [head, MoulinMajority.cut, Pi.add_apply, Prod.fst_add, Prod.snd_add]
    congr 1 <;> refine ite_congr rfl (fun _ => by rw [if_pos (by omega)]) fun _ => rfl
  · rfl
theorem eval_held : Packed.eval t i (held t o) = Packed.eval t i o := funext fun x => by simp only [Packed.eval, points_held i o F]
theorem nonceMask_held : nonceMask t i (held t o) = nonceMask t i o := funext fun n => by simp only [nonceMask, points_held i o F]
theorem tie_held : tie t i (held t o) = tie t i o := funext₂ fun g s => by simp only [tie, poly_held i o F]
theorem cover_held {j} (h : j ∈ t.parties ∨ j = i) : cover t i (held t o) j = cover t i o j := by
  unfold Packed.cover
  dsimp only
  split_ifs with e
  · rw [tie_held i o F, sum_congr rfl fun j hj => by rw [streams_held o (mem_of_mem_erase hj)]]
  · rw [streams_held o (h.resolve_right e)]
theorem told_held : toldCovers t i (held t o) = toldCovers t i o := by
  have e (x) : through G.point t.parties (cover t i (held t o)) x = through G.point t.parties (cover t i o) x :=
    sum_congr rfl fun j hj => by rw [cover_held i o F (.inl hj)]
  simp only [toldCovers, e, tie_held i o F]
theorem covers_held : covers t i (held t o) = covers t i o := funext fun n => by
  rw [covers, covers, cover_held i o F (.inr rfl), outputs_congr fun j hj => by rw [streams_held o hj]]
theorem covered_held (r n l) : covered t i r n l (held t o) = covered t i r n l o := by simp only [covered, eval_held i o F, covers_held i o F]
end MoulinHelped.Adaptive.Counted.Witness.Slots
