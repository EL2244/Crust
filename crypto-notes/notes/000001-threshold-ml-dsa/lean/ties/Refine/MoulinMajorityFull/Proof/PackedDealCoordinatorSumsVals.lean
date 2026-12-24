import Refine.MoulinMajorityFull.Proof.DealAdd
import Refine.MoulinMajorityFull.Proof.DealtSpec
import Refine.MoulinMajorityFull.Proof.PackedShapeSizes
import Refine.MoulinMajorityFull.Proof.PackedSumsDefs
import Refine.MoulinMajorityFull.Proof.PackedSumsNat2
open MoulinMajority.Packed
noncomputable section
namespace Refine.MoulinMajorityFull.Packed
open Classical Finset Shared.Games Moulin.Proof MoulinMajority MoulinMajority.Packed
variable {G : Setup} (t : MoulinMajority.Task G)

theorem list_sum_index {α K : Type} [AddCommMonoid K] (l : List α) (d : α) (f : α → K) :
    (l.map f).sum = ∑ a ∈ Finset.range l.length, f (l.getD a d) := by
  induction l using List.reverseRecOn with
  | nil => simp
  | append_singleton l z ih =>
    rw [List.map_append, List.sum_append, ih, List.length_append, List.length_singleton, Finset.sum_range_succ]
    congr 1
    · apply Finset.sum_congr rfl; intro a ha
      rw [List.getD_append _ _ _ _ (Finset.mem_range.1 ha)]
    · simp [List.getD_append_right]

theorem openD_eq (ht : Ok t) (b : Bool) {p : ℕ} (hp : p < (holders t b).length) (D : ℕ) :
    openD ((holders t b).map G.point) (degree t b) D (G.point ((holders t b)[p])) =
      (List.range D).filter fun g => decide ((holders t b)[p] ∈ openParties t b g) := by
  have inj := point_injOn_old ht
  have hnd := Packed.seats_nodup (t := t) b
  have hpm : G.point ((holders t b)[p]) ∈ (holders t b).map G.point := List.mem_map.2 ⟨_, List.getElem_mem hp, rfl⟩
  have hidx : ((holders t b).map G.point).idxOf (G.point ((holders t b)[p])) = p := by
    have hq : ((holders t b).map G.point).idxOf (G.point ((holders t b)[p])) < (holders t b).length := by
      have := List.idxOf_lt_length_of_mem hpm; simpa using this
    have e : ((holders t b).map G.point)[((holders t b).map G.point).idxOf (G.point ((holders t b)[p]))]'(by simpa using hq) =
        G.point ((holders t b)[p]) := List.getElem_idxOf _
    rw [List.getElem_map] at e
    have e2 := inj (seats_sub b (List.mem_toFinset.2 (List.getElem_mem hq))) (seats_sub b (List.mem_toFinset.2 (List.getElem_mem hp))) e
    exact (hnd.getElem_inj_iff).1 e2
  unfold openD
  rw [if_pos hpm, hidx, List.length_map]
  apply List.filter_congr; intro g _
  simp only [decide_eq_decide]
  rw [opened_rfl, mem_rotate_take hnd hp]

theorem coordinatorIdxOf_point (ht : Ok t) (b : Bool) {p : ℕ} (hp : p < (holders t b).length) :
    ((holders t b).map G.point).idxOf (G.point ((holders t b)[p])) = p := by
  have inj := point_injOn_old ht
  have hnd := Packed.seats_nodup (t := t) b
  have hpm : G.point ((holders t b)[p]) ∈ (holders t b).map G.point := List.mem_map.2 ⟨_, List.getElem_mem hp, rfl⟩
  have hq : ((holders t b).map G.point).idxOf (G.point ((holders t b)[p])) < (holders t b).length := by
    have := List.idxOf_lt_length_of_mem hpm; simpa using this
  have e : ((holders t b).map G.point)[((holders t b).map G.point).idxOf (G.point ((holders t b)[p]))]'(by simpa using hq) =
      G.point ((holders t b)[p]) := List.getElem_idxOf _
  rw [List.getElem_map] at e
  exact (hnd.getElem_inj_iff).1 (inj (seats_sub b (List.mem_toFinset.2 (List.getElem_mem hq)))
    (seats_sub b (List.mem_toFinset.2 (List.getElem_mem hp))) e)

theorem mem_toldAt (i : Party G) (x : Bool × Bool × ℕ) (j : Party G) (g : ℕ) :
    (j, g) ∈ toldAt t i x ↔ j ∈ holders t x.1 ∧ g < Check.ceilDiv x.2.2 (Packed.width t) ∧ j ∈ toldParties t x.1 i g := by
  unfold toldAt
  simp only [List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range, decide_eq_true_eq, Prod.mk.injEq]
  constructor
  · rintro ⟨j', hj', g', ⟨hg', ht'⟩, rfl, rfl⟩; exact ⟨hj', hg', ht'⟩
  · rintro ⟨hj, hg, ht'⟩; exact ⟨j, hj, g, ⟨hg, ht'⟩, rfl, rfl⟩

theorem toldN_mem (ht : Ok t) (b : Bool) {i : Party G} (hi : i ∈ t.parties) {j : Party G} (hj : j ∈ t.parties) (g : ℕ) :
    G.point j ∈ toldN ((holders t b).map G.point) (degree t b) (G.point i) g ↔ j ∈ toldParties t b i g := by
  rw [toldN_point ht b hi g]
  constructor
  · intro h
    obtain ⟨y, hy, e⟩ := List.mem_map.1 h
    have hyo : y ∈ t.parties := seats_sub (t := t) b (List.mem_toFinset.2 (List.mem_rotate.1 (List.mem_of_mem_take (told_sub b i g hy))))
    rwa [← point_injOn_old ht hyo hj e]
  · exact List.mem_map_of_mem
end Refine.MoulinMajorityFull.Packed
