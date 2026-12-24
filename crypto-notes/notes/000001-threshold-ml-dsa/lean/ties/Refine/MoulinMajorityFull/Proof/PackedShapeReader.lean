import Refine.MoulinMajorityFull.Proof.PackedShapeSlots
import Refine.MoulinMajorityFull.Proof.PointsSpecSmall
import Rust.MoulinMajorityFull.Funs.PackedSlots
noncomputable section
namespace Refine.MoulinMajorityFull.Packed
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow moulin_majority_full MoulinMajority
open Refine.MoulinMajorityFull.Turns (span_loop nextOf)
variable {F : Type} {I : field.Scalar F} {m : ℕ} {G : Setup} {t : MoulinMajority.Task G}

def ReaderIs [Fact m.Prime] (L : Laws I m) (R : packed.slots.SlotReader F) (pts : List ℕ) (k : ℕ) : Prop :=
  R.weights.val.length = k ∧ (∀ w ∈ R.weights.val, Goods L w.val) ∧
    R.weights.val.map (fun w => w.val.map L.val) = (slotPtsM m k).map (lagrL (numL pts))

def wAt (L : Laws I m) (R : packed.slots.SlotReader F) (place : ℕ) : List (ZMod m) :=
  R.weights.val.map fun w => (w.val.map L.val).getD place 0

@[step] theorem shape_slot_points_spec (L : Laws I m) {s : packed.shape.Shape} (h : ShapeIs s t) (hk : 1 ≤ t.slots)
    (hk' : t.slots ≤ 256) : packed.shape.Shape.slot_points I s ⦃ r => Goods L r.val ∧ r.val.map L.val = slotPtsM m t.slots ⦄ := by
  unfold packed.shape.Shape.slot_points
  have := slot_points_spec L s.k (by rw [h.k]; exact hk) (by rw [h.k]; exact hk')
  rwa [h.k] at this

theorem reader_loop_spec [Fact m.Prime] (L : Laws I m) (ps sl : alloc.vec.Vec F) (gps : Goods L ps.val) (gsl : Goods L sl.val)
    (ws : alloc.vec.Vec (alloc.vec.Vec F)) (hws : ws.val = []) :
    packed.slots.SlotReader.new_loop I ⟨0#usize, alloc.vec.Vec.len sl⟩ ps sl ws ⦃ v => v.val.length = sl.val.length ∧
      (∀ w ∈ v.val, Goods L w.val) ∧ v.val.map (fun w => w.val.map L.val) = (sl.val.map L.val).map (lagrL (ps.val.map L.val)) ⦄ := by
  unfold packed.slots.SlotReader.new_loop
  refine span_loop _ (fun p (v : alloc.vec.Vec (alloc.vec.Vec F)) => v.val.length = p ∧ (∀ w ∈ v.val, Goods L w.val) ∧
    v.val.map (fun w => w.val.map L.val) = ((sl.val.map L.val).take p).map (lagrL (ps.val.map L.val))) _ _ _ _ (by simp)
    ⟨by simp [hws], by simp [hws], by simp [hws]⟩ ?_ ?_
  · intro s it it' v hs e ⟨h1, h2, h3⟩
    have hs' : s.val < sl.val.length := by simpa using hs
    simp only [packed.slots.SlotReader.new_loop.body, e, bind_tc_ok]
    step as ⟨x, hx⟩
    have gx : L.good x := gsl x (by rw [hx]; exact List.getElem_mem _)
    step with points_lagrange_spec L (alloc.vec.Vec.deref ps) (by simpa [Code.deref_val] using gps) x gx as ⟨w, gw, hw⟩
    rw [Code.deref_val] at hw
    have hlen : v.val.length < Usize.max := by rw [h1]; scalar_tac
    step as ⟨v', hv'⟩
    refine ⟨_, rfl, by simp [hv', h1], ?_, ?_⟩
    · intro u hu; rw [hv', List.mem_append] at hu; rcases hu with hu | hu
      · exact h2 u hu
      · simp at hu; exact hu ▸ gw
    · rw [hv', List.map_append, h3, List.map_take, List.take_add_one, List.map_append]
      simp [List.getElem?_eq_getElem hs', hw, hx]
  · intro it it' v e I
    simp only [packed.slots.SlotReader.new_loop.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [List.take_of_length_le (by simp)] at I
    simpa using I

@[step] theorem reader_new_spec [Fact m.Prime] (L : Laws I m) {s : packed.shape.Shape} (h : ShapeIs s t) (hk : 1 ≤ t.slots)
    (hk' : t.slots ≤ 256) : packed.slots.SlotReader.new I s ⦃ R => ReaderIs L R (sPts t) t.slots ⦄ := by
  unfold packed.slots.SlotReader.new
  step as ⟨sv, hsv⟩
  step with points_numbers_spec L sv as ⟨ps, gps, hps⟩
  rw [hsv] at hps
  step with shape_slot_points_spec L h hk hk' as ⟨sl, gsl, hsl⟩
  have hl : sl.val.length = t.slots := by simpa [slotPtsM] using congrArg List.length hsl
  step with reader_loop_spec L ps sl gps gsl _ (Code.with_capacity_val _) as ⟨v, hv1, hv2, hv3⟩
  refine ⟨by rw [hv1, hl], hv2, ?_⟩
  rw [hv3, hsl, hps]
end Refine.MoulinMajorityFull.Packed
