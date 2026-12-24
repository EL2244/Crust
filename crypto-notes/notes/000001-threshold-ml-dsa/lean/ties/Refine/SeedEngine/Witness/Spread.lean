import Refine.SeedEngine.Statement.CheckSlots
import Refine.SeedEngine.Proof.Plan
/-! # A ring that folds on two slots -/
noncomputable section
namespace Refine.SeedEngine.Batch.Check.Slots.Witness
open Aeneas Aeneas.Std Rust seed_engine
open seed_engine.program hiding Ring Unit

def few {α : Type} (l : List α) (h : l.length ≤ 8 := by decide) : alloc.vec.Vec α := .from l (by have := Usize.cMax_bound; scalar_tac)
@[simp] theorem few_val {α : Type} (l : List α) (h) : (few l h).val = l := by simp [few]
def wire (ring : Ring) (count : Usize) : Node := { (default : Node) with ring, count }
def place (slot : Usize) (out : Option Wire) (u : Option Public) : Step := { (default : Step) with slot, out, «public» := u }
def plan (small whole : Ring) : Plan :=
  { parties := ⟨15#u32, 0#u32, 7#u32, 3#u32, true⟩, regions := .new _, ties := .new _, numbers := .new _, factors := .new _, factors_ready := 0#usize,
    own_wires := 0#usize, link := none, weighed := 0#usize, folds := .new _, run := false, checks := .new _, covered := false, rounds := .new _,
    firm := none, seals := none
    terms := { (default : keys.Terms) with n := 4#usize, f := 1#usize, slots := 2#usize }
    nodes := few [wire small 1#usize, wire small 1#usize, wire whole 1#usize, wire whole 14#usize] (by simp)
    steps := few [place 0#usize (some 3#usize) none, place 0#usize none (some 0#usize), place 1#usize none (some 0#usize)] (by simp)
    publics := few [⟨whole, 1#usize, 0#usize, false⟩] (by simp)
    lines := few [⟨small, 1#usize, ⟨few [(0#usize, 1#usize)] (by simp), none, none⟩, none, none, some 1#usize, 0#u64, none, few [] (by simp), 0#usize⟩] (by simp) }
def folds (whole : Ring) : Folds :=
  ⟨whole, few [0#usize] (by simp), few [] (by simp), 0#usize, few [8#usize] (by simp), few [0#usize] (by simp), false, none, 1#usize, 2#usize, few [] (by simp),
    few [⟨few [] (by simp), few [] (by simp), 2#usize, 1#usize, 2#usize, 2#usize⟩, ⟨few [0#usize] (by simp), few [] (by simp), 2#usize, 2#usize, 2#usize, 2#usize⟩]
      (by simp), false⟩

theorem met_holds : Met := by
  have base : ∀ small whole, (Valid (plan small whole).terms ∧ ∀ w < (plan small whole).nodes.val.length, (node (plan small whole) w).count.val < cap) ∧
      ∀ a ∈ (folds whole).by_slot.val, Placed (plan small whole) (folds whole) a := fun small whole => by
    refine ⟨⟨by simp [Valid, plan], fun w hw => ?_⟩, fun a m => ?_⟩
    · have : w < 4 := by simpa [plan] using hw
      interval_cases w <;> simp [node, plan, wire, cap]
    · simp only [folds, few_val, List.mem_cons, List.not_mem_nil, or_false] at m
      rcases m with rfl | rfl <;> constructor <;>
        simp [order, ofSlot, folds, plan, line, node, step, shown, slotAt, place, wire, nats, IsWire, IsShown, IsPicks, starLanes, Check.joined, cap]
  rintro ring (rfl | rfl)
  · refine ⟨plan .Bit .K, folds .K, ⟨(base ..).1, by simp [folds], by simp [folds, nats], ⟨rfl, fun l hl => ?_⟩, fun a m => ⟨(base ..).2 a m, ?_⟩⟩, rfl,
      by simp [folds, slotAt, step, plan, place], _, List.mem_cons_of_mem _ List.mem_cons_self, 0, by simp [nats], by simp [slotAt, step, plan, place],
      by simp [line, plan]⟩
    · obtain rfl : l = 0 := by simpa [folds] using hl
      simp [folds, plan, step, place, node, wire, nats, IsWire, blocks]
    · simp only [folds, few_val, List.mem_cons, List.not_mem_nil, or_false] at m
      rcases m with rfl | rfl <;>
        simp [OverField, order, ofSlot, folds, plan, line, node, wire, nats, IsWire, LineOk, RowOk, FormOk, formWires, checkK, blocks, cap]
  · refine ⟨plan (.Z 17#usize) (.L 17#usize), folds (.L 17#usize), ⟨(base ..).1, by simp [folds], by simp [folds, nats], ⟨rfl, fun l hl => ?_⟩,
      fun a m => ⟨(base ..).2 a m, ?_⟩⟩, rfl, by simp [folds, slotAt, step, plan, place], _, List.mem_cons_of_mem _ List.mem_cons_self, 0, by simp [nats],
      by simp [slotAt, step, plan, place], by simp [line, plan]⟩
    · obtain rfl : l = 0 := by simpa [folds] using hl
      simp [folds, plan, step, place, node, wire, nats, IsWire, blocks]
    · simp only [folds, few_val, List.mem_cons, List.not_mem_nil, or_false] at m
      rcases m with rfl | rfl <;> simp [OverTwo, folds, plan, line, node, wire, nats, IsWire, formWires, blocks]

end Refine.SeedEngine.Batch.Check.Slots.Witness
