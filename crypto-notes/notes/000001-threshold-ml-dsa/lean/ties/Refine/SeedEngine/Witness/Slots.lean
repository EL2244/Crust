import Refine.SeedEngine.Proof.Run.Slots
import Refine.SeedEngine.Witness.Decide
import Refine.SeedEngine.Witness.Plans.Flat
/-! # A ring with two claims -/
noncomputable section
namespace Refine.SeedEngine.Batch.Witness
open Aeneas Aeneas.Std Aeneas.Std.WP Rust seed_engine Slots
open seed_engine.program hiding Ring Unit
open Refine.SeedEngine.Proof

def twoClaims : Folds := ⟨.K, v [], v [], u 1, us [2], us [0], false, none, u 1, u 0, v [],
  v [⟨v [], v [], u 0, u 1, u 0, u 2⟩, ⟨v [], v [], u 1, u 2, u 1, u 3⟩], false⟩
def onSlots : Plan := { flat with
  terms := ⟨u 4, u 1, .repeat 64#usize 3#u8, .Keccak, u 2⟩
  parties := ⟨s 15, s 0, s 7, s 3, true⟩
  nodes := v (List.replicate 4 ⟨.K, u 4, u 0, s 0, false, u 0, false, .Given⟩)
  steps := v [⟨u 2, .Kept, .K, u 2, s 7, none, none, none, none, none, none, false, u 0, none, none, v [], v [], s 0, u 0⟩,
    ⟨u 3, .Open, .K, u 1, s 3, none, none, none, none, none, none, false, u 0, none, none, v [], v [], s 0, u 0⟩,
    ⟨u 3, .Open, .K, u 1, s 3, none, none, none, none, none, none, false, u 1, none, none, v [], v [], s 0, u 0⟩]
  publics := v [], weighed := u 1, folds := v [twoClaims] }

theorem slotsMet_holds : Slots.Met := fun _ => by
  have V : Valid onSlots.terms := by decide +kernel
  obtain ⟨e, -, he⟩ := spec_imp_exists (small_spec onSlots.terms V)
  have ok : SlotsOk onSlots twoClaims := ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  have me : (u 0).val < onSlots.terms.n.val := by decide +kernel
  have slot : slotOf onSlots twoClaims 1 = 1 := by decide +kernel
  have due : Due onSlots twoClaims (u 0).val 2 1 := by unfold Due Sends; decide +kernel
  let z : Array U8 64#usize := .repeat 64#usize 0#u8
  refine ⟨⟨onSlots, u 0, z, e, z, z, .Ready, u 2, ⟨v (List.replicate 4 (.K (v (List.replicate 4 k.K.ZERO)))), v (List.replicate 4 .None), v [],
    v (List.replicate 3 .None), v []⟩, none, v [], none, v [], v [], v [], v [], v [], v [], v [], v [], v [], w 0, none, none, none,
    ⟨.repeat 32#usize 0#u8⟩⟩, twoClaims,
    ⟨fun _ => .k (List.replicate 4 0), fun _ => .none, fun _ => .none, fun _ => .none, []⟩, rfl,
    ⟨.inl rfl, V, he, me, nofun⟩, ok, rfl, slot, due,
    ⟨⟨rfl, fun i hi => ?_⟩, ⟨rfl, fun i hi => ?_⟩, ⟨rfl, fun i hi => by simp [v] at hi⟩, ⟨rfl, fun i hi => ?_⟩, .nil, nofun⟩, fun _ _ => ⟨nofun, nofun⟩⟩
  · have hi : i < 4 := hi
    interval_cases i <;> exact ⟨rfl, rfl, by simp [elsK, v]⟩
  · have hi : i < 4 := hi
    interval_cases i <;> trivial
  · have hi : i < 3 := hi
    interval_cases i <;> trivial

end Refine.SeedEngine.Batch.Witness
