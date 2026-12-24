import MoulinProg.Refine
import MoulinProg.Ship
import Moulin.JReal
/-! The printed texts act as the specification under Keccak. -/
namespace Threshold.MoulinProg
open Threshold.Lang Threshold.Moulin Threshold.Moulin.Spec Threshold.JCode Threshold.JPf

/-- A call that does not fault under Keccak has the same events in the trees of the C text and of the Rust text. -/
theorem printed_marks (O : Oracle) (e : Moulin.Entry) (ins : List Bytes) (hi : ∀ b ∈ ins, b.length < 2 ^ 64 ∧ AllBelow 256 b)
    (hn : Ev.fault ∉ marks keccakOracle (JCode.entry e) ins) :
    C.events O (JCode.entry e).link ins = marks keccakOracle (JCode.entry e) ins ∧
      Rust.events O (JCode.entry e).link ins = marks keccakOracle (JCode.entry e) ins := by
  have m := link_marks O _ (linkable e) ins
  have mem : (JCode.entry e).link ∈ JCode.shipped := shipped ▸ List.mem_append_left _ (List.mem_map.2 ⟨e, by cases e <;> decide, rfl⟩)
  have n : Ev.fault ∉ trace O (JCode.entry e).link ins := fun h => hn (m ▸ List.mem_filter.mpr ⟨h, rfl⟩)
  exact ⟨(printed O _ mem _ hi n).trans m, (printed_rust O _ mem _ hi n).trans m⟩
end Threshold.MoulinProg
