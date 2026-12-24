import Refine.SeedEngine.Proof.Program.Closed
import Refine.SeedEngine.Witness.Large
/-! # A program on two slots, with packing on and off -/
noncomputable section
namespace Refine.SeedEngine.Batch.Build.Wide.Packing
open Aeneas Aeneas.Std Rust seed_engine
open seed_engine.program hiding Ring Unit
set_option linter.unusedSimpArgs false

def p1 (on : Bool) := Call.next (packing on a0) (.source .All .Bit (word 1))
def p2 (on : Bool) := Call.next (p1 on) (.keep (square 0) 15#u32 (word 0))
section
attribute [local simp] Call.next packing source drawn drawnAs addNode need snoc unitOf slotOf knows Admits Inner room vec_val word_val zero_word word_inj
  List.range_succ List.filter_cons keep masked sends bare head formWires reads starWires readyOf most node addShown newNode addStep enrolled addLine
  Sendable Shaped Panel Starred StarOk IsWire Here wire Binary Within square cards then_eq pure_eq map_eq
def z1 (on : Bool) : {x : Program // p1 on = x} := ⟨_, by conv_lhs => rw [p1, y0.2]; simp (disch := first | decide | norm_num) [y0]⟩
def z2 (on : Bool) : {x : Program // p2 on = x} := ⟨_, by conv_lhs => rw [p2, (z1 on).2]; simp (disch := first | decide | norm_num) [z1]⟩
end
theorem built (on : Bool) : Built (p2 on) 200 := by
  have b0 : Built (packing on a0) 0 := (Built.new terms2 parties2 0 valid2 (.inr rfl) (by norm_num)).pack on
  have b1 : Built (p1 on) 100 := b0.call _ (.inl (.inl rfl)) (by simp (disch := first | decide | norm_num) [Call.cost, word_val, room]) (by norm_num)
  refine b1.call _ ?_ ?_ (by norm_num) <;> rw [(z1 on).2] <;>
    simp (disch := first | decide | norm_num) [z1, Call.Ok, Call.cost, Named, Has, head, formWires, reads, starWires, node, vec_val, word_val, room, square]
theorem passes (on : Bool) : (finish (p2 on)).isSome := by
  refine finish_passes (built on) ?_ ?_ ?_ ?_ ?_ (fun w hw => ?_) ?_ (.inl ?_) ?_ <;> rw [(z2 on).2] at * <;>
    try simp (disch := first | decide | norm_num) [z2, vec_val, word_val, ServeOnce, node, square, PlainRing]
  have : w < 3 := by simpa (disch := first | decide | norm_num) [z2, vec_val] using hw
  interval_cases w <;> simp (disch := first | decide | norm_num) [word_val]
/-- finish accepts two programs on two slots whose first place keeps bits that all preparers send, packed in one and not in the other. In the
proof the place is a product, after pack turns packing on or off. -/
theorem accepted (on : Bool) : ∃ c n, Built c n ∧ ∃ P ∈ finish c, P.terms.slots.val = 2 ∧ 0 < P.steps.val.length ∧ let s := step P 0
    s.kind = .Kept ∧ s.ring = .Bit ∧ s.senders.val = preparers P ∧ s.packed.isSome = on := by
  obtain ⟨P, hP⟩ := Option.isSome_iff_exists.1 (passes on)
  obtain ⟨-, -, -, k, -⟩ := finish_ok (built on) hP
  have l : 0 < (p2 on).plan.steps.val.length := by rw [(z2 on).2]; simp (disch := first | decide | norm_num) [z2, vec_val]
  have e : step P 0 = (p2 on).plan.steps.val[0]! := prefix_get k.lists.2.1 l
  refine ⟨_, _, built on, P, hP, ?_, l.trans_le k.lists.2.1.length_le, ?_⟩
  · rw [k.fixed.1, (z2 on).2]; simp [z2]
  · rw [e, preparers, k.fixed.2.1, (z2 on).2]
    cases on <;> simp (disch := first | decide | norm_num) [z2, vec_val]

end Refine.SeedEngine.Batch.Build.Wide.Packing
