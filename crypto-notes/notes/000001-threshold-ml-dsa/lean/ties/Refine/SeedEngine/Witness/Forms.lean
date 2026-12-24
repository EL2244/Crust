import Refine.SeedEngine.Witness.Wide
/-! # The builder accepts sources in two forms and a bundle modulo 2^n -/
noncomputable section
namespace Refine.SeedEngine.Batch.Build.Wide.Forms
open Aeneas Aeneas.Std Rust seed_engine
open seed_engine.program hiding Ring Unit
set_option linter.unusedSimpArgs false
def terms2 : keys.Terms := ⟨4#usize, 1#usize, Array.repeat 64#usize 0#u8, .Keccak, 2#usize⟩
def parties2 : Parties := ⟨15#u32, 0#u32, 7#u32, 3#u32, false⟩
theorem valid2 : Valid terms2 := by unfold Valid; simp [terms2]
def a0 := new terms2 parties2
def a1 := Call.next a0 (.sourceUp (word 1))
def a2 := Call.next a1 (.sourceDown (word 1))
def a3 := Call.next a2 (.sourceSmall (word 1))
def a4 := Call.next a3 (.keep (square 0) 15#u32 (word 0))
theorem cards : card 3#u32 = 2 ∧ card 15#u32 = 4 ∧ card 7#u32 = 3 := by decide
def g0 : {x : Program // a0 = x} := ⟨_, by conv_lhs => simp [a0, new, terms2, parties2, Within, cards]⟩
def g1 : {x : Program // a1 = x} := ⟨_, by
  conv_lhs =>
    rw [a1, g0.2]
    simp (disch := first | decide | norm_num) [g0, Call.next, sourceUp, second, wire, node, zRing, drawnAs, addNode, need, snoc, slotOf, knows, Admits, room, vec_val, word_val, zero_word, word_inj, List.range_succ, List.filter_cons]⟩
def g2 : {x : Program // a2 = x} := ⟨_, by
  conv_lhs =>
    rw [a2, g1.2]
    simp (disch := first | decide | norm_num) [g1, Call.next, sourceDown, second, wire, node, zRing, drawnAs, addNode, need, snoc, slotOf, knows, Admits, room, vec_val, word_val, zero_word, word_inj, List.range_succ, List.filter_cons]⟩
def g3 : {x : Program // a3 = x} := ⟨_, by
  conv_lhs =>
    rw [a3, g2.2]
    simp (disch := first | decide | norm_num) [g2, Call.next, sourceSmall, apartAs, second, wire, node, zRing, drawnAs, addNode, need, snoc, slotOf, knows, Admits, room, vec_val, word_val, zero_word, word_inj, List.range_succ, List.filter_cons, then_eq, pure_eq, map_eq, List.mapM_cons]⟩
def g4 : {x : Program // a4 = x} := ⟨_, by
  conv_lhs =>
    rw [a4, g3.2]
    simp (disch := first | decide | norm_num) [g3, Call.next, drawn, drawnAs, addNode, need, snoc, unitOf, slotOf, knows, Admits, Inner, room, vec_val, word_val,
    zero_word, word_inj, List.range_succ, List.filter_cons, keep, masked, sends, bare, head, formWires, reads, starWires, readyOf, most, node, addShown, newNode, addStep, Build.enrolled, addLine, Sendable,
    Shaped, Panel, Starred, StarOk, IsWire, Here, wire, Binary, Within, square, cards, then_eq, pure_eq, map_eq]⟩
theorem b4 : Built a4 1000 := by
  have b0 : Built a0 0 := .new terms2 parties2 0 valid2 (.inr rfl) (by norm_num)
  have b1 : Built a1 100 := b0.call _ trivial (by simp (disch := first | decide | norm_num) [Call.cost, word_val]) (by norm_num)
  have b2 : Built a2 200 := b1.call _ trivial (by simp (disch := first | decide | norm_num) [Call.cost, word_val]) (by norm_num)
  have b3 : Built a3 400 := b2.call _ trivial (by simp (disch := first | decide | norm_num) [Call.cost, word_val]) (by norm_num)
  refine b3.call _ ?_ ?_ (by norm_num) <;> rw [g3.2] <;>
    simp (disch := first | decide | norm_num) [g3, Call.Ok, Call.cost, Named, Has, head, formWires, reads, starWires, node, vec_val, word_val, room, square]
theorem passes4 : (finish a4).isSome ∧ (∃ s ∈ a4.plan.steps.val, s.packed.isSome ∧ ∃ n, s.ring = .Z n) ∧
    (∃ G ∈ a4.plan.regions.val, G.unit = .Small) ∧ (∃ G ∈ a4.plan.regions.val, G.unit = .Up) ∧ ∃ G ∈ a4.plan.regions.val, G.unit = .Down := by
  refine ⟨finish_passes b4 ?_ ?_ ?_ ?_ ?_ (fun w hw => ?_) ?_ (.inr ?_) ?_, ?_⟩ <;> rw [g4.2] at * <;>
    try simp (disch := first | decide | norm_num) [g4, vec_val, word_val, ServeOnce, node]
  have : w < 10 := by simpa (disch := first | decide | norm_num) [g4, vec_val] using hw
  interval_cases w <;> simp (disch := first | decide | norm_num) [word_val]
/-- finish accepts a program with the three sources in two forms and a packed place modulo 2^n. -/
theorem accepted : ∃ c n, Built c n ∧ (finish c).isSome ∧ (∃ s ∈ c.plan.steps.val, s.packed.isSome ∧ ∃ n, s.ring = .Z n) ∧
    (∃ G ∈ c.plan.regions.val, G.unit = .Small) ∧ (∃ G ∈ c.plan.regions.val, G.unit = .Up) ∧ ∃ G ∈ c.plan.regions.val, G.unit = .Down :=
  ⟨a4, 1000, b4, passes4⟩
end Refine.SeedEngine.Batch.Build.Wide.Forms
