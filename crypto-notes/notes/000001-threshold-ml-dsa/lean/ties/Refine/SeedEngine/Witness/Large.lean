import Refine.SeedEngine.Witness.Wide
/-! # Programs modulo the large prime -/
noncomputable section
namespace Refine.SeedEngine.Batch.Build.Wide
open Aeneas Aeneas.Std Rust seed_engine
open seed_engine.program hiding Ring Unit
set_option linter.unusedSimpArgs false

def m1 := [wireOf .Large 256 0 (.Drawn (word 0) (word 0))]
def g1 := made m1 [] [] [] [area .Source .Large 256]
def g2 := made (m1 ++ [wireOf .Large 256 0 (.Drawn (word 1) (word 0)), wireOf .Large 256 1 .Shown]) [kept .Large 256 star 1 2 0 false]
  [⟨.Large, word 256, word 1, false⟩] [row .Large 256 star 2] [area .Source .Large 256, area .Mask .Large 256]
attribute [local simp] m1 g1 g2
theorem g1_eq : Call.next (made [] [] [] [] []) (.source .All .Large (word 256)) = g1 := by
  simp (disch := first | decide | norm_num) [Call.next, source, drawn, drawnAs, addNode, need, snoc, made, new, unitOf, slotOf, knows, Admits, Inner, room, vec_val, word_val,
    zero_word, wireOf, area, word_inj, List.range_succ, List.filter_cons]
theorem g2_eq : Call.next g1 (.keep star 7#u32 (word 0)) = g2 := by
  simp (disch := first | decide | norm_num) [Call.next, source, drawn, drawnAs, addNode, need, snoc, made, new, unitOf, slotOf, knows, Admits, Inner, room, vec_val, word_val,
    zero_word, wireOf, area, word_inj, List.range_succ, List.filter_cons, keep, masked, sends, bare, head, formWires, reads, starWires, readyOf, most, node, addShown,
    newNode, addStep, Build.enrolled, addLine, Sendable, Shaped, Panel, Starred, StarOk, IsWire, Here, wire, Binary, Within, star, kept, row, terms, parties, seven,
    then_eq, pure_eq, map_eq]
theorem large_built : Built g2 3000 := by
  have b0 : Built (made [] [] [] [] []) 0 := by rw [← start]; exact .new terms parties 0 valid (.inl rfl) (by norm_num)
  have b1 : Built g1 1000 := g1_eq ▸ b0.call _ (.inr (.inr (.inr (.inr (.inl rfl))))) (by simp (disch := first | decide | norm_num) [Call.cost, word_val, room]) (by norm_num)
  exact g2_eq ▸ b1.call _ (by simp (disch := first | decide | norm_num) [Call.Ok, Call.cost, Named, Has, head, formWires, reads, starWires, node, made, vec_val, word_val, wireOf, room, star])
    (by simp (disch := first | decide | norm_num) [Call.Ok, Call.cost, Named, Has, head, formWires, reads, starWires, node, made, vec_val, word_val, wireOf, room, star]) (by norm_num)
theorem large_passes : ∃ c n, Built c n ∧ (finish c).isSome ∧ c.plan.parties.folds ∧
    ∃ L ∈ c.plan.lines.val, L.ring = .Large ∧ L.form.star.isSome := by
  refine ⟨g2, _, large_built, finish_passes large_built rfl vec_nil vec_nil ?_ ?_ (fun w hw => ?_) ?_ (.inr ⟨?_, (fun _ a => by cases (vec_nil ▸ a : _ ∈ [])), .inl rfl⟩) fun _ _ _ _ => nofun, rfl,
    row .Large 256 star 2, by simp (disch := first | decide | norm_num) [made, vec_val], rfl, rfl⟩
  · simp (disch := first | decide | norm_num) [made, vec_val]
  · simp (disch := first | decide | norm_num) [made, vec_val, word_val, kept, bare]
  · have : w < 3 := by simpa (disch := first | decide | norm_num) [made, vec_val] using hw
    interval_cases w <;> simp (disch := first | decide | norm_num) [made, vec_val, word_val, node, wireOf]
  · simp (disch := first | decide | norm_num) [ServeOnce, made, vec_val, word_val, node, kept, wireOf]
  · simp (disch := first | decide | norm_num) [made, vec_val, wireOf]

/-! ## Two slots -/
def terms2 : keys.Terms := ⟨4#usize, 1#usize, Array.repeat 64#usize 0#u8, .Keccak, 2#usize⟩
def parties2 : Parties := ⟨15#u32, 0#u32, 7#u32, 3#u32, false⟩
theorem valid2 : Valid terms2 := by unfold Valid; simp [terms2]
def lin (a : ℕ) : Form := ⟨vec [], some (word a), none⟩
def a0 := new terms2 parties2
def a1 := Call.next a0 (.turnTo (word 1))
def a2 := Call.next a1 (.given .Large (word 128) (word 0) 0#u32)
def a3 := Call.next a2 (.open (lin 0) 3#u32 (word 0))
def a4 := Call.next a3 (.keep (square 0) 15#u32 (word 0))
theorem cards : card 3#u32 = 2 ∧ card 15#u32 = 4 ∧ card 7#u32 = 3 := by decide
def y0 : {x : Program // a0 = x} := ⟨_, by conv_lhs => simp [a0, new, terms2, parties2, Within, cards]⟩
def y1 : {x : Program // a1 = x} := ⟨_, by
  conv_lhs =>
    rw [a1, y0.2]
    simp (disch := first | decide | norm_num) [y0, Call.next, turnTo]⟩
def y2 : {x : Program // a2 = x} := ⟨_, by
  conv_lhs =>
    rw [a2, y1.2]
    simp (disch := first | decide | norm_num) [y1, Call.next, given, newNode, Inner, wire, node, addNode, need, snoc, slotOf, vec_val, word_val, zero_word, word_inj]⟩
def y3 : {x : Program // a3 = x} := ⟨_, by
  conv_lhs =>
    rw [a3, y2.2]
    simp (disch := first | decide | norm_num) [y2, Call.next, «open», opened, told, addNode, need, snoc, slotOf, Inner, vec_val, word_val,
    zero_word, word_inj, List.range_succ, List.filter_cons, sends, bare, head, formWires, reads, starWires, readyOf, most, node, addShown, newNode, addStep, Build.enrolled, addLine, Sendable,
    Shaped, Panel, Starred, StarOk, IsWire, Here, wire, Binary, Within, lin, cards, then_eq, pure_eq, map_eq]⟩
def y4 : {x : Program // a4 = x} := ⟨_, by
  conv_lhs =>
    rw [a4, y3.2]
    simp (disch := first | decide | norm_num) [y3, Call.next, drawn, drawnAs, addNode, need, snoc, unitOf, slotOf, knows, Admits, Inner, room, vec_val, word_val,
    zero_word, word_inj, List.range_succ, List.filter_cons, keep, masked, sends, bare, head, formWires, reads, starWires, readyOf, most, node, addShown, newNode, addStep, Build.enrolled, addLine, Sendable,
    Shaped, Panel, Starred, StarOk, IsWire, Here, wire, Binary, Within, square, cards, then_eq, pure_eq, map_eq]⟩
theorem b4 : Built a4 2000 := by
  have b0 : Built a0 0 := .new terms2 parties2 0 valid2 (.inr rfl) (by norm_num)
  have b1 : Built a1 100 := b0.call _ (by rw [y0.2]; simp (disch := first | decide | norm_num) [y0, Call.Ok, word_val]) (by simp (disch := first | decide | norm_num) [Call.cost, word_val]) (by norm_num)
  have b2 : Built a2 400 := b1.call _ (.inr (.inr (.inr (.inr (.inl rfl))))) (by simp (disch := first | decide | norm_num) [Call.cost, word_val]) (by norm_num)
  have b3 : Built a3 1000 := by
    refine b2.call _ ?_ ?_ (by norm_num) <;> rw [y2.2] <;>
      simp (disch := first | decide | norm_num) [y2, Call.Ok, Call.cost, Named, Has, head, formWires, reads, starWires, node, vec_val, word_val, room, lin]
  refine b3.call _ ?_ ?_ (by norm_num) <;> rw [y3.2] <;>
    simp (disch := first | decide | norm_num) [y3, Call.Ok, Call.cost, Named, Has, head, formWires, reads, starWires, node, vec_val, word_val, room, square]
theorem slots_pass : ∃ c n, Built c n ∧ (finish c).isSome ∧ c.plan.terms.slots.val = 2 ∧ (∃ x ∈ c.plan.nodes.val, x.ring = .Large ∧ x.op = .Given) ∧
    (∃ s ∈ c.plan.steps.val, s.ring = .Large ∧ s.kind = .Open) ∧ ∃ L ∈ c.plan.lines.val, L.ring = .Large ∧ L.form.products.val ≠ [] := by
  refine ⟨a4, _, b4, finish_passes b4 ?_ ?_ ?_ ?_ ?_ (fun w hw => ?_) ?_ (.inr ?_) ?_, ?_⟩ <;> rw [y4.2] at * <;>
    try simp (disch := first | decide | norm_num) [y4, vec_val, word_val, ServeOnce, node, square, lin]
  have : w < 3 := by simpa (disch := first | decide | norm_num) [y4, vec_val] using hw
  interval_cases w <;> simp (disch := first | decide | norm_num) [word_val]

end Refine.SeedEngine.Batch.Build.Wide
