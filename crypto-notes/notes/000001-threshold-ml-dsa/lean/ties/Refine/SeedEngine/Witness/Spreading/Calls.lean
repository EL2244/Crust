import Refine.SeedEngine.Witness.Large
import Refine.SeedEngine.Statement.Spread
/-! # A program on a covering, with parts and with a check that folds on two slots

Four holders keep a square in K in slot 0, and four vectors of 520 bits in slot 1. -/
noncomputable section
namespace Refine.SeedEngine.Batch.Build.Wide.Spreading
open Aeneas Aeneas.Std seed_engine Classical
open Rust hiding vec
open seed_engine.program hiding Ring Unit
open Spread (inParts onCovering opening' claimed inSlot slotAt blocks counts groupsOf singlesOf productsOf starsOf linesOf cutRounds cutRound picked
  MayHide lightest arc fitSlots fitCovering Taken)
set_option linter.unusedSimpArgs false

def a0 := inParts (onCovering (new terms2 ⟨15#u32, 0#u32, 7#u32, 3#u32, true⟩))
def a1 := Call.next a0 (.source .All .K (word 1))
def a2 := Call.next a1 (.keep (square 0) 7#u32 (word 0))
def a3 := Call.next a2 (.turnTo (word 1))
def a4 := Call.next a3 (.source .All .Bit (word 520))
def a5 := Call.next a4 (.keep (lin 3) 15#u32 (word 0))
def a6 := Call.next a5 (.keep (lin 3) 15#u32 (word 0))
def a7 := Call.next a6 (.keep (lin 3) 15#u32 (word 0))
def a8 := Call.next a7 (.keep (lin 3) 15#u32 (word 0))
theorem l15 : listed 15 = [0, 1, 2, 3] := by decide
def y0 : {x : Program // a0 = x} := ⟨_, by conv_lhs => simp [a0, inParts, onCovering, Build.need, new, terms2, Within, cards]⟩
def y1 : {x : Program // a1 = x} := ⟨_, by
  conv_lhs =>
    rw [a1, y0.2]
    simp (disch := first | decide | norm_num) [y0, Call.next, source, drawn, drawnAs, addNode, Build.need, snoc, unitOf, slotOf, knows, Admits, Build.Inner, room, vec_val, word_val, zero_word, word_inj, List.range_succ, List.filter_cons, keep, Build.masked, sends, bare, head, formWires, reads, starWires, readyOf, most, node, addShown, newNode, addStep, Build.enrolled, addLine, Build.Sendable, Build.Shaped, Panel, Starred, StarOk, IsWire, Here, wire, Binary, Within, square, lin, cards, then_eq, pure_eq, map_eq, turnTo]⟩
def y2 : {x : Program // a2 = x} := ⟨_, by
  conv_lhs =>
    rw [a2, y1.2]
    simp (disch := first | decide | norm_num) [y1, Call.next, source, drawn, drawnAs, addNode, Build.need, snoc, unitOf, slotOf, knows, Admits, Build.Inner, room, vec_val, word_val, zero_word, word_inj, List.range_succ, List.filter_cons, keep, Build.masked, sends, bare, head, formWires, reads, starWires, readyOf, most, node, addShown, newNode, addStep, Build.enrolled, addLine, Build.Sendable, Build.Shaped, Panel, Starred, StarOk, IsWire, Here, wire, Binary, Within, square, lin, cards, then_eq, pure_eq, map_eq, turnTo]⟩
def y3 : {x : Program // a3 = x} := ⟨_, by
  conv_lhs =>
    rw [a3, y2.2]
    simp (disch := first | decide | norm_num) [y2, Call.next, source, drawn, drawnAs, addNode, Build.need, snoc, unitOf, slotOf, knows, Admits, Build.Inner, room, vec_val, word_val, zero_word, word_inj, List.range_succ, List.filter_cons, keep, Build.masked, sends, bare, head, formWires, reads, starWires, readyOf, most, node, addShown, newNode, addStep, Build.enrolled, addLine, Build.Sendable, Build.Shaped, Panel, Starred, StarOk, IsWire, Here, wire, Binary, Within, square, lin, cards, then_eq, pure_eq, map_eq, turnTo]⟩
def y4 : {x : Program // a4 = x} := ⟨_, by
  conv_lhs =>
    rw [a4, y3.2]
    simp (disch := first | decide | norm_num) [y3, Call.next, source, drawn, drawnAs, addNode, Build.need, snoc, unitOf, slotOf, knows, Admits, Build.Inner, room, vec_val, word_val, zero_word, word_inj, List.range_succ, List.filter_cons, keep, Build.masked, sends, bare, head, formWires, reads, starWires, readyOf, most, node, addShown, newNode, addStep, Build.enrolled, addLine, Build.Sendable, Build.Shaped, Panel, Starred, StarOk, IsWire, Here, wire, Binary, Within, square, lin, cards, then_eq, pure_eq, map_eq, turnTo]⟩
def y5 : {x : Program // a5 = x} := ⟨_, by
  conv_lhs =>
    rw [a5, y4.2]
    simp (disch := first | decide | norm_num) [y4, Call.next, source, drawn, drawnAs, addNode, Build.need, snoc, unitOf, slotOf, knows, Admits, Build.Inner, room, vec_val, word_val, zero_word, word_inj, List.range_succ, List.filter_cons, keep, Build.masked, sends, bare, head, formWires, reads, starWires, readyOf, most, node, addShown, newNode, addStep, Build.enrolled, addLine, Build.Sendable, Build.Shaped, Panel, Starred, StarOk, IsWire, Here, wire, Binary, Within, square, lin, cards, then_eq, pure_eq, map_eq, turnTo]⟩
def y6 : {x : Program // a6 = x} := ⟨_, by
  conv_lhs =>
    rw [a6, y5.2]
    simp (disch := first | decide | norm_num) [y5, Call.next, source, drawn, drawnAs, addNode, Build.need, snoc, unitOf, slotOf, knows, Admits, Build.Inner, room, vec_val, word_val, zero_word, word_inj, List.range_succ, List.filter_cons, keep, Build.masked, sends, bare, head, formWires, reads, starWires, readyOf, most, node, addShown, newNode, addStep, Build.enrolled, addLine, Build.Sendable, Build.Shaped, Panel, Starred, StarOk, IsWire, Here, wire, Binary, Within, square, lin, cards, then_eq, pure_eq, map_eq, turnTo]⟩
def y7 : {x : Program // a7 = x} := ⟨_, by
  conv_lhs =>
    rw [a7, y6.2]
    simp (disch := first | decide | norm_num) [y6, Call.next, source, drawn, drawnAs, addNode, Build.need, snoc, unitOf, slotOf, knows, Admits, Build.Inner, room, vec_val, word_val, zero_word, word_inj, List.range_succ, List.filter_cons, keep, Build.masked, sends, bare, head, formWires, reads, starWires, readyOf, most, node, addShown, newNode, addStep, Build.enrolled, addLine, Build.Sendable, Build.Shaped, Panel, Starred, StarOk, IsWire, Here, wire, Binary, Within, square, lin, cards, then_eq, pure_eq, map_eq, turnTo]⟩
def y8 : {x : Program // a8 = x} := ⟨_, by
  conv_lhs =>
    rw [a8, y7.2]
    simp (disch := first | decide | norm_num) [y7, Call.next, source, drawn, drawnAs, addNode, Build.need, snoc, unitOf, slotOf, knows, Admits, Build.Inner, room, vec_val, word_val, zero_word, word_inj, List.range_succ, List.filter_cons, keep, Build.masked, sends, bare, head, formWires, reads, starWires, readyOf, most, node, addShown, newNode, addStep, Build.enrolled, addLine, Build.Sendable, Build.Shaped, Panel, Starred, StarOk, IsWire, Here, wire, Binary, Within, square, lin, cards, then_eq, pure_eq, map_eq, turnTo]⟩
theorem built : Spread.Built a8 9000 := by
  have b0 : Spread.Built a0 0 := (Spread.Built.new terms2 _ 0 valid2 (by norm_num)).onCovering.inParts
  have b1 : Spread.Built a1 100 := b0.call _ (.inl (.inr (.inr (.inl rfl)))) (by simp (disch := first | decide | norm_num) [Call.cost, word_val, room]) (by norm_num)
  have b2 : Spread.Built a2 200 := by
    refine b1.call _ ?_ ?_ (by norm_num) <;> rw [y1.2] <;>
      simp (disch := first | decide | norm_num) [y1, Call.Ok, Call.cost, Named, Has, head, formWires, reads, starWires, node, vec_val, word_val, room, square, lin]
  have b3 : Spread.Built a3 300 := b2.call _ (by rw [y2.2]; simp (disch := first | decide | norm_num) [y2, Call.Ok, word_val]) (by simp [Call.cost]) (by norm_num)
  have b4 : Spread.Built a4 900 := b3.call _ (.inl (.inl rfl)) (by simp (disch := first | decide | norm_num) [Call.cost, word_val, room]) (by norm_num)
  have b5 : Spread.Built a5 2900 := by
    refine b4.call _ ?_ ?_ (by norm_num) <;> rw [y4.2] <;>
      simp (disch := first | decide | norm_num) [y4, Call.Ok, Call.cost, Named, Has, head, formWires, reads, starWires, node, vec_val, word_val, room, square, lin]
  have b6 : Spread.Built a6 4900 := by
    refine b5.call _ ?_ ?_ (by norm_num) <;> rw [y5.2] <;>
      simp (disch := first | decide | norm_num) [y5, Call.Ok, Call.cost, Named, Has, head, formWires, reads, starWires, node, vec_val, word_val, room, square, lin]
  have b7 : Spread.Built a7 6900 := by
    refine b6.call _ ?_ ?_ (by norm_num) <;> rw [y6.2] <;>
      simp (disch := first | decide | norm_num) [y6, Call.Ok, Call.cost, Named, Has, head, formWires, reads, starWires, node, vec_val, word_val, room, square, lin]
  have b8 : Spread.Built a8 9000 := by
    refine b7.call _ ?_ ?_ (by norm_num) <;> rw [y7.2] <;>
      simp (disch := first | decide | norm_num) [y7, Call.Ok, Call.cost, Named, Has, head, formWires, reads, starWires, node, vec_val, word_val, room, square, lin]
  exact b8

end Refine.SeedEngine.Batch.Build.Wide.Spreading
