import Refine.SeedEngine.Witness.Large
import Refine.SeedEngine.Statement.Spread
import Refine.SeedEngine.Proof.Program.Spread.Steps
import Refine.SeedEngine.Statement.Spreads
import Refine.SeedEngine.Statement.OnSlots
/-! # A lean program with guards that folds on two slots -/
noncomputable section
namespace Refine.SeedEngine.Batch.Build.Wide.LeanSlots
open Aeneas Aeneas.Std seed_engine Classical
open Rust hiding vec
open seed_engine.program hiding Ring Unit
open Spread (inParts onCovering opening' claimed inSlot slotAt blocks counts groupsOf singlesOf productsOf starsOf linesOf cutRounds cutRound picked
  MayHide lightest arc fitSlots fitCovering Taken)
set_option linter.unusedSimpArgs false

def a0 := Call.next (new terms2 ⟨15#u32, 0#u32, 7#u32, 3#u32, true⟩) (.guard 15#u32 true)
def a1 := Call.next a0 (.source .All .K (word 1))
def a2 := Call.next a1 (.keep (square 0) 7#u32 (word 0))
def a3 := Call.next a2 (.turnTo (word 1))
def a4 := Call.next a3 (.source .All .Bit (word 520))
def a5 := Call.next a4 (.keep (lin 3) 15#u32 (word 0))
def a6 := Call.next a5 (.keep (lin 3) 15#u32 (word 0))
def a7 := Call.next a6 (.keep (lin 3) 15#u32 (word 0))
def a8 := Call.next a7 (.keep (lin 3) 15#u32 (word 0))
theorem l15 : listed 15 = [0, 1, 2, 3] := by decide
def y0 : {x : Program // a0 = x} := ⟨_, by conv_lhs => simp [a0, Call.next, Build.guard, vec_val, Build.need, new, terms2, Within, cards]⟩
section
attribute [local simp] Call.next source drawn drawnAs addNode Build.need snoc unitOf slotOf knows Admits Build.Inner room vec_val word_val zero_word
  word_inj List.range_succ List.filter_cons keep Build.masked sends bare head formWires reads starWires readyOf most node addShown newNode addStep
  Build.enrolled addLine Build.Sendable Build.Shaped Panel Starred StarOk IsWire Here wire Binary Within square lin cards then_eq pure_eq map_eq
  turnTo
def y1 : {x : Program // a1 = x} := ⟨_, by conv_lhs => rw [a1, y0.2]; simp (disch := first | decide | norm_num) [y0]⟩
def y2 : {x : Program // a2 = x} := ⟨_, by conv_lhs => rw [a2, y1.2]; simp (disch := first | decide | norm_num) [y1]⟩
def y3 : {x : Program // a3 = x} := ⟨_, by conv_lhs => rw [a3, y2.2]; simp (disch := first | decide | norm_num) [y2]⟩
def y4 : {x : Program // a4 = x} := ⟨_, by conv_lhs => rw [a4, y3.2]; simp (disch := first | decide | norm_num) [y3]⟩
def y5 : {x : Program // a5 = x} := ⟨_, by conv_lhs => rw [a5, y4.2]; simp (disch := first | decide | norm_num) [y4]⟩
def y6 : {x : Program // a6 = x} := ⟨_, by conv_lhs => rw [a6, y5.2]; simp (disch := first | decide | norm_num) [y5]⟩
def y7 : {x : Program // a7 = x} := ⟨_, by conv_lhs => rw [a7, y6.2]; simp (disch := first | decide | norm_num) [y6]⟩
def y8 : {x : Program // a8 = x} := ⟨_, by conv_lhs => rw [a8, y7.2]; simp (disch := first | decide | norm_num) [y7]⟩
end
theorem built : Spread.Built a8 9000 := by
  have b0 : Spread.Built a0 1 := (Spread.Built.new terms2 _ 0 valid2 (by norm_num)).call _ trivial le_rfl (by norm_num)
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

/-! The stages of finish, each with its value. -/
theorem weighs : weigh (linked (opening y8.1)) = { opening y8.1 with plan.weighed := word 1 } := by
  have l : linked (opening y8.1) = opening y8.1 := if_neg (by simp [opening, y8])
  have w : weighedOf (opening y8.1) = 1 := by
    simp (disch := first | decide | norm_num) [weighedOf, opening, y8, vec_val, word_val, most, readyOf, reads, formWires, starWires, node, List.filter_cons]
  rw [l, weigh, w]
  refine Code.need_true _ fun L hL => ?_
  simp (disch := first | decide | norm_num) [opening, y8, vec_val] at hL
  rcases hL with rfl | rfl | rfl | rfl | rfl <;>
    simp (disch := first | decide | norm_num) [opening, y8, vec_val, word_val, Shaped, Starred, head, formWires, starWires, node, wire, Here, slotOf, Inner, Binary, zero_word, word_inj]
def t0 : {x : Program // { opening y8.1 with plan.weighed := word 1 } = x} := ⟨_, by
  conv_lhs => simp (disch := first | decide | norm_num) [opening, y8, vec_val, zero_word]⟩
theorem lines (r : Ring) : linesIn t0.1.plan r = if r = .K then [0] else if r = .Bit then [1, 2, 3, 4] else [] := by
  cases r <;> simp (disch := first | decide | norm_num) [t0, linesIn, line, vec_val, Binary, List.range_succ, List.filter_cons]
theorem count : counts t0.1.plan .Bit .K 256 = (0, 1) := by
  simp (disch := first | decide | norm_num) [t0, counts, inSlot, slotAt, groupsOf, singlesOf, productsOf, starsOf, linesOf, line, upto, most, Binary, vec_val, word_val, List.range_succ, List.filter_cons]
theorem none' {P : Plan} (l : P.lines = t0.1.plan.lines) (s : P.terms.slots.val = 2) {a b : Ring} (h : a ≠ .K ∧ b ≠ .K ∧ a ≠ .Bit ∧ b ≠ .Bit) (k m : ℕ) :
    linesIn P a = [] ∧ linesIn P b = [] ∧ blocks P a b k m = [] := by
  have e (r) : linesIn P r = linesIn t0.1.plan r := by unfold linesIn line; rw [l]
  have o (m r) (x : r = a ∨ r = b) : linesOf P (inSlot P (List.range P.lines.val.length) m) r = [] := by
    rw [Spread.linesOf_slot, show linesOf P _ r = linesIn P r from rfl, e, lines]
    rcases x with rfl | rfl <;> simp [h, inSlot]
  exact ⟨by simp [e, lines, h], by simp [e, lines, h], by simp [blocks, counts, s, groupsOf, singlesOf, productsOf, starsOf, o, most, List.range_succ]⟩
theorem first (l : ℕ) : blocks t0.1.plan .Bit .K 256 l = [2] ∧ ¬ Spread.Splits t0.1.plan .Bit .K 256 := by
  have : t0.1.plan.parties.folds = true := by simp [t0]
  simp [blocks, Spread.Splits, count, this, upto, cuts]
theorem levels : Spread.levelsOf t0.1 = 1 ∧ bitsOf t0.1 = 17#usize := by
  refine ⟨?_, by simp (disch := first | decide | norm_num) [t0, bitsOf, vec_val]⟩
  have z (a b k h) := (none' rfl (by simp [t0]) (a := a) (b := b) h k 0).2.2
  rw [Spread.levelsOf, (first 0).1, z, z, z, z] <;> simp
theorem spreads : Spread.check .Bit .K 256 1 t0.1 = Spread.spread .Bit .K [2] false 1 t0.1 := by
  simp only [Spread.check, (first _).1, decide_eq_false (first 0).2]
  exact if_pos ⟨nofun, 1, by simp [lines], by simp (disch := first | decide | norm_num) [t0, slotAt, line, vec_val, word_val]⟩
theorem both : claimed t0.1.plan .Bit .K = [0, 1] := by
  rw [claimed, lines, lines]
  simp (disch := first | decide | norm_num) [t0, inSlot, slotAt, line, vec_val, word_val, List.range_succ, List.filter_cons]
def t1 : {x : Program // Spread.spread .Bit .K [2] false 1 t0.1 = x} := ⟨_, by
  conv_lhs =>
    simp only [Spread.spread, both, lines]
    simp (disch := first | decide | norm_num) [t0, opening', inSlot, slotAt, line, level, apart, apartAs, told, allTargets, preparers, l15, List.mapM_cons, List.mapM_nil, List.zipIdx_cons, Call.next, source, drawn, drawnAs, addNode, need, snoc, unitOf, slotOf, knows, Admits, Inner, room, vec_val, word_val, zero_word, word_inj, List.range_succ, List.filter_cons, keep, masked, sends, bare, head, formWires, reads, starWires, readyOf, most, node, addShown, newNode, addStep, Build.enrolled, addLine, Sendable, Shaped, Panel, Starred, StarOk, IsWire, Here, wire, Binary, Within, square, lin, cards, then_eq, pure_eq, map_eq, turnTo]⟩
theorem rest (a b : Ring) (k : ℕ) (h : a ≠ .K ∧ b ≠ .K ∧ a ≠ .Bit ∧ b ≠ .Bit) : Spread.check a b k 1 t1.1 = t1.1 := by
  have z := none' (P := t1.1.plan) (by simp [t0, t1]) (by simp [t1]) h k
  have : t1.1.plan.ties.val = [] := by simp [t1]
  simp [Spread.check, checkWith, z, (z 0).1, (z 0).2.1, this, pure_eq]
theorem three : roundsOf t1.1 = 3 := by simp (disch := first | decide | norm_num) [t1, roundsOf, most, vec_val, word_val]
def u2 : Program := { t1.1 with plan.regions := vec [], plan.rounds := vec [vec ([0, 1, 2, 3, 4].map word), vec [word 5], vec [word 6, word 7]] }
theorem settles : { settle t1.1 with plan.regions := vec [] } = u2 := by
  have l : t1.1.plan.steps.val.length = 8 := by simp (disch := first | decide | norm_num) [t1, vec_val]
  have s : (List.range 8).map (fun p => (step t1.1.plan p).round.val) = [1, 1, 1, 1, 1, 2, 3, 3] := by
    simp (disch := first | decide | norm_num) [t1, step, vec_val, word_val, List.range_succ]
  have f : t1.1.plan.folds.val ≠ [] := by simp (disch := first | decide | norm_num) [t1, vec_val]
  simp only [List.range_succ, List.range_zero, List.map_append, List.map_cons, List.map_nil, List.nil_append, List.cons_append, List.cons.injEq] at s
  unfold settle u2
  rw [Code.need_true _ ⟨.inr (by rw [three]; norm_num), f⟩, three, l]
  simp [List.range'_succ, List.range_succ, List.filter_cons, s]
def t2 : {x : Program // u2 = x} := ⟨_, by conv_lhs => simp [u2, t1]⟩
theorem met : ∃ c n P, Spread.Built c n ∧ Spread.finish c = some P ∧ (∃ S ∈ P.seals, S.lean = true) ∧ P.covered = false ∧ (∀ s ∈ P.steps.val, s.unseen.val = 0) ∧
    (∀ x ∈ P.nodes.val, PlainRing x.ring) ∧ ∃ f ∈ P.folds.val, f.by_slot.val.length = 2 := by
  have cut (R) : cutRounds { t2.1 with plan.regions := R } = { t2.1 with plan.regions := R } := by
    have : t2.1.hides = false := by simp [t2]
    simp [cutRounds, this]
  have e : Spread.closed y8.1 = fitCovering { t2.1 with plan.regions := (settle t1.1).plan.regions } := by
    rw [Spread.closed, weighs.trans t0.2, Spread.checked, levels.1, levels.2, spreads.trans t1.2, rest, rest, rest, rest, ← cut,
      ← settles.trans t2.2] <;> simp
  generalize (settle t1.1).plan.regions = R at e
  refine ⟨y8.1, _, { t2.1.plan with regions := R }, y8.2 ▸ built, ?_, by simp [t2], by simp [t2],
    by simp (disch := first | decide | norm_num) [t2, vec_val], by simp (disch := first | decide | norm_num) [t2, vec_val, PlainRing],
    by simp (disch := first | decide | norm_num) [t2, vec_val]⟩
  rw [Spread.finish, e, if_pos]
  · rfl
  · refine ⟨?_, ?_, ?_, ?_, .inl ?_⟩
    · simp (disch := first | decide | norm_num) [y8, fitSlots, need]
    · simp [y8]
    · exact (need_refused ..).2 ⟨by simp [t2], fun c => by simp [t2] at c⟩
    · simp (disch := first | decide | norm_num) [y8, ServeOnce, vec_val, word_val, node, reads, formWires, starWires, word_inj, List.filter_cons]
    · simp (disch := first | decide | norm_num) [y8, PlainRing, vec_val]
/-- finish accepts a lean program with guards whose check has claims in two slots. Sealed keys pass the test on guards, and the plan meets
neither set of rules for parties. -/
theorem accepted : ∃ c n P, Spread.Built c n ∧ Spread.finish c = some P ∧ (∃ S ∈ P.seals, S.lean = true) ∧ (∃ f ∈ P.folds.val, f.by_slot.val.length = 2) ∧
    (∀ k : keys.Keys, k.«seal».isSome → GuardedAs P k) ∧ ¬ RunOk P ∧ ¬ OnSlots.Runnable P := by
  obtain ⟨c, n, P, b, e, ⟨S, hS, lean⟩, cv, un, pr, f, hf, l⟩ := met
  refine ⟨c, n, P, b, e, ⟨S, hS, lean⟩, ⟨f, hf, l⟩, fun k hk => ?_, fun h => ?_, fun h => ?_⟩
  · have hS : P.seals = some S := hS
    unfold GuardedAs
    rw [hS]
    exact ⟨hk, cv, un, fun _ x hx => .inl (pr x hx)⟩
  · have := (h.plain.whole.2.2.1 f hf).1
    simp [this] at l
  · have hS : P.seals = some S := hS
    simp [h.unguarded] at hS

end Refine.SeedEngine.Batch.Build.Wide.LeanSlots
