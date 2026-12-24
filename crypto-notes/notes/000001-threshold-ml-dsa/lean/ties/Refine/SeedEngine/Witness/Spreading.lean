import Refine.SeedEngine.Witness.Spreading.Calls
import Refine.SeedEngine.Proof.Program.Spread.Steps
import Refine.SeedEngine.Statement.Spreads
/-! # finish accepts the program on a covering -/
noncomputable section
namespace Refine.SeedEngine.Batch.Build.Wide.Spreading
open Aeneas Aeneas.Std seed_engine Classical
open Rust hiding vec
open seed_engine.program hiding Ring Unit
open Spread (inParts onCovering opening' claimed inSlot slotAt blocks counts groupsOf singlesOf productsOf starsOf linesOf cutRounds cutRound picked
  MayHide lightest arc fitSlots fitCovering Taken)
set_option linter.unusedSimpArgs false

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
theorem cut (R) : ∃ V, cutRounds { t2.1 with plan.regions := R } = { t2.1 with plan.regions := R, plan.steps := V } ∧ ∃ s ∈ V.val, s.unseen.val ≠ 0 := by
  have h : t2.1.hides = true ∧ t2.1.plan.weighed.val = 1 ∧ t2.1.plan.terms.f.val = 1 ∧ t2.1.plan.steps.val.length = 8 ∧
      t2.1.plan.parties.preparers.val = 15 := by simp (disch := first | decide | norm_num) [t2, word_val, vec_val]
  have p : picked { t2.1.plan with regions := R } 1 4 = ([65, 65, 65, 65], [(1, 0), (2, 1), (3, 2), (4, 3)]) := by
    have a : places { t2.1.plan with regions := R } 1 = [0, 1, 2, 3, 4] := by simp (disch := first | decide | norm_num) [places, t2, vec_val, word_val, nats]
    have b : ¬ MayHide { t2.1.plan with regions := R } 0 := by simp (disch := first | decide | norm_num) [MayHide, step, t2, vec_val]
    have c (i) (hi : i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4) : MayHide { t2.1.plan with regions := R } i ∧ size (step { t2.1.plan with regions := R } i) = 65 := by
      rcases hi with rfl | rfl | rfl | rfl <;> simp (disch := first | decide | norm_num) [MayHide, step, node, size, ringBytes, t2, vec_val, word_val]
    simp only [picked, a, List.foldl_cons, List.foldl_nil, if_neg b, c 1 (by simp), c 2 (by simp), c 3 (by simp), c 4 (by simp), if_true]
    decide
  simp only [cutRounds, h, if_true, List.range'_one, List.foldl_cons, List.foldl_nil, cutRound, preparers, l15, List.length_cons, List.length_nil,
    Nat.reduceAdd, Nat.div_one, p]
  rw [if_pos (by decide)]
  refine ⟨_, rfl, ?_⟩
  rw [vec_val (by simp [h])]
  refine ⟨_, List.mem_set (by simp [h]) _, ?_⟩
  show (set _).val ≠ 0
  rw [set_val (by decide)]; decide
theorem met : Spread.Met := by
  obtain ⟨V, e, v⟩ := cut (settle t1.1).plan.regions
  replace e : Spread.closed y8.1 = fitCovering { t2.1 with plan.regions := (settle t1.1).plan.regions, plan.steps := V } := by
    rw [Spread.closed, weighs.trans t0.2, Spread.checked, levels.1, levels.2, spreads.trans t1.2, rest, rest, rest, rest, ← e,
      ← settles.trans t2.2] <;> simp
  have all : ∀ G ∈ (settle t1.1).plan.regions.val, G.family = .All := fun G hG => by
    replace hG : G ∈ placed t1.1.plan.regions.val := mem_vec hG
    have : ∀ H ∈ t1.1.plan.regions.val, H.family = .All := by simp (disch := first | decide | norm_num) [t1, vec_val]
    obtain ⟨i, hi, rfl⟩ := mem_get hG
    rw [(placed_all _).1] at hi
    exact (congrArg Region.family ((placed_all _).2.2 i hi).1).trans (this _ (get_mem hi) :)
  generalize (settle t1.1).plan.regions = R at e all
  refine ⟨y8.1, _, { t2.1.plan with regions := R, steps := V }, y8.2 ▸ built, ?_, by simp [t2], by simp [t2], v, by simp (disch := first | decide | norm_num) [t2, vec_val]⟩
  rw [Spread.finish, e, if_pos]
  · rfl
  · refine ⟨?_, ?_, ?_, ?_, .inl ?_⟩
    · simp (disch := first | decide | norm_num) [y8, fitSlots, need]
    · simp [y8]
    · exact (need_refused ..).2 ⟨by simp [t2], fun _ => ⟨all, by simp (disch := first | decide | norm_num) [t2, Spread.Taken, vec_val]⟩⟩
    · simp (disch := first | decide | norm_num) [y8, ServeOnce, vec_val, word_val, node, reads, formWires, starWires, word_inj, List.filter_cons]
    · simp (disch := first | decide | norm_num) [y8, PlainRing, vec_val]

end Refine.SeedEngine.Batch.Build.Wide.Spreading
