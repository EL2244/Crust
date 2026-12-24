import Refine.SeedEngineFirm.Witness.Plans.Run
import Refine.SeedEngineFirm.Witness.Plays.Join
/-! # A run among four holders

Round 1 keeps the dot of a given bit with itself, and a check covers its row. -/
noncomputable section
namespace Refine.SeedEngineFirm.Met.Run
open Aeneas Aeneas.Std seed_engine Classical
open Rust hiding vec
open Refine.SeedEngine Refine.SeedEngine.Batch
open seed_engine.program hiding Ring Unit members
open Build (word ruled vec snoc Makes card most wire one addNode addShown bare addStep addLine told head vec_val word_val opening)
open Full (mapM_cons' mapM_nil' lone)
open Met.Plans
attribute [local simp] vec_val word_val Build.need snoc addNode addShown addStep addLine bare Build.enrolled Build.told_eq Build.Within node wire most
  Full.drawn Full.drawnIn Full.addNodes Full.slotsOf Full.slotOf Full.unitOf Full.room Build.room Build.knows Build.Admits Full.masked Full.maskedIn
  l0 l3 l7 l15 c3 c7 c15 one_word word_inj mapM_cons' mapM_nil' Builder.onFirm List.range_succ four head formWires starWires lone Build.Panel
attribute [local simp] Builder.rings Full.rings Builder.linesOf Builder.bySlot Builder.inSlot Builder.groups Builder.singles Builder.eights
  Builder.standing Builder.stands Builder.Single Builder.fewest Builder.openRound Builder.commitRound Builder.counts Builder.taking Builder.Splits
  Full.lineWires Full.everyLine line shown step nats Build.Binary GapIn Full.levels Builder.blinds Full.apart PartIn GapPart tallies Build.upto List.filter_cons

def side : View := ⟨word 0, 0#isize, 0#isize, 1#isize⟩
def dot : Dot := ⟨side, side, 1#usize, 1#usize, 1#usize, 1#usize⟩
def r1 : Program := (Full.given .Bit 1#usize 0#usize 0#u32 (Builder.run four 15#u32)).2
def r2 : Program := (Builder.keepDot dot 15#u32 0#usize r1).2
def r3 : Program := (Builder.tally 1#usize 0#usize r2).2
theorem run15 : Builder.run four 15#u32 = empty 15#u32 15#u32 false true false 2 := by
  simp [Builder.run, Builder.among, Build.new, empty, four, c15]
attribute [local simp] Builder.spanned Builder.Spans Full.sent Full.Lies Full.Whole Full.settle Full.later
def R1 : {x : Program // r1 = x} := ⟨_, by conv_lhs => simp [r1, run15, empty, Full.given, -four]⟩
def R2 : {x : Program // r2 = x} := ⟨_, by
  conv_lhs => simp [r2, R1.2, R1, Builder.keepDot, Full.keepDot, Full.dotPlace, Full.lanes, Full.dotReady, Full.Dotted, Full.Sized, dot, side, Full.addRow]⟩
def R2' : {x : Program // Full.settle R2.1 = x} := ⟨_, by conv_lhs => simp [R2]⟩
theorem lines2 : Builder.uncovered R2'.1 1 = [0] := by simp [R2', Builder.uncovered, Full.uncovered]
def R3 : {x : Program // r3 = x} := ⟨_, by
  conv_lhs =>
    simp only [r3, R2.2, Builder.tally, R2'.2, show (1#usize).val = 1 from rfl, lines2]
    simp [R2', Builder.tallied, Builder.test, IsAudit]⟩
def R4 : {x : Program // Full.settle R3.1 = x} := ⟨_, by conv_lhs => simp [R3]⟩
def R5 : {x : Plan // { R4.1.plan with regions := (Full.place R4.1).plan.regions, rounds := Full.filed R4.1.plan (Builder.lastRound R4.1.plan) } = x} :=
  ⟨_, by conv_lhs => simp [R4, Full.place, Full.turned, Full.filed, Builder.lastRound, Full.lastRound, lastReveal, List.range']⟩
def N : Plan := R5.1
theorem grows : (Builder.grow r3).1 = some N := by
  refine (grow_of ((congrArg _ R3.2).trans R4.2) (by simp [R4]) (by simp [R4]) (by simp [R4]) ?_).trans (congrArg _ R5.2)
  simp [R4, Admitted, IsBare, WholeRing, Builder.lastRound, Full.lastRound, lastReveal]
attribute [local simp] Builder.Call.Ok Builder.Named Builder.Sided Builder.Has Full.Has Build.Has reads Builder.Call.cost Builder.Call.adds Full.Call.cost
  Build.Call.cost Full.dotCost
theorem may : Builder.May r3 (.old .grow) := by
  have b1 : Builder.Built r1 10 := (Builder.Built.run four 15#u32 0 valid (by norm_num)).call (.old (.first (.given .Bit 1#usize 0#usize 0#u32)))
    (.inl (.inl (.inl rfl))) (by simp) (by norm_num)
  have b2 : Builder.Built r2 200 := b1.call (.old (.keepDot dot 15#u32 0#usize)) (by rw [R1.2]; simp [R1, dot, side])
    (by rw [R1.2]; simp [R1, dot, side]) (by norm_num)
  have b3 : Builder.Built r3 600000 := b2.call (.tally 1#usize 0#usize) trivial (by simp) (by norm_num)
  exact ⟨_, b3, trivial, by rw [R3.2]; simp [R3, wordCount, deg, Check.upto, show degreeOf ⟨4#usize, 1#usize, _, .Keccak, 2#usize⟩ = 4 from deg4]⟩
theorem grew : Grew N := ⟨(Builder.grown_holds.1 _ may _ grows).1, _, may, grows⟩

/-! ## Fields -/
/-- The test and its tally, the place and its row, and a wire with one lane in slot 0. -/
def T : program.firm.Test := ⟨.K, vec [word 0], vec [], word 1, vec [], false, vec [], vec [], vec [some (word 3), none], vec []⟩
def tally : program.firm.Tallied := ⟨0#usize, vec [T], word 2, (word 1, word 2), (word 3, word 4), ruled 36⟩
def kept : Step := ⟨word 1, .Kept, .Bit, word 1, 15#u32, some (lone none), some (word 1), some (word 2), some (word 0), none, none, false, 0#usize,
  some dot, none, vec [], vec [], 0#u32, 0#usize⟩
def row : Line := ⟨.Bit, word 1, lone none, some (word 2), none, some 0#usize, ruled 0, some dot, vec [], 0#usize⟩
theorem firmN : FirmOk N := grew.1
theorem c1 : rounds N = 3 ∧ places N 1 = [0] ∧ places N 2 = [] ∧ places N 3 = [] ∧ givens N = [0] ∧ N.run = true ∧ N.terms = four ∧ N.seals = none ∧
    N.folds.val = [] ∧ deg N = 4 ∧ ¬ IsAudit N ∧ N.weighed.val = 0 ∧ ¬ IsBare N 0 ∧ N.nodes.val.length = 4 ∧ N.regions.val.length = 2 ∧
    N.steps.val = [kept] ∧ N.lines.val = [row] ∧ step N 0 = kept ∧ line N 0 = row ∧ preparers N = 15 := by
  simp [N, R5, rounds, places, givens, IsAudit, IsBare, kept, row, dot, side, preparers]
  exact deg4
theorem c2 : tallies N = [tally] ∧ tally.tests.val = [T] ∧ tally.«name».val = 0 ∧ tally.commit.val = 2 ∧ tally.regions = (word 1, word 2) ∧
    ∀ r, appended N r = 0 := by
  simp [N, R5, T, tally, appended]
theorem c3 : ringsOf N 0 = [.K] ∧ testAt N 0 0 = T ∧ (∀ r, commitIn N r = if r = 2 then some 0 else none) ∧
    ∀ r, revealIn N r = if r = 3 then some 0 else none := by
  have c (r) : commitIn N r = if r = 2 then some 0 else none := by
    simp only [commitIn, c2.1, List.length_singleton, List.range_one, List.filter_cons, List.getElem!_cons_zero, c2.2.2.2.1]
    split_ifs <;> simp_all
  refine ⟨by simp [ringsOf, c2, T, -tallies], by simp [testAt, c2, -tallies], c, fun r => ?_⟩
  simp only [revealIn, c]
  split_ifs <;> first | rfl | omega
theorem c4 : loads N 1 = [⟨.plain 0, .Bit, 15, 1, (0, 1), some 0, 1⟩] ∧ loads N 2 = [] ∧ loads N 3 = [] ∧ tails N 1 = (0, 0) ∧ tails N 2 = (64, 64) := by
  refine ⟨?_, ?_, ?_, by simp [tails, c3], by simp [tails, c3]⟩ <;> rw [loads, bundles_small _ _ (by simp [c1, kept, -step])] <;>
    simp [bundleOn, single, c1, kept, wordCount, Check.upto, List.flatMap_eq_nil_iff.2 fun _ _ => rfl, -step]
theorem c5 : (node N 0).op = .Given ∧ (node N 1).op = .Drawn (word 0) 0#usize ∧ (node N 2).op = .Shown ∧ (node N 3).op = .Drawn (word 1) 0#usize ∧
    (∀ w < 3, (node N w).ring = .Bit) ∧ (node N 3).ring = .K ∧ (∀ w < 4, (node N w).count.val = 1 ∧ (node N w).slot.val = 0) ∧
    (node N 0).ready.val = 0 ∧ (node N 1).ready.val = 0 ∧ (node N 2).ready.val = 1 ∧ (node N 3).ready.val = 0 ∧ (node N 0).known.val = 0 ∧ (region N 0).stream = .RunMask ∧ (region N 1).stream = .RunBlind ∧
    (region N 0).«name».1.val = 0 ∧ (region N 1).«name».1.val = 0 := by
  simp [N, R5, region, Nat.forall_lt_succ_right, Nat.le_one_iff_eq_zero_or_eq_one]
theorem far {w} (h : ¬ w < 4) : (node N w).op = .Drawn default default := by
  rw [show node N w = default from getElem!_neg _ _ (by rw [c1.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact h)]; rfl

end Refine.SeedEngineFirm.Met.Run
