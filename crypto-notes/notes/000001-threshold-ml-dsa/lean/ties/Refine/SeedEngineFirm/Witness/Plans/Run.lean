import Refine.SeedEngineFirm.Witness.Plans.Levels
/-! # A run among three holders

Round 1 opens a given wire modulo q and one modulo p, and round 2 a dot. A check with a level covers these lines, and a bare place follows. -/
noncomputable section
namespace Refine.SeedEngineFirm.Met.Plans
open Aeneas Aeneas.Std seed_engine Classical
open Rust hiding vec
open Refine.SeedEngine Refine.SeedEngine.Batch
open seed_engine.program hiding Ring Unit
open Build (word ruled vec snoc Makes card most wire one addNode addShown bare addStep addLine told head vec_val word_val opening)
open Full (mapM_cons' mapM_nil' lone)
attribute [local simp] vec_val word_val Build.need snoc addNode addShown addStep addLine bare Build.enrolled Build.told_eq Build.Within node wire most
  Full.drawn Full.drawnIn Full.addNodes Full.slotsOf Full.slotOf Full.unitOf Full.room Build.room Build.knows Build.Admits Full.masked Full.maskedIn
  l0 l3 l7 l15 c3 c7 c15 one_word word_inj mapM_cons' mapM_nil' Builder.onFirm List.range_succ four head formWires starWires lone Build.Panel
attribute [local simp] Builder.rings Full.rings Builder.linesOf Builder.bySlot Builder.inSlot Builder.groups Builder.singles Builder.eights
  Builder.standing Builder.stands Builder.Single Builder.fewest Builder.openRound Builder.commitRound Builder.counts Builder.taking Builder.Splits
  Full.lineWires Full.everyLine line shown step nats Build.Binary GapIn Full.levels Builder.blinds Full.apart PartIn GapPart tallies Build.upto List.filter_cons

def side : View := ⟨word 1, 0#isize, 0#isize, 1#isize⟩
def dot : Dot := ⟨side, side, 1#usize, 1#usize, 1#usize, 1#usize⟩
def r1 : Program := (Full.given .Residue 1#usize 0#usize 0#u32 (Builder.run four 7#u32)).2
def r2 : Program := (Full.given .Short 1#usize 0#usize 0#u32 r1).2
def r3 : Program := (Builder.open (lone (some (word 0))) 7#u32 0#usize r2).2
def r4 : Program := (Builder.open (lone (some (word 1))) 7#u32 0#usize r3).2
def r5 : Program := (Builder.openDot dot none 7#u32 1#usize r4).2
def r6 : Program := (Builder.tally 2#usize 0#usize r5).2
def r7 : Program := (Builder.bareOpen (word 0) 7#u32 6#usize r6).2
attribute [local simp] Builder.open Builder.starred Builder.spanned Builder.Spans Full.open Full.opened Full.sends Full.sent Full.readyOf
  Full.Shaped Full.Here Full.Lies Full.Whole Build.Starred Build.Inner Full.settle Full.later
def R1 : {x : Program // r1 = x} := ⟨_, by conv_lhs => simp [r1, run7, empty, Full.given, -four]⟩
def R2 : {x : Program // r2 = x} := ⟨_, by conv_lhs => simp [r2, R1.2, R1, Full.given]⟩
def R3 : {x : Program // r3 = x} := ⟨_, by conv_lhs => simp [r3, R2.2, R2]⟩
def R4 : {x : Program // r4 = x} := ⟨_, by conv_lhs => simp [r4, R3.2, R3]⟩
def R5 : {x : Program // r5 = x} := ⟨_, by
  conv_lhs => simp [r5, R4.2, R4, Builder.openDot, Full.openDot, Full.dotPlace, Full.lanes, Full.dotReady, Full.Dotted, Full.Sized, dot, side, Full.addRow]⟩
theorem least_one (l : ℕ) : Full.least 1 l = [2] := by
  have k : max (Nat.clog 8 (1 + 1)) (min l (Nat.clog 2 (1 + 1))) = 1 := by
    rw [show Nat.clog 8 (1 + 1) = 1 by decide, show Nat.clog 2 (1 + 1) = 1 by decide]; omega
  have b : sInf {b : ℕ | 2 ≤ b ∧ 1 < b ^ 1} = 2 := IsLeast.csInf_eq ⟨by simp, fun _ h => h.1⟩
  simp only [Full.least, k, b]
  simp
def R5' : {x : Program // Full.settle R5.1 = x} := ⟨_, by conv_lhs => simp [R5]⟩
theorem lines5 : Builder.uncovered R5'.1 2 = [0, 1, 2] := by simp [R5', Builder.uncovered, Full.uncovered]
def R6 : {x : Program // r6 = x} := ⟨_, by
  conv_lhs =>
    simp only [r6, R5.2, Builder.tally, R5'.2, show (2#usize).val = 2 from rfl, lines5]
    simp [R5', Builder.tallied, Builder.test, cuts_one, least_one, Full.level, Builder.last, Slots.Multiplies, IsAudit]⟩
def R7 : {x : Program // r7 = x} := ⟨_, by conv_lhs => simp [r7, R6.2, R6, Builder.bareOpen]⟩
/-- grow on a program with no values modulo 2^n. -/
theorem grow_of {c c1 : Program} (h1 : Full.settle c = c1) (ok : c1.refused = false)
    (new : ∀ G ∈ c1.plan.regions.val.drop c1.growth.regions.val, G.stream ≠ .Source ∧ G.family = .All ∧ G.also.val = 0)
    (rings : ∀ x ∈ c1.plan.nodes.val, ∀ n, x.ring ≠ .Z n ∧ x.ring ≠ .L n)
    (rules : c1.plan.run ∧ c1.plan.ties.val = [] ∧ c1.plan.numbers.val = [] ∧
      (∀ x ∈ c1.plan.nodes.val.drop c1.growth.nodes.val, (∀ U, x.op ≠ .OfSet U) ∧ (x.op = .Given → x.known.val = 0) ∧ x.ready.val < 256) ∧
      (∀ p < c1.plan.steps.val.length, Admitted c1.plan p) ∧ Builder.lastRound c1.plan < 256) : (Builder.grow c).1 =
    some { c1.plan with regions := (Full.place c1).plan.regions, rounds := Full.filed c1.plan (Builder.lastRound c1.plan) } := by
  have w : Builder.widened (Full.place c1) = Full.place c1 := if_pos rings
  have r : (Builder.tested (Full.place c1)).refused = false := by
    have a : (Full.place c1).refused = false := by
      simp only [Full.place, Build.need, ok, Bool.false_or, Bool.not_eq_false', decide_eq_true_eq]
      exact new
    simp only [Builder.tested, Build.need, a, Bool.false_or, Bool.not_eq_false', decide_eq_true_eq]
    exact rules
  simp only [Builder.grow, h1, w, r]
  rfl
def R8 : {x : Program // Full.settle R7.1 = x} := ⟨_, by conv_lhs => simp [R7]⟩
def RR : alloc.vec.Vec Region := (Full.place R8.1).plan.regions
def R9 : {x : Plan // { R8.1.plan with regions := RR, rounds := Full.filed R8.1.plan (Builder.lastRound R8.1.plan) } = x} :=
  ⟨_, by conv_lhs => simp [R8, Full.filed, Builder.lastRound, Full.lastRound, lastReveal, List.range']⟩
theorem grows : (Builder.grow r7).1 = some R9.1 := by
  refine (grow_of ((congrArg _ R7.2).trans R8.2) (by simp [R8]) (by simp [R8]) (by simp [R8]) ?_).trans (congrArg _ R9.2)
  simp [R8, Admitted, IsBare, WholeRing, commitIn, Builder.lastRound, Full.lastRound, lastReveal, Nat.forall_lt_succ_right,
    Nat.le_one_iff_eq_zero_or_eq_one]
attribute [local simp] Builder.Call.Ok Builder.Named Builder.Sided Builder.Has Full.Has Build.Has reads Builder.Call.cost Builder.Call.adds Full.Call.cost
  Build.Call.cost Full.dotCost
theorem built4 : Builder.Built r4 100 := by
  have b1 : Builder.Built r1 10 := (Builder.Built.run four 7#u32 0 valid (by norm_num)).call (.old (.first (.given .Residue 1#usize 0#usize 0#u32)))
    (.inl (.inl (.inr (.inl rfl)))) (by simp) (by norm_num)
  have b2 : Builder.Built r2 20 := b1.call (.old (.first (.given .Short 1#usize 0#usize 0#u32))) (.inl (.inr (.inl rfl))) (by simp) (by norm_num)
  have b3 : Builder.Built r3 50 := b2.call (.old (.first (.open (lone (some (word 0))) 7#u32 0#usize)))
    (by rw [R2.2]; simp [R2]) (by rw [R2.2]; simp [R2]) (by norm_num)
  exact b3.call (.old (.first (.open (lone (some (word 1))) 7#u32 0#usize))) (by rw [R3.2]; simp [R3]) (by rw [R3.2]; simp [R3]) (by norm_num)
theorem may7 : Builder.May r7 (.old .grow) := by
  have b5 : Builder.Built r5 200 := built4.call (.old (.openDot dot none 7#u32 1#usize)) (by rw [R4.2]; simp [R4, dot, side])
    (by rw [R4.2]; simp [R4, dot, side]) (by norm_num)
  have b6 : Builder.Built r6 600000 := b5.call (.tally 2#usize 0#usize) trivial (by simp) (by norm_num)
  have b7 : Builder.Built r7 600100 := b6.call (.bare (word 0) 7#u32 6#usize) (by rw [R6.2]; simp [R6]) (by rw [R6.2]; simp [R6]) (by norm_num)
  exact ⟨_, b7, trivial, by rw [R7.2]; simp [R7, wordCount]⟩
theorem grew : Grew R9.1 := ⟨(Builder.grown_holds.1 _ may7 _ grows).1, _, may7, grows⟩
theorem checked : Tests R9.1 true ∧ IsBare R9.1 5 := by simp [R9, Tests, Slots.order, Slots.Multiplies, IsBare]

end Refine.SeedEngineFirm.Met.Plans
