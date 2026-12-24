import Refine.SeedEngineFirm.Statement.MetLast
import Refine.SeedEngineFirm.Witness.Plans.Packed
/-! # A batch among four holders with a given wire and an own claim -/
noncomputable section
namespace Refine.SeedEngineFirm.Met.Last
open Aeneas Aeneas.Std seed_engine Classical
open Rust hiding vec
open Refine.SeedEngine Refine.SeedEngine.Batch
open seed_engine.program hiding Ring Unit
open Build (word ruled vec snoc Makes card most wire one addNode addShown bare addStep addLine told head vec_val word_val opening)
open Full (mapM_cons' mapM_nil' lone)
open Met.Plans
attribute [local simp] vec_val word_val Build.need snoc addNode addShown addStep addLine bare Build.enrolled Build.told_eq Build.Within node wire most
  Full.drawn Full.drawnIn Full.addNodes Full.slotsOf Full.slotOf Full.unitOf Full.room Build.room Build.knows Build.Admits Full.masked Full.maskedIn
  l0 l3 l7 l15 c3 c7 c15 one_word word_inj mapM_cons' mapM_nil' Builder.onFirm List.range_succ four head formWires starWires lone Build.Panel

/-- The product of the source and the given wire, and the square of the source plus the source. -/
def times : Form := ⟨vec [(word 0, word 1)], none, none⟩
def bitForm : Form := ⟨vec [(word 0, word 0)], some (word 0), none⟩
def g1 : Program := (Builder.source (.Known (word 0) 0#u32) .Bit 1#usize a0).2
def g2 : Program := (Full.given .Bit 1#usize 0#usize 0#u32 g1).2
def g3 : Program := (Builder.keep times 15#u32 0#usize g2).2
def g4 : Program := Build.claim bitForm g3
theorem c0 : card 0#u32 = 0 := by decide
def G1 : {x : Program // g1 = x} := ⟨_, by
  conv_lhs =>
    rw [g1, A0.2]
    simp [A0, Builder.source, Full.source, Build.Binary, c0]⟩
def G2 : {x : Program // g2 = x} := ⟨_, by
  conv_lhs =>
    rw [g2, G1.2]
    simp [G1, Full.given]⟩
def G3 : {x : Program // g3 = x} := ⟨_, by
  conv_lhs =>
    rw [g3, G2.2]
    simp [G2, Builder.keep, Builder.starred, Builder.spanned, Builder.Spans, Full.keep, Full.keepIn, Full.sends, Full.sent, times, span, Full.readyOf,
      Full.Shaped, Full.Here, Full.Lies, Full.Whole, Build.Starred, Build.Inner]⟩
def G4 : {x : Program // g4 = x} := ⟨_, by
  conv_lhs =>
    rw [g4, G3.2]
    simp [G3, Build.claim, bitForm, Build.Shaped, Build.Here, Build.slotOf, Build.knownBy, Build.Starred, Build.Inner, Build.set_val]⟩

attribute [local simp] Builder.rings Full.rings Builder.linesOf Builder.bySlot Builder.inSlot Builder.groups Builder.singles Builder.eights
  Builder.standing Builder.stands Builder.Single Builder.fewest Builder.openRound Builder.commitRound Builder.counts Builder.taking Builder.Splits
  Full.lineWires Full.everyLine line shown step nats Build.Binary GapIn Full.levels Builder.blinds Full.apart PartIn GapPart tallies Build.upto List.filter_cons
def G5 : {x : Program // Builder.weigh (opening (Builder.widened G4.1)) = x} := ⟨_, by
  conv_lhs => simp [G4, Builder.widened, opening, Builder.weigh, Full.formed, Build.readyOf, Batch.reads, Full.Shaped, Full.Here, Build.Starred, Build.Inner]⟩
theorem knows (j : ℕ) : KnowsAll G5.1.plan (line G5.1.plan 1) j ↔ j = 0 := by
  simp [G5, KnowsAll, Knows, Nat.testBit_one_eq_true_iff_self_eq_zero]
  omega
theorem searched : Builder.Searched G5.1.plan := by
  have := knows
  simp [G5] at this
  simp [G5, Builder.Searched, IsClaim, Takes, summed, Nat.forall_lt_succ_right, Nat.le_one_iff_eq_zero_or_eq_one, this, WholeRing, Full.Whole]
theorem owners : Builder.owners G5.1.plan = [(word 1, word 0)] := by
  have := knows
  simp [G5] at this
  simp [G5, Builder.owners, IsClaim, dealers, this, -List.range_succ, List.range_succ (n := 1), List.range_succ_eq_map (n := 31)]
def G6 : {x : Program // Builder.onFirm ({ · with owners := vec (Builder.owners G5.1.plan) }) (Build.need G5.1 (Builder.Searched G5.1.plan)) = x} := ⟨_, by
  conv_lhs =>
    simp only [searched, owners]
    simp [G5]⟩
def G7 : {x : Program // (Builder.tallied (Full.everyLine G5.1.plan) G5.1.plan.weighed.val G6.1).2 = x} := ⟨_, by
  conv_lhs =>
    simp [G5, G6, Builder.tallied, Builder.test]⟩
def G8 : {x : Plan // { G7.1.plan with regions := vec (Build.placed G7.1.plan.regions.val), rounds := Full.filed G7.1.plan (lastReveal G7.1.plan) } = x} := ⟨_, by
  conv_lhs => simp [G7, Build.placed, Full.filed, lastReveal, blocksOf, unitBytes, List.range']⟩
theorem loadsG : loads G8.1 1 = ⟨.packed [(4, 0, 0)], .Bit, 15, 1, (0, 2), none, 1⟩ :: [0, 1, 2, 3].map note ∧ loads G8.1 2 = [] ∧ loads G8.1 3 = [] := by
  have d : deg G8.1 = 4 := deg4
  refine ⟨?_, ?_, ?_⟩ <;> rw [loads, bundles_small _ _ (by simp [G8, places])] <;> simp only [bundleOn, single, d] <;>
    simp [G8, places, span, Check.upto, wordCount, note, preparers, ringBytes, Batch.size, Finset.range_add_one, Option.filter,
      Nat.le_one_iff_eq_zero_or_eq_one]
theorem roundsG : rounds G8.1 = 3 := by simp [G8, rounds]
theorem finishes : Builder.finish g4 = some G8.1 := (congrArg _ G4.2).trans <| finish_of G5.2 G6.2 G7.2 G8.2 (by simp [G4, Build.ServeOnce])
  (by simp [G8, G7, lastReveal]) (by
    simp [reach, roundsG, List.range', reachIn, loadsG, note, classOf, Load.Plain, Load.Packed, coverAt, streamEnd, Nat.forall_lt_succ_right,
      Nat.le_one_iff_eq_zero_or_eq_one, show deg G8.1 = 4 from deg4])
theorem built : Builder.Built g4 40000 := by
  have b0 : Builder.Built a0 (2 ^ 15) := .batch four 15#u32 _ valid le_rfl (by norm_num)
  have b1 : Builder.Built g1 33000 := b0.call (.old (.first (.source (.Known (word 0) 0#u32) .Bit 1#usize))) (.inl (.inl (.inl rfl)))
    (by simp [Builder.Call.cost, Full.Call.cost, Build.Call.cost]) (by norm_num)
  have b2 : Builder.Built g2 34000 := b1.call (.old (.first (.given .Bit 1#usize 0#usize 0#u32))) (.inl (.inl (.inl rfl)))
    (by simp [Builder.Call.cost, Full.Call.cost, Build.Call.cost]) (by norm_num)
  have b3 : Builder.Built g3 35000 := b2.call (.old (.first (.keep times 15#u32 0#usize)))
    (by rw [G2.2]; simp [Builder.Call.Ok, Builder.Named, Builder.Has, Full.Has, Build.Has, G2, times, Batch.reads])
    (by rw [G2.2]; simp [Builder.Call.cost, Full.Call.cost, Build.Call.cost, G2, times]) (by norm_num)
  exact b3.call (.old (.first (.claim bitForm)))
    (by rw [G3.2]; simp [Builder.Call.Ok, Builder.Named, Builder.Has, Full.Has, Build.Has, G3, bitForm, Batch.reads])
    (by rw [G3.2]; simp [Builder.Call.cost, Full.Call.cost, Build.Call.cost, G3, bitForm]) (by norm_num)
theorem finished : Finished G8.1 := ⟨(Builder.closes_holds _ _ built (by norm_num) _ finishes).1, _, _, built, by norm_num, finishes⟩

end Refine.SeedEngineFirm.Met.Last
