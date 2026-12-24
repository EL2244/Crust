import Refine.SeedEngineFirm.Witness.Plans.Base
/-! # A batch among four holders with a packed place and no level -/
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

def square (w : ℕ) : Form := ⟨vec [(word w, word w)], none, none⟩
def a0 : Program := Builder.batch four 15#u32
def a1 : Program := (Builder.source .All .Bit 1#usize a0).2
def a2 : Program := (Builder.keep (square 0) 15#u32 0#usize a1).2
def A0 : {x : Program // a0 = x} := ⟨_, by
  conv_lhs =>
    rw [a0, Builder.batch, among15]
    simp [empty]⟩
def A1 : {x : Program // a1 = x} := ⟨_, by
  conv_lhs =>
    rw [a1, A0.2]
    simp [A0, Builder.source, Full.source]⟩
def A2 : {x : Program // a2 = x} := ⟨_, by
  conv_lhs =>
    rw [a2, A1.2]
    simp [A1, Builder.keep, Builder.starred, Builder.spanned, Builder.Spans, Full.keep, Full.keepIn, Full.sends, Full.sent, square, span, Full.readyOf,
      Full.Shaped, Full.Here, Full.Lies, Full.Whole, Build.Starred, Build.Inner]⟩

attribute [local simp] Builder.rings Full.rings Builder.linesOf Builder.bySlot Builder.inSlot Builder.groups Builder.singles Builder.eights
  Builder.standing Builder.stands Builder.Single Builder.fewest Builder.openRound Builder.commitRound Builder.counts Builder.taking Builder.Splits
  Full.lineWires Full.everyLine line shown step nats Build.Binary GapIn Full.levels Builder.blinds Full.apart PartIn GapPart tallies Build.upto List.filter_cons
def A3 : {x : Program // Builder.weigh (opening (Builder.widened A2.1)) = x} := ⟨_, by
  conv_lhs => simp [A2, Builder.widened, opening, Builder.weigh, Full.formed, Build.readyOf, reads, Full.Shaped, Full.Here, Build.Starred, Build.Inner]⟩
theorem searched : Builder.Searched A3.1.plan := by
  simp [A3, Builder.Searched, IsClaim, Takes, summed, Nat.forall_lt_succ_right, Nat.le_one_iff_eq_zero_or_eq_one]
def A4 : {x : Program // Builder.onFirm ({ · with owners := vec (Builder.owners A3.1.plan) }) (Build.need A3.1 (Builder.Searched A3.1.plan)) = x} := ⟨_, by
  conv_lhs =>
    simp only [searched]
    simp [A3, Builder.owners, IsClaim, dealers]⟩
def A5 : {x : Program // (Builder.tallied (Full.everyLine A3.1.plan) A3.1.plan.weighed.val A4.1).2 = x} := ⟨_, by
  conv_lhs =>
    simp [A3, A4, Builder.tallied, Builder.test]⟩

def A6 : {x : Plan // { A5.1.plan with regions := vec (Build.placed A5.1.plan.regions.val), rounds := Full.filed A5.1.plan (lastReveal A5.1.plan) } = x} := ⟨_, by
  conv_lhs => simp [A5, Build.placed, Full.filed, lastReveal, blocksOf, unitBytes, List.range']⟩
def note (j : ℕ) : Load := ⟨.list j, .Bit, 2 ^ j, 128, (0, 1), none, 64⟩
theorem loadsA : loads A6.1 1 = ⟨.packed [(4, 0, 0)], .Bit, 15, 1, (0, 2), none, 1⟩ :: [0, 1, 2, 3].map note ∧ loads A6.1 2 = [] ∧ loads A6.1 3 = [] := by
  have d : deg A6.1 = 4 := deg4
  refine ⟨?_, ?_, ?_⟩ <;> rw [loads, bundles_small _ _ (by simp [A6, places])] <;> simp only [bundleOn, single, d] <;>
    simp [A6, places, span, Check.upto, wordCount, note, preparers, ringBytes, Batch.size, Finset.range_add_one, Option.filter,
      Nat.le_one_iff_eq_zero_or_eq_one]

theorem roundsA : rounds A6.1 = 3 := by simp [A6, rounds]
theorem finishes : Builder.finish a2 = some A6.1 := (congrArg _ A2.2).trans <| finish_of A3.2 A4.2 A5.2 A6.2 (by simp [A2, Build.ServeOnce])
  (by simp [A6, A5, lastReveal]) (by
    simp [reach, roundsA, List.range', reachIn, loadsA, note, classOf, Load.Plain, Load.Packed, coverAt, streamEnd, Nat.forall_lt_succ_right,
      Nat.le_one_iff_eq_zero_or_eq_one, show deg A6.1 = 4 from deg4])
theorem built : Builder.Built a2 40000 := by
  have b0 : Builder.Built a0 (2 ^ 15) := .batch four 15#u32 _ valid le_rfl (by norm_num)
  have b1 : Builder.Built a1 33000 := b0.call (.old (.first (.source .All .Bit 1#usize))) (.inl (.inl (.inl rfl)))
    (by simp [Builder.Call.cost, Full.Call.cost, Build.Call.cost]) (by norm_num)
  exact b1.call (.old (.first (.keep (square 0) 15#u32 0#usize)))
    (by rw [A1.2]; simp [Builder.Call.Ok, Builder.Named, Builder.Has, Full.Has, Build.Has, A1, square, reads])
    (by rw [A1.2]; simp [Builder.Call.cost, Full.Call.cost, Build.Call.cost, A1, square]) (by norm_num)
theorem finished : Finished A6.1 := ⟨(Builder.closes_holds _ _ built (by norm_num) _ finishes).1, _, _, built, by norm_num, finishes⟩
theorem packed : Tests A6.1 false ∧ ∃ s ∈ A6.1.steps.val, s.packed.isSome := by
  simp [A6, Tests, Slots.order, Slots.Multiplies]

end Refine.SeedEngineFirm.Met.Plans
