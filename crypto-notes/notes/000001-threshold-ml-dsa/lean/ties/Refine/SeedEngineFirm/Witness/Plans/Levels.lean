import Refine.SeedEngineFirm.Witness.Plans.Packed
/-! # A batch among three holders with a level -/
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

theorem cuts_one : Build.cuts 64 0 1 = [] := by rw [Build.cuts, if_neg (by omega)]
def b0 : Program := Builder.batch four 7#u32
def b1 : Program := (Builder.source .All .K 1#usize b0).2
def b2 : Program := (Builder.keep (square 0) 7#u32 0#usize b1).2
def B0 : {x : Program // b0 = x} := ⟨_, by
  conv_lhs =>
    rw [b0, Builder.batch, among7]
    simp [empty]⟩
def B1 : {x : Program // b1 = x} := ⟨_, by
  conv_lhs =>
    rw [b1, B0.2]
    simp [B0, Builder.source, Full.source]⟩
def B2 : {x : Program // b2 = x} := ⟨_, by
  conv_lhs =>
    rw [b2, B1.2]
    simp [B1, Builder.keep, Builder.starred, Builder.spanned, Builder.Spans, Full.keep, Full.keepIn, Full.sends, Full.sent, square, span, Full.readyOf,
      Full.Shaped, Full.Here, Full.Lies, Full.Whole, Build.Starred, Build.Inner]⟩
def B3 : {x : Program // Builder.weigh (opening (Builder.widened B2.1)) = x} := ⟨_, by
  conv_lhs => simp [B2, Builder.widened, opening, Builder.weigh, Full.formed, Build.readyOf, reads, Full.Shaped, Full.Here, Build.Starred, Build.Inner]⟩
theorem searchedB : Builder.Searched B3.1.plan := by
  simp [B3, Builder.Searched, IsClaim, Takes, summed, Nat.forall_lt_succ_right, Nat.le_one_iff_eq_zero_or_eq_one]
def B4 : {x : Program // Builder.onFirm ({ · with owners := vec (Builder.owners B3.1.plan) }) (Build.need B3.1 (Builder.Searched B3.1.plan)) = x} := ⟨_, by
  conv_lhs =>
    simp only [searchedB]
    simp [B3, Builder.owners, IsClaim, dealers]⟩
def B5 : {x : Program // (Builder.tallied (Full.everyLine B3.1.plan) B3.1.plan.weighed.val B4.1).2 = x} := ⟨_, by
  conv_lhs =>
    simp [B3, B4, Builder.tallied, Builder.test, cuts_one, Full.level, Builder.last, Slots.Multiplies]⟩
def B6 : {x : Plan // { B5.1.plan with regions := vec (Build.placed B5.1.plan.regions.val), rounds := Full.filed B5.1.plan (lastReveal B5.1.plan) } = x} := ⟨_, by
  conv_lhs => simp [B5, Build.placed, Full.filed, lastReveal, blocksOf, unitBytes, List.range']⟩
theorem loadsB : loads B6.1 1 = [0, 1, 2].map note ++ [⟨.plain 3, .K, 7, 32, (0, 1), none, 32⟩] ∧ loads B6.1 2 = [⟨.plain 4, .K, 7, 64, (0, 1), none, 64⟩] ∧
    loads B6.1 3 = [⟨.plain 5, .K, 3, 32, (0, 1), none, 32⟩] ∧ loads B6.1 4 = [] ∧ loads B6.1 5 = [] := by
  have d : deg B6.1 = 4 := deg4
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> rw [loads, bundles_small _ _ (by simp [B6, places])] <;> simp only [bundleOn, single, d] <;>
    simp [B6, places, span, Check.upto, wordCount, note, ringBytes, Batch.size, IsBare, classOf]
theorem finishesB : Builder.finish b2 = some B6.1 := (congrArg _ B2.2).trans <| finish_of B3.2 B4.2 B5.2 B6.2 (by simp [B2, Build.ServeOnce])
  (by simp [B6, B5, lastReveal]) (by
    simp [reach, show rounds B6.1 = 5 by simp [B6, rounds], List.range', reachIn, loadsB, note, classOf, Load.Plain, Load.Packed, coverAt, streamEnd,
      Nat.forall_lt_succ_right, Nat.le_one_iff_eq_zero_or_eq_one])
theorem builtB : Builder.Built b2 40000 := by
  have b0 : Builder.Built b0 (2 ^ 15) := .batch four 7#u32 _ valid le_rfl (by norm_num)
  have b1 : Builder.Built b1 33000 := b0.call (.old (.first (.source .All .K 1#usize))) (.inl (.inl (.inr (.inr (.inl rfl)))))
    (by simp [Builder.Call.cost, Full.Call.cost, Build.Call.cost]) (by norm_num)
  exact b1.call (.old (.first (.keep (square 0) 7#u32 0#usize)))
    (by rw [B1.2]; simp [Builder.Call.Ok, Builder.Named, Builder.Has, Full.Has, Build.Has, B1, square, reads])
    (by rw [B1.2]; simp [Builder.Call.cost, Full.Call.cost, Build.Call.cost, B1, square]) (by norm_num)
theorem finishedB : Finished B6.1 := ⟨(Builder.closes_holds _ _ builtB (by norm_num) _ finishesB).1, _, _, builtB, by norm_num, finishesB⟩
theorem levelled : Tests B6.1 true := by simp [B6, Tests, Slots.order, Slots.Multiplies]

end Refine.SeedEngineFirm.Met.Plans
