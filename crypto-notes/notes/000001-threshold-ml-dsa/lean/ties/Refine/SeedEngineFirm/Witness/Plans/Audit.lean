import Refine.SeedEngineFirm.Witness.Plans.Run
/-! # An audit on the two lines of round 1 of the run -/
noncomputable section
namespace Refine.SeedEngineFirm.Met.Plans
open Aeneas Aeneas.Std seed_engine Classical
open Rust hiding vec
open Refine.SeedEngine Refine.SeedEngine.Batch
open seed_engine.program hiding Ring Unit
open Build (word ruled vec snoc Makes card most wire one addNode addShown bare addStep addLine told head vec_val word_val opening)
open Full (mapM_cons' mapM_nil' lone)
open seed_engine.program.audit (Taken)
attribute [local simp] vec_val word_val Build.need snoc addNode addShown addStep addLine bare Build.enrolled Build.told_eq Build.Within node wire most
  Full.drawn Full.drawnIn Full.addNodes Full.slotsOf Full.slotOf Full.unitOf Full.room Build.room Build.knows Build.Admits Full.masked Full.maskedIn
  l0 l3 l7 l15 c3 c7 c15 one_word word_inj mapM_cons' mapM_nil' Builder.onFirm List.range_succ four head formWires starWires lone Build.Panel
attribute [local simp] Builder.rings Full.rings Builder.linesOf Builder.bySlot Builder.inSlot Builder.groups Builder.singles Builder.eights
  Builder.standing Builder.stands Builder.Single Builder.fewest Builder.openRound Builder.commitRound Builder.counts Builder.taking Builder.Splits
  Full.lineWires Full.everyLine line shown step nats Build.Binary GapIn Full.levels Builder.blinds Full.apart PartIn GapPart tallies Build.upto List.filter_cons
attribute [local simp] Full.settle Full.later Builder.Call.Ok Builder.Call.cost Builder.Call.adds Full.Call.cost readBy

def q0 : Program := Full.named 0#usize 0#usize (Builder.audit four 7#u32)
def q1 : Program × Taken := (Builder.importLine R9.1 0 (q0, ⟨vec [], vec []⟩)).2
def q2 : Program × Taken := (Builder.importLine R9.1 1 q1).2
def q3 : Program := (Builder.tally 0#usize 0#usize q2.1).2
attribute [local simp] Builder.importLine Builder.copyWire Option.mapM Bind.bind StateT.bind Pure.pure StateT.pure modify modifyGet MonadStateOf.modifyGet
  StateT.modifyGet Functor.map StateT.map
def Q0 : {x : Program // q0 = x} := ⟨_, by conv_lhs => simp [q0, audit7, empty, Full.named, -four]⟩
def Q1 : {x : Program × Taken // q1 = x} := ⟨_, by conv_lhs => simp [q1, Q0.2, Q0, R9]⟩
def Q2 : {x : Program × Taken // q2 = x} := ⟨_, by conv_lhs => simp [q2, Q1.2, Q1, R9]⟩
def Q2' : {x : Program // Full.settle Q2.1.1 = x} := ⟨_, by conv_lhs => simp [Q2]⟩
theorem lines2 : Builder.uncovered Q2'.1 0 = [0, 1] := by simp [Q2', Builder.uncovered, Full.uncovered]
def Q3 : {x : Program // q3 = x} := ⟨_, by
  conv_lhs =>
    simp only [q3, Q2.2, Builder.tally, Q2'.2, show (0#usize).val = 0 from rfl, lines2]
    simp [Q2', Builder.tallied, Builder.test, Builder.last, Slots.Multiplies, IsAudit]⟩
def Q4 : {x : Program // Full.settle Q3.1 = x} := ⟨_, by conv_lhs => simp [Q3]⟩
def QR : alloc.vec.Vec Region := (Full.place Q4.1).plan.regions
def Q5 : {x : Plan // { Q4.1.plan with regions := QR, rounds := Full.filed Q4.1.plan (Builder.lastRound Q4.1.plan) } = x} :=
  ⟨_, by conv_lhs => simp [Q4, Full.filed, Builder.lastRound, Full.lastRound, lastReveal, List.range']⟩
theorem growsQ : (Builder.grow q3).1 = some Q5.1 := by
  refine (grow_of ((congrArg _ Q3.2).trans Q4.2) (by simp [Q4]) (by simp [Q4]) (by simp [Q4]) ?_).trans (congrArg _ Q5.2)
  simp [Q4, Builder.lastRound, Full.lastRound, lastReveal]
theorem mayQ : Builder.May q3 (.old .grow) := by
  have b0 : Builder.Built q0 10 := (Builder.Built.audit four 7#u32 0 valid (by norm_num)).call (.old (.named 0#usize 0#usize)) trivial (by simp) (by norm_num)
  have b1 : Builder.Built q1.1 20 := b0.call (.copy R9.1 0#usize ⟨vec [], vec []⟩)
    ⟨grew.1, by simp [R9], by rw [Q0.2]; simp [R9, Q0], by rw [Q0.2]; simp [Q0, IsAudit], by simp [R9], by simp [R9], by simp, by simp⟩
    (by simp [R9]) (by norm_num)
  have b2 : Builder.Built q2.1 30 := b1.call (.copy R9.1 1#usize q1.2)
    ⟨grew.1, by simp [R9], by rw [Q1.2]; simp [R9, Q1], by rw [Q1.2]; simp [Q1, IsAudit], by simp [R9], by simp [R9],
      by rw [Q1.2]; simp [R9, Q1, Builder.Has, Full.Has, Build.Has], by rw [Q1.2]; simp [R9, Q1]⟩
    (by rw [Q1.2]; simp [R9, Q1]) (by norm_num)
  have b3 : Builder.Built q3 600000 := b2.call (.tally 0#usize 0#usize) trivial (by simp) (by norm_num)
  exact ⟨_, b3, trivial, by rw [Q3.2]; simp [Q3]⟩
theorem grewQ : Grew Q5.1 := ⟨(Builder.grown_holds.1 _ mayQ _ growsQ).1, _, mayQ, growsQ⟩
theorem audits : IsAudit Q5.1 ∧ Opens Q5.1 .Residue ∧ Opens Q5.1 .Short := by simp [Q5, IsAudit, Opens, under, Slots.order]
theorem auditedR : audited R9.1 1 0 = [0, 1] := by simp [audited, R9]
theorem takes : SeedEngineFirm.taking ⟨four, 7#u32, q0, vec [], false⟩ R9.1 1 0 = (true, ⟨four, 7#u32, q2.1, vec [q2.2], false⟩) := by
  have p : [0, 1].takeWhile (fun i => decide ((line R9.1 i).form.star = none)) = [0, 1] := by simp [R9]
  rw [SeedEngineFirm.taking, auditedR, if_pos (by simp [R9, IsAudit])]
  simp only [p, if_true]
  rfl
theorem drafted : ∃ y n, Drafted y [R9.1] n ∧ let c := (Builder.tally 0#usize 0#usize y.program).2
    n + 2 ^ 19 + (Builder.Call.old .grow).cost c < 2 ^ 31 ∧ (Builder.grow c).1 = some Q5.1 := by
  have d := (Drafted.new four 7#u32 0#usize 4 valid (by simp) (by norm_num)).take (m := 1000) R9.1 1 0 grew.1 (congrArg Prod.fst takes)
    (by rw [copying, auditedR]; simp [R9]) (by norm_num)
  rw [show Full.named 0#usize 0#usize (Builder.audit four 7#u32) = q0 from rfl, takes] at d
  refine ⟨_, _, d, ?_, growsQ⟩
  show 1000 + 2 ^ 19 + (Builder.Call.old .grow).cost q3 < 2 ^ 31
  rw [Q3.2]; simp [Q3]

end Refine.SeedEngineFirm.Met.Plans
