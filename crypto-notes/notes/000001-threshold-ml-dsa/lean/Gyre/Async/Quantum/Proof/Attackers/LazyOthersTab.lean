import Gyre.Async.Quantum.Proof.Attackers.LazyPlan
open Common
noncomputable section
namespace Gyre.Async.Quantum.Lazy
open Gyre.Async.Arith Gyre.Async Gyre.Async.Base Gyre.Async.Game Classical
variable {L : Type} [Field L] [Algebra Fq L]
variable (c d : C L) (F : Faults) (x : Proc ℕ (V L)) (s : Sd L)
theorem myPt_tab : (tab c d).myPt x s = c.myPt x s := rfl
theorem modeOn_tab (pub st) : (tab c d).modeOn F s pub st = c.modeOn F s pub st := rfl
theorem shapes_tab (ds) : (tab c d).shapes F s ds = c.shapes F s ds := rfl
theorem wires_tab (pub pt) : (tab c d).wires .none s pub pt = c.wires .none s pub pt := by
  funext w
  cases w <;> simp only [Ctx.wires, Ctx.wire] <;> rfl
theorem serves_tab (η msgOf l W) : ∀ k, (tab c d).serves .none s η msgOf l W k = c.serves .none s η msgOf l W k
  | 0 => rfl
  | k + 1 => by simp only [Ctx.serves, serves_tab η msgOf l W k]; rfl
theorem servedBy_tab (η msgOf W st) : (tab c d).servedBy .none s η msgOf W st = c.servedBy .none s η msgOf W st := by
  simp only [Ctx.servedBy, serves_tab]; rfl
theorem needs_tab (η msgOf look st) : (tab c d).needs .none s η msgOf look st = c.needs .none s η msgOf look st := by
  simp only [Ctx.needs, servedBy_tab]; rfl
theorem gate_tab (st run) : (tab c d).gate .none x s st run = c.gate .none x s st run := by
  simp only [Ctx.gate, Ctx.pubFor, needs_tab]; rfl
theorem stepVals_tab (pub st pt) : (tab c d).stepVals .none s pub st pt = c.stepVals .none s pub st pt := by
  simp only [Ctx.stepVals, wires_tab]; rfl
theorem mulOn_tab (st run) : (tab c d).mulOn .none x s st run = c.mulOn .none x s st run := by
  simp only [Ctx.mulOn, Ctx.listLen, gate_tab, stepVals_tab]; rfl
theorem colsOn_tab (pub st j pt) : (tab c d).colsOn .none s pub st j pt = c.colsOn .none s pub st j pt := by
  simp only [Ctx.colsOn, wires_tab, stepVals_tab]; rfl
theorem masksOn_tab (pub st j pt) : (tab c d).masksOn .none s pub st j pt = c.masksOn .none s pub st j pt := by
  simp only [Ctx.masksOn, wires_tab]; rfl
theorem toKings_tab (st) : (tab c d).actToKings .none x s st = c.actToKings .none x s st := by
  simp only [Ctx.actToKings, gate_tab, stepVals_tab]; rfl
theorem showPts_tab (st) : (tab c d).actShowPts .none x s st = c.actShowPts .none x s st := by
  simp only [Ctx.actShowPts, gate_tab, stepVals_tab]; rfl
theorem kingSum_tab (st) : (tab c d).actKingSum .none x s st = c.actKingSum .none x s st := by
  simp only [Ctx.actKingSum, mulOn_tab, Ctx.listLen, stepVals_tab]; rfl
theorem digestEcho_tab (st) : (tab c d).actDigestEcho .none x s st = c.actDigestEcho .none x s st := by
  simp only [Ctx.actDigestEcho, mulOn_tab, Ctx.listLen, stepVals_tab]; rfl
theorem proofEcho_tab (st run j) : (tab c d).actProofEcho .none x s st run j = c.actProofEcho .none x s st run j := by
  simp only [Ctx.actProofEcho, mulOn_tab]; rfl
theorem attempt_tab (au a) : (tab c d).actAttempt .none au x a = c.actAttempt .none au x a := by cases a; rfl
theorem give_tab (j) : (tab c d).actGive .none x s j = c.actGive .none x s j := by
  simp only [Ctx.actGive, gate_tab, Ctx.giveVals, wires_tab]; rfl
end Gyre.Async.Quantum.Lazy
