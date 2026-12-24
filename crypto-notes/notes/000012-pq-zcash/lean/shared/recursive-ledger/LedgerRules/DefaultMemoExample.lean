import LedgerRules.DefaultMemoEnds
import LedgerRules.EntryPerCellExample
/-! Non-vacuity of paid_of's own premises and controls, on the toy KEM: one payee, one own value, pages approved, mined, seen by ik alone. -/
namespace LedgerRules.Safe.Demo
open LedgerRules.ChainCircuits LedgerRules.ChainCircuits.PS List
set_option maxRecDepth 100000
def tE : ChainCircuits.Tab Nat := ⟨[(kS.P.branch, [(.inr td, true)])], toy, 2⟩
def R0 : ChainCircuits.Reads Nat := ⟨Unit, fun _ => 1, fun _ => [], fun _ => 0, fun _ => 0, fun _ _ _ => [], fun _ => ([], [])⟩
def taleE (a : Adr Nat) (tx : Nat) : Option (Scn Nat × SReq Nat × List (ChainCircuits.Payee Nat)) := do
  let s := (← sendC {} ⟨[], [], -100, 10, 90, { coin := 2 }, 0, 77⟩ 3).1
  sendC s (← DefaultFormat.ask kS.o kS.P (.inr td) (au 1) (vr 1) (kS.P.x s.ch.length)
    ⟨(DefaultFormat.found kS.o kS.P tE s.ch [] (au 1) (vr 1)).map fun g => ((0, g.j), g.nt), [(a, 30, [tx])], 0, 5, 42, {}, 0, 78⟩ [20]) 2
def mB : DefaultFormat.Mean Nat := ⟨.inr td, au 2, vr 2, jBD, 30⟩
def okE (a : Adr Nat) (tx : Nat) : Option (Bool × Bool × List U × List U) := do
  let (s, q, ys) ← taleE a tx
  let r ← DefaultFormat.press kS.o kS.P tE 1 1 R0 ys (cd 1) ((cd 1).tag kS.o 1 1) none false q none
  let b ← (bodies s.ch).find? (r.1.1.1.1.txid == ·.m kS.o kS.P)
  pure (bareOk kS s, DefaultFormat.approves [mB.pg kS.o kS.P] none r.2, (DefaultFormat.view kS.o kS.P (.inr td) (td.s.key kS.o (vr 2) 0 0) b).map (·.nt.v),
    (td.scan kS.o kS.P (au 1) (vr 1) b).map (·.nt.v))
theorem honest : okE (adB 5) 7 = some (true, true, [30], [20, 3, 42]) := by decide +kernel
/-- a thief's address, with B's fingerprint as text; B's string with the thief's pk -/
theorem thief : (okE (td.adr kS.o kS.P (au 3) (vr 3) jBD) (mB.pg kS.o kS.P).1).map (·.2.1) = some false ∧
    (okE { adB 5 with pk := 9 } 7).map (fun x => (x.2.1, x.2.2.1)) = some (false, []) := by decide +kernel
theorem refused : taleE (td.self kS.o kS.P (au 1) (vr 1) 4) 7 = none ∧ DefaultFormat.getPub kS.o kS.P tE (td.s.putA kS.o (td.self kS.o kS.P (au 1) (vr 1) 4)) = none ∧
    (DefaultFormat.getPub kS.o kS.P tE (td.s.putA kS.o (adB 5))).isSome ∧ (DefaultFormat.enrol kS.o kS.P tE (fun s => (s, s)) 1 1 id 2).isNone ∧
    (DefaultFormat.shw kS.o kS.P tE 1 2 (cd 2) ((cd 2).tag kS.o 1 2) jB).isNone ∧ (DefaultFormat.shw kS.o kS.P tE 1 2 (cd 2) ((cd 2).tag kS.o 1 2) jBD).any (·.2 == (mB.pg kS.o kS.P).1) :=
  ⟨Option.isNone_iff_eq_none.1 (by decide +kernel), Option.isNone_iff_eq_none.1 (by decide +kernel), by decide +kernel⟩
end LedgerRules.Safe.Demo
#print axioms LedgerRules.Safe.Demo.honest
