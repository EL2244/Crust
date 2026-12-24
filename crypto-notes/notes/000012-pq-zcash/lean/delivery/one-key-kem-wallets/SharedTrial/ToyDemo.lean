import SharedTrial.FastScan
import LedgerRules.DiversifiedKemExample
/-! Non-vacuity on the toy KEM: of three accounts one passes the first stage on the payment, none on the filler; the shared trial finds the note; a selector that picks another account loses it. -/
namespace LedgerRules.Safe.Demo
open LedgerRules.ChainCircuits LedgerRules.ChainCircuits.PS List
set_option maxRecDepth 100000
def iks := [1, 3, 2].map fun v => td.s.key kS.o (vr v) 0 0
def got (sel : Body Nat → List Nat → Option Nat) : List U := (bodies taleD.1.ch).flatMap fun b => (td.scanF kS.o kS.P (sel b) (au 2) (vr 2) b).map (·.nt.v)
def passes : List Nat := (bodies taleD.1.ch).flatMap fun b => (td.s.parse kS.o b.memo).toList.flatMap (·.2.map fun e => (iks.filter (td.pre kS.o b.pairs.length (td.lab kS.o b.toHd) e)).length)
theorem fast_ok : got (fun b e => iks.find? (td.pre kS.o b.pairs.length (td.lab kS.o b.toHd) e)) = [30] ∧ got (fun _ _ => iks.head?) = [] ∧ passes.isPerm [1, 0] = true := by decide +kernel
/-- Twin fails on this chain, for the payee -/
theorem no_twinD : ∀ b ∈ bodies taleD.1.ch, ¬ td.Twin kS.o kS.P iks b (td.s.key kS.o (vr 2) 0 0) := by
  simp only [PD.Twin, ← Option.mem_toList]; decide +kernel
end LedgerRules.Safe.Demo
#print axioms LedgerRules.Safe.Demo.fast_ok
#print axioms LedgerRules.Safe.Demo.no_twinD
