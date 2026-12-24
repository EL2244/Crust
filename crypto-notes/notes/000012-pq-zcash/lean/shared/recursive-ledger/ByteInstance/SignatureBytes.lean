import WalletProgram.Plans
/-! Signature bytes for the wallet's prover. -/
namespace WalletNet.PlanLaws
open LedgerRules LedgerRules.ChainCircuits
variable (cf : Conf) (r : Nat)
/-- rows and signature bytes for the authority relation S, from the tested answers -/
def sigBytes (a : AK) (p : Pl) (y : Plan W) (sg : List (Nat × Sg)) : ByteArray × ByteArray := let d := cf.of y; let Q : Quo W := ⟨.ofNat a.t, a.ks, d.o.H DomainTagNumber.hv [a.vr]⟩
  let l := (sg.mergeSort (·.1 ≤ ·.1)).take a.t; let cat (x : List ByteArray) := x.foldl (· ++ ·) ByteArray.empty
  match p.quo.filter fun _ => d.sp != 0 && d.sp < a.t with
  | some s => (enc (([] : List (Row W U Bool)), (List.range y.q.cells.length).map fun j => ((bare y).rowsAt d.o d.P r cf.dq Q (sfn s) (tight r (sfn s)) j,
      cat ((List.range' (j * r) r).map fun i => ((l.lookup (sfn s i)).map (·.g)).getD .empty))), .empty)
  | none => (enc (if r == 0 then [] else Quo.rows d.o r cf.dq Q (l.map (·.1))), cat (l.map (·.2.g) ++ .replicate (r - l.length) ((l.getLast?.map (·.2.g)).getD .empty)))
end WalletNet.PlanLaws
