import RecursiveGate.KeyedFileCheck
import RecursiveGate.WideRootExec
import RecursiveGate.ListLevels
/-! The verifier of any id, narrow or wide, from the files that the key hashes. -/
namespace RecursiveGate.RootCheck
open LedgerRules.ChainCircuits
def vrA (key : W4) (k : ByteArray) (S : Array LedgerRules.BackendDecider.Sp) (i rank : Nat) : Vr := let s := rowOf S i; let l := lqOf s.e
  if s.wide then wide k (prepW (encW key) rank (spOf s.e) (l.headD ⟨0, 0, 0, 0, 0⟩) l.tail) s.e[0]! else vr key k S i rank
end RecursiveGate.RootCheck
