import TCB.Joined
import Proof.Top.BigAgree
import Witness.Top.Witness
/-! # Notions for the proof of the joined claims -/
namespace PQ.Join
open NistP.Edge Top

/-- The hypotheses of `Obeys`. -/
def Covers (μ : Meaning) (m : Mem) (args : List Val) : Prop :=
  μ.sig.Fits m args true ∧ (∃ ins, Fills (μ.sig.inCells m args) ins) ∧ ∀ ins, Fills (μ.sig.inCells m args) ins → μ.pre ins

/-- The leakage is `s` for all contents of uninitialised memory. -/
def Sure (μ : Meaning) (m : Mem) (args : List Val) (s : List Bytes) : Prop := ∀ ins, Fills (μ.sig.inCells m args) ins → μ.seen ins = s

def Keeps (m m' : Mem) : Prop := ∀ b < m.size, form m' b = form m b

def Shaped (X : Outside) : Prop := ∀ f a m r, X f a m = some r → ∀ b, form r.2 b = form m b

/-- Branches and calls. -/
def mark : Event → Bool
  | .turn _ | .call .. => true
  | _ => false

/-- The event without the arguments of a call of a function in `S`. -/
def dim (S : String → Bool) : Event → Event
  | .call f a => .call f (if S f then [] else a)
  | e => e

def chosen : Code → Bool
  | .fn _ => true
  | .ite _ a b => chosen a && chosen b
  | _ => false

/-- All calls name their function, or choose among names. -/
def direct : Code → Bool
  | .call f a => chosen f && direct f && direct a
  | .set _ a | .cast _ _ a | .load _ a | .alloca a | .ret a => direct a
  | .bin _ _ a b | .step _ _ a b | .narrow a b | .store _ a b | .scope _ a _ b | .seq a b | .loop a b | .arg a b => direct a && direct b
  | .copy _ a b c | .fill a b c | .ite a b c => direct a && direct b && direct c
  | .apart a b c d => direct a && direct b && direct c && direct d
  | _ => true

end PQ.Join
