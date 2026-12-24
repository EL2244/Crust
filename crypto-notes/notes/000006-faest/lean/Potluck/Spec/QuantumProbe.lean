import Potluck.Spec.QuantumReductions
import Potluck.Spec.Laws.Qubit
/-! # The one-qubit test of how much the forger has queried at `a` -/
namespace Faest.Quantum
open Prog hiding pure bind
variable {m d : Nat} {α : Type}

/-- Inside the block `B`, the bit `b` selects one of two independent random functions. -/
def route (B : Query → Bool) (b : Bool) (q : Query) : Query := if B q then ⟨q.tag, q.inp ++ [b]⟩ else q

/-- Run a program with the new qubit selecting the function on `B`. Accept at a classical query in `B`. If the
program outputs `true`, undo the reflection and measure the qubit. -/
def probe (B : Query → Bool) : QProg (RO m) m d Bool → QProg (RO m) m (d + d) Bool
  | .pure false => .pure false
  | .pure true => .gate reflect reflect_short (.measure qubit .pure)
  | .unif n k => .unif n fun i => probe B (k i)
  | .query q k => if B q then .pure true else .query q fun r => probe B (k r)
  | .gate U h k => .gate (onRest U) (onRest_short h) (probe B k)
  | .measure b k => .measure (fun w => b (rest w)) fun r => probe B (k r)
  | .qquery x put h k => .qquery (fun w => route B (qubit w) (x (rest w))) (fun y w => join (qubit w) (put y (rest w)))
      (fun y w => by simp [h y (rest w)]) (probe B k)

variable (C : Ctx)

/-- The inputs of `H₂³` that begin with `chall₂ ‖ a`. -/
def block (ch2 : C.Ch2) (a : Vector C.K 7) (q : Query) : Bool :=
  q.tag = .H23 && (toBits ch2 ++ bitsK a.toList).isPrefixOf q.inp

def finishes (j count : Nat) : C.PreQ → Bool
  | .fin i _ => i = j ∧ j < count
  | _ => false

/-- Stop the forger, with output `true`, when it is about to finish presignature `j`. It has seen `n` so far. -/
def haltAt (j : Nat) : QProg C.PreSig C.P.M d α → (n : Nat) → QProg C.PreSig C.P.M d Bool
  | .pure _, _ => .pure false
  | .unif i k, n => .unif i fun r => haltAt j (k r) n
  | .query q k, n => if finishes C j n q then .pure true else .query q fun r => haltAt j (k r) (if q.isPre then n + 1 else n)
  | .gate U h k, n => .gate U h (haltAt j k n)
  | .measure b k, n => .measure b fun r => haltAt j (k r) n
  | .qquery x put h k, n => .qquery x put h (haltAt j k n)

/-- The test for session `j`, which has the public part and the value `a` in `x`. The others are those of `ps`. -/
def testOn (fresh : Bool) (A : C.QPreForger) (j : Nat) (pk : PK C.P) (ps : List C.Presig) (x : C.Pub × Vector C.K 7) :
    QProg C.O C.P.M (A.d + A.d) Bool :=
  if (ps.eraseIdx j).any fun p => p.pub.ch2 = x.1.ch2 ∧ p.a = x.2 then .pure true else
  let ss := (ps.set j ⟨x.1, .replicate _ 0, #[]⟩).map (session C fresh)
  .gate reflect reflect_short <| probe (block C x.1.ch2 x.2) <|
    (online C pk ss (haltAt C j (A.run pk) 0)).bind (.pure ·.1)

def test (fresh : Bool) (A : C.QPreForger) (qp j : Nat) (k : C.Key) (pk : PK C.P) (x : C.Pub × Vector C.K 7) :
    QProg C.O C.P.M (A.d + A.d) Bool :=
  (QProg.ofProg (vec (C.freshPresig k pk) qp)).bind fun ps => testOn C fresh A j pk ps.toList x

end Faest.Quantum
