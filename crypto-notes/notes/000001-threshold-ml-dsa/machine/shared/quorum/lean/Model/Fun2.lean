import Model.FunH
/-! The calls of the functionality with late coins, challenges and reclaims. -/
namespace E2E
open Lean.Grind MM Fields Classical Skel
open Sig.Assemble (toq)
attribute [local instance] Semiring.natCast Ring.intCast

inductive Q2
  | hash (x : Bytes)
  | kg (q : KQ)
  | sample (f K : Nat) (H : List Id) (xk : Nat → FP)
  /-- kn a is the known part of the commitment of nonce a, and ts are the kits -/
  | psi (b : Nat) (I : List Nat) (M : Bytes) (kn : Nat → Nat → Fq) (ts : List Nat)
  | chalIx (b : Nat) (I : List Nat)
  /-- the nonces behind challenge g, which has opened, are reclaimed -/
  | key (b : Nat) (I : List Nat) (g : Nat)
inductive A2
  | y (y : Y)
  | kg (a : KA)
  /-- s − ŝ and the hidden parts of all commitments -/
  | drawn (st : Nat → Nat) (w : List Fq)
  | p (v : List FP)
  /-- the opened values, the challenge that opens, and the response there -/
  | terms (v : List FP) (js : Option Nat) (z : List Fq)
  | bit (b : Bool)
abbrev Adv2 := Prog Q2 A2 (Bytes × Bytes)
def Q2.isHash : Q2 → Nat | .hash _ => 1 | _ => 0
def Q2.isMsg : Q2 → Nat | .hash _ => 0 | _ => 1
def liftH2 {α : Type} : Prog Bytes Y α → Prog Q2 A2 α
  | .ret x => .ret x
  | .ask x k => .ask (.hash x) fun a => match a with | .y y => liftH2 (k y) | _ => Prog.fail
  | .coin d k => .coin d fun b => liftH2 (k b)

end E2E
