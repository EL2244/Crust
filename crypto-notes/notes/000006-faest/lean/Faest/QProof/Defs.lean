import Faest.Spec.QReductions
import Faest.Proof.ProbFun
/-! Shared definitions for the QROM proof: eager semantics. -/
namespace Faest

abbrev Fn (m : Nat) := Query → BitVec m

/-- Average over the values of the oracle on the points of `L`. -/
noncomputable def Es {m : Nat} : List Query → (Fn m → Rat) → Fn m → Rat
  | [], f, H => f H
  | x :: L, f, H => avg fun a : BitVec m => Es L f (upd H x a)

/-- Average over `L`, zero elsewhere. -/
noncomputable def E0 {m : Nat} (L : List Query) (f : Fn m → Rat) : Rat := Es L f fun _ => 0

/-- Expectation of a classical program for a fixed oracle. -/
noncomputable def Prog.ev {m : Nat} {α : Type} (H : Fn m) : Prog (RO m) α → (α → Rat) → Rat
  | .pure a, f => f a
  | .unif _ k, f => avg fun i => ev H (k i) f
  | .query q k, f => ev H (k (H q)) f

def cut {d : Nat} (b : Fin d → Bool) (v : Bool) (ψ : QState d) : QState d :=
  fun w => if b w = v then ψ w else 0

/-- Value of the continuation `K` for a fixed oracle, summed over measurement outcomes. -/
noncomputable def QProg.runK {m d : Nat} {α : Type} (H : Fn m) :
    QProg (RO m) m d α → QState d → (α → QState d → Rat) → Rat
  | .pure a, ψ, K => K a ψ
  | .unif _ k, ψ, K => avg fun i => runK H (k i) ψ K
  | .query q k, ψ, K => runK H (k (H q)) ψ K
  | .gate U _ k, ψ, K => runK H k (applyGate U ψ) K
  | .measure b k, ψ, K => runK H (k true) (cut b true ψ) K + runK H (k false) (cut b false ψ) K
  | .qquery x put _ k, ψ, K => runK H k (fun w => ψ (put (H (x w)) w)) K

/-- Weighted value of `f` for a fixed oracle. -/
noncomputable def QProg.run {m d : Nat} {α : Type} (H : Fn m) (p : QProg (RO m) m d α) (ψ : QState d)
    (f : α → Rat) : Rat := p.runK H ψ fun a χ => f a * qnorm χ

def b2r (b : Bool) : Rat := if b then 1 else 0

/-- All points that the program can ask lie in `L`. -/
def QProg.Within {m d : Nat} {α : Type} (L : List Query) : QProg (RO m) m d α → Prop
  | .pure _ => True
  | .unif _ k => ∀ i, Within L (k i)
  | .query q k => q ∈ L ∧ ∀ r, Within L (k r)
  | .gate _ _ k => Within L k
  | .measure _ k => ∀ r, Within L (k r)
  | .qquery x _ _ k => (∀ w, x w ∈ L) ∧ Within L k

def Covers (L : List Query) (N : Nat) : Prop := ∀ q : Query, q.inp.length ≤ N → q ∈ L

/-- `sqrt a ≤ sqrt b + c · sqrt m`, without roots. -/
def Tri (a b c m : Rat) : Prop := ∀ t : Rat, 0 < t → a ≤ (1 + t) * b + (1 + 1 / t) * (c * c * m)

/-- The oracle `H` overridden by `ov`. -/
def ovr {m : Nat} (ov : Query → Option (BitVec m)) (H : Fn m) : Fn m := fun q => (ov q).getD (H q)

/-- Purified states: a register state for each oracle. -/
abbrev PState (m d : Nat) := Fn m → QState d

/-- `f` does not read the points that satisfy `V`. -/
def Free {m : Nat} {β : Type} (V : Query → Prop) (f : Fn m → β) : Prop :=
  ∀ H H', (∀ q, ¬ V q → H q = H' q) → f H = f H'

/-- `f` is a sum of functions that each read at most `t` points of `LT` (and anything outside). -/
def Deg {m : Nat} (LT : List Query) (t : Nat) (f : Fn m → Rat) : Prop :=
  ∃ l : List (List Query × (Fn m → Rat)),
    (∀ x ∈ l, x.1.length ≤ t ∧ Free (fun q => q ∈ LT ∧ q ∉ x.1) x.2) ∧ ∀ H, f H = lsum l fun x => x.2 H

def DegS {m d : Nat} (LT : List Query) (t : Nat) (φ : PState m d) : Prop := ∀ w, Deg LT t fun H => φ H w

/-- The part of `φ` that does not depend on the points `S`. -/
noncomputable def PiS {m d : Nat} (S : List Query) (φ : PState m d) : PState m d :=
  fun H w => Es S (fun H' => φ H' w) H

def qsub {d : Nat} (ψ χ : QState d) : QState d := fun w => ψ w - χ w
def qadd {d : Nat} (ψ χ : QState d) : QState d := fun w => ψ w + χ w

/-- A nonnegative quadratic form below the norm, such as the value of a continuation. -/
structure QF {d : Nat} (K : QState d → Rat) : Prop where
  nonneg : ∀ ψ, 0 ≤ K ψ
  le : ∀ ψ, K ψ ≤ qnorm ψ
  tri : ∀ ψ χ, Tri (K (qadd ψ χ)) (K ψ) 1 (K χ)
  neg : ∀ ψ, K (fun w => - ψ w) = K ψ

end Faest
