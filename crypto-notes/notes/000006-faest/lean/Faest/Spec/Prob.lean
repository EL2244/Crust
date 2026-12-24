/-!
# Probabilistic programs with oracles

A program is a finite tree. It may flip a uniform die with `n+1` faces, or ask an oracle a query.
Computation between these steps is unbounded: adversaries are restricted only by query counts.
-/
namespace Faest

/-- An oracle interface: the queries, and the type of the answer to each. -/
structure Sig where
  Q : Type
  R : Q → Type

/-- No oracles. -/
def Sig.empty : Sig := ⟨Empty, fun e => nomatch e⟩

inductive Prog (S : Sig) (α : Type) : Type where
  | pure (a : α)
  | unif (n : Nat) (k : Fin (n + 1) → Prog S α)
  | query (q : S.Q) (k : S.R q → Prog S α)

namespace Prog
variable {S S' : Sig} {α β σ : Type}

def bind : Prog S α → (α → Prog S β) → Prog S β
  | pure a, f => f a
  | unif n k, f => unif n fun i => bind (k i) f
  | query q k, f => query q fun r => bind (k r) f

instance : Monad (Prog S) where
  pure := Prog.pure
  bind := Prog.bind

/-- Ask one query. -/
def ask (q : S.Q) : Prog S (S.R q) := query q pure

/-- A uniform `n`-bit string. -/
def bits (n : Nat) : Prog S (BitVec n) := unif (2 ^ n - 1) fun i => pure (BitVec.ofNat n i.val)

/-- Run `f` on each element, left to right. -/
def mapList (f : α → Prog S β) : List α → Prog S (List β)
  | [] => pure []
  | a :: as => (f a).bind fun b => (mapList f as).bind fun bs => pure (b :: bs)

/-- `m` independent runs of `p`. -/
def vec (p : Prog S α) : (m : Nat) → Prog S (Vector α m)
  | 0 => pure #v[]
  | m + 1 => (vec p m).bind fun v => p.bind fun a => pure (v.push a)

/-- Answer every query of a program by a stateful handler, which may itself use oracles `S'`. -/
def simulate (h : (q : S.Q) → σ → Prog S' (S.R q × σ)) : Prog S α → σ → Prog S' (α × σ)
  | pure a, s => pure (a, s)
  | unif n k, s => unif n fun i => simulate h (k i) s
  | query q k, s => (h q s).bind fun rs => simulate h (k rs.1) rs.2

/-- Translate the queries of a program into another interface, one query for one query. -/
def lift (g : (q : S.Q) → Prog S' (S.R q)) : Prog S α → Prog S' α
  | pure a => pure a
  | unif n k => unif n fun i => lift g (k i)
  | query q k => (g q).bind fun r => lift g (k r)

/-- On every path, the program makes at most `n` queries that satisfy `p`. -/
def AtMost (p : S.Q → Bool) : Prog S α → Nat → Prop
  | pure _, _ => True
  | unif _ k, n => ∀ i, AtMost p (k i) n
  | query q k, n => if p q then 1 ≤ n ∧ ∀ r, AtMost p (k r) (n - 1) else ∀ r, AtMost p (k r) n

/-- `f 0 + … + f (n-1)`. -/
def sumFin : (n : Nat) → (Fin n → Rat) → Rat
  | 0, _ => 0
  | n + 1, f => sumFin n (fun i => f i.castSucc) + f (Fin.last n)

/-- Expected value of `f` on the output of a program without oracles. -/
def expect : Prog Sig.empty α → (α → Rat) → Rat
  | pure a, f => f a
  | unif n k, f => sumFin (n + 1) (fun i => expect (k i) f) / ((n + 1 : Nat) : Rat)
  | query q _, _ => nomatch q

/-- Probability that a program without oracles outputs `true`. -/
def prob (p : Prog Sig.empty Bool) : Rat := p.expect fun b => if b then 1 else 0

end Prog

/-! ## The random oracle

FAEST instantiates all its hash functions with SHAKE and a trailing domain byte. We model
`(tag, input) ↦ SHAKE(input ‖ tag)` as one random function with `m`-bit outputs; each use keeps
a prefix, as with an extendable-output function. Inputs are bit strings. -/

abbrev Bits := List Bool

inductive Tag where
  | H0 | H1 | H20 | H21 | H22 | H23 | H3 | H4 | H5
  /-- used only by FAEST′ -/
  | H7 | Hlbl
  deriving DecidableEq, Repr

structure Query where
  tag : Tag
  inp : Bits
  deriving DecidableEq

abbrev RO (m : Nat) : Sig := ⟨Query, fun _ => BitVec m⟩

/-- The points sampled so far, newest first. -/
abbrev Cache (m : Nat) := List (Query × BitVec m)

/-- Lazy sampling. -/
def lazyRO {m : Nat} (q : Query) (c : Cache m) : Prog Sig.empty (BitVec m × Cache m) :=
  match c.lookup q with
  | some a => .pure (a, c)
  | none => (Prog.bits m).bind fun a => .pure (a, (q, a) :: c)

/-- Probability that a program with access to a random oracle outputs `true`. -/
def probROM {m : Nat} (p : Prog (RO m) Bool) : Rat :=
  ((p.simulate lazyRO []).bind fun r => .pure r.1).prob

end Faest
