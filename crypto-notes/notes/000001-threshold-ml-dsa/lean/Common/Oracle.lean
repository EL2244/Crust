import Common.Basic
import Common.Prog
/-! # Oracles and environments

A program gets a distribution on its results once something answers its calls. `lazy` answers them as random oracles,
`fixed` by fixed functions, and `lawWith` by any host with a state. An `Env` packs such a host with its first state, so
that one definition of a game serves the random oracle model, fixed hash functions and anything between. -/
noncomputable section
namespace Common
open Classical Function

section Laws
variable {Z α : Type} {V : Z → Type}
/-- Random oracles: the value at `z` is drawn from `ν z` at the first call, and the table `T` keeps it. -/
def lazy (ν : (z : Z) → PMF (V z)) : Prog Z V α → ((z : Z) → Option (V z)) → PMF α
  | .ret a, _ => .pure a
  | .draw p k, T => p.bind fun b => lazy ν (k b) T
  | .ask z k, T => match T z with
    | some v => lazy ν (k v) T
    | none => (ν z).bind fun v => lazy ν (k v) (update T z (some v))
/-- The distribution of the result when the oracles are the fixed functions `g`. -/
def fixed (g : (z : Z) → V z) : Prog Z V α → PMF α
  | .ret a => .pure a
  | .draw p k => p.bind fun b => fixed g (k b)
  | .ask z k => fixed g (k (g z))
/-- The program draws nothing, so its result is a function of the answers. -/
def NoDraw : Prog Z V α → Prop | .ret _ => True | .draw .. => False | .ask _ k => ∀ v, NoDraw (k v)
/-- Each result of the program, on any answers and after any draws, also those of probability zero, meets `P`. -/
def Leaves (P : α → Prop) : Prog Z V α → Prop
  | .ret a => P a
  | .draw _ k => ∀ b, Leaves P (k b)
  | .ask _ k => ∀ v, Leaves P (k v)
end Laws

section Hosts
variable {Q α σ : Type} {R : Q → Type}
/-- The joint distribution of the result and the host's last state, when the host `h` starts in the state `s`. -/
def lawWith (h : (x : Q) → σ → PMF (R x × σ)) : Prog Q R α → σ → PMF (α × σ)
  | .ret a, s => .pure (a, s)
  | .draw p k, s => p.bind fun b => lawWith h (k b) s
  | .ask x k, s => (h x s).bind fun r => lawWith h (k r.1) r.2
end Hosts

section Private
variable {Z Z' α : Type} {V : Z → Type} {V' : Z' → Type}
/-- Two families of calls as one. -/
abbrev Two (V : Z → Type) (V' : Z' → Type) : Z ⊕ Z' → Type | .inl z => V z | .inr z => V' z
/-- The host that passes calls of the first family on, and answers the second as random oracles of its own. -/
def keeps (ν' : (z : Z') → PMF (V' z)) :
    (c : Z ⊕ Z') → ((z : Z') → Option (V' z)) → Prog Z V (Two V V' c × ((z : Z') → Option (V' z)))
  | .inl z, T => (·, T) <$> call z
  | .inr z, T => match T z with
    | some v => pure (v, T)
    | none => (fun v => (v, update T z (some v))) <$> sample (ν' z)
/-- The program with the calls of the second family answered by private random oracles. -/
def aside (ν' : (z : Z') → PMF (V' z)) (p : Prog (Z ⊕ Z') (Two V V') α) : Prog Z V α :=
  Prod.fst <$> p.serve (keeps ν') fun _ => none
end Private

namespace Law
/-! ## Counts of calls along the paths that can occur

A path here follows draws inside their supports alone. These notions also describe the hosts that may stand between a
quantum adversary and its oracles. -/
variable {Q Q' α σ : Type} {R : Q → Type} {R' : Q' → Type}
/-- On each path the program makes at most `n` calls that `o` marks. -/
def Calls (o : Q → Bool) : Prog Q R α → ℕ → Prop
  | .ret _, _ => True
  | .draw p k, n => ∀ b ∈ p.support, Calls o (k b) n
  | .ask x k, n => (o x).toNat ≤ n ∧ ∀ r, Calls o (k r) (n - (o x).toNat)
/-- The program draws nothing and makes at most `k` calls on each path, all of them marked by `o`. -/
def Plain (o : Q → Bool) : Prog Q R α → ℕ → Prop
  | .ret _, _ => True
  | .draw .., _ => False
  | .ask x f, k => o x ∧ 0 < k ∧ ∀ r, Plain o (f r) (k - 1)
/-- The host answers each oracle call, which `o` marks, by at most `k` calls of oracles below, which `o'` marks. It draws
nothing for it and keeps its state, so the answer can be computed in superposition. -/
def Pointwise (o : Q → Bool) (o' : Q' → Bool) (k : ℕ) (h : (x : Q) → σ → Prog Q' R' (R x × σ)) : Prop :=
  ∀ x s, o x → ∃ f : Prog Q' R' (R x), Plain o' f k ∧ h x s = (·, s) <$> f
/-- On each path the program makes at most `n` marked calls, and its result meets `P` with the count that is left. -/
def Spends (o : Q → Bool) : Prog Q R α → ℕ → (α → ℕ → Prop) → Prop
  | .ret a, n, P => P a n
  | .draw p k, n, P => ∀ b ∈ p.support, Spends o (k b) n P
  | .ask x k, n, P => (o x).toNat ≤ n ∧ ∀ r, Spends o (k r) (n - (o x).toNat) P
/-- While `h` serves the program from the state `s`, its answers to messages make at most `n` calls that `o'` marks. The calls
that `o` marks are oracle calls and no messages, and here they get any answer and leave the state as it was, so the count holds for a run if the host keeps its state at such calls. -/
def Own (o : Q → Bool) (o' : Q' → Bool) (h : (x : Q) → σ → Prog Q' R' (R x × σ)) :
    Prog Q R α → σ → ℕ → Prop
  | .ret _, _, _ => True
  | .draw p k, s, n => ∀ b ∈ p.support, Own o o' h (k b) s n
  | .ask x k, s, n => if o x then ∀ r, Own o o' h (k r) s n else Spends o' (h x s) n fun r m => Own o o' h (k r.1) r.2 m
end Law

/-! ## Environments -/
/-- What answers the calls that a game leaves open: a host with a state, and the distribution of its first state. -/
structure Env (Q : Type) (R : Q → Type) where
  (σ : Type) (start : PMF σ) (answer : (x : Q) → σ → PMF (R x × σ))
namespace Env
variable {Q α : Type} {R : Q → Type}
/-- The distribution of a program's result in the environment. -/
def law (E : Env Q R) (p : Prog Q R α) : PMF α := E.start.bind fun s => (lawWith E.answer p s).map Prod.fst
/-- The probability that the program returns a true proposition. -/
def Pr (E : Env Q R) (p : Prog Q R Prop) : ℝ := (E.law p True).toReal
/-- Random oracles, whose value at `x` has the distribution `ν x`. -/
def random (ν : (x : Q) → PMF (R x)) : Env Q R where
  σ := (x : Q) → Option (R x)
  start := .pure fun _ => none
  answer x T := match T x with
    | some v => .pure (v, T)
    | none => (ν x).map fun v => (v, update T x (some v))
/-- Fixed functions, such as SHAKE256 itself. -/
def fixed (g : (x : Q) → R x) : Env Q R := ⟨Unit, .pure (), fun x _ => .pure (g x, ())⟩
/-- No calls at all. -/
def closed : Env Empty fun _ => Unit := fixed fun _ => ()
end Env

/-! ## The hash of FIPS 204 as a random oracle -/
/-- An answer of the hash `H` of FIPS 204, cut to 256 bytes of output. Each use in verification reads a
prefix of it. The standard's own expansion of keys and nonces reads more, and is no part of this model. -/
abbrev Out := Fin 256 → Fin 256
/-- A program whose calls go to `H` alone. -/
abbrev P := Prog Bytes fun _ => Out
variable {α : Type}
/-- The distribution of the result when `H` is a random oracle: a new input gets a uniform answer, which `T` keeps. -/
def law : P α → (Bytes → Option Out) → PMF α
  | .ret a, _ => .pure a
  | .draw p k, T => p.bind fun b => law (k b) T
  | .ask x k, T => match T x with
    | some o => law (k o) T
    | none => (unif Out).bind fun o => law (k o) (update T x (some o))
/-- The probability of a true result when `H` is a random oracle. It equals `World.rom.Pr` (`Ladder.OlderForms`). -/
def Pr (p : P Prop) : ℝ := (law p (fun _ => none) True).toReal
end Common
