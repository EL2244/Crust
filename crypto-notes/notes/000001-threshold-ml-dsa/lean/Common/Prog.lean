import Mathlib
/-! # Programs with draws and calls

Every party, adversary, game and reduction in this development is a value of one type, `Prog Q R α`: a finite tree
whose nodes draw from a distribution or call the outside world. A call is a value `x : Q`, and its answer has the type
`R x`. Calls stand for queries to a hash function, messages to honest parties and requests to a signing oracle alike.
Running time is no part of a tree: a draw may take any distribution and a step may compute any function, so some program
solves every computational problem. A bound therefore says something only at the reduction that it names, which is
written out as a short definition so that a reader can see its cost. A premise on all programs has content only where it
rests on a count of calls to a random oracle.
Calls are counted by `Prog.Calls`, and the library `Cost` counts steps. -/
noncomputable section
namespace Common
open Classical Finset Function

/-- A program that draws from distributions and makes calls `x : Q`, each answered by a value of `R x`. -/
inductive Prog (Q : Type) (R : Q → Type) (α : Type) : Type 1
  | ret (a : α)
  | draw {β : Type} (p : PMF β) (k : β → Prog Q R α)
  | ask (x : Q) (k : R x → Prog Q R α)
variable {Q Q' α β σ : Type} {R : Q → Type} {R' : Q' → Type}
def Prog.bind : Prog Q R α → (α → Prog Q R β) → Prog Q R β
  | ret a, f => f a
  | draw p k, f => draw p fun b => (k b).bind f
  | ask x k, f => ask x fun r => (k r).bind f
instance : Monad (Prog Q R) := { pure := .ret, bind := Prog.bind }
/-- Makes one call and returns its answer. -/
def call (x : Q) : Prog Q R (R x) := .ask x .ret
/-- Draws one value from the distribution `p`. -/
def sample (p : PMF β) : Prog Q R β := .draw p .ret
/-- The uniform distribution on a finite type. -/
abbrev unif (β : Type) [Fintype β] [Nonempty β] : PMF β := PMF.uniformOfFintype β
/-- Runs `n` actions in order and collects their values. On distributions it gives independent draws. -/
def each {M : Type → Type _} [Monad M] : (n : ℕ) → (Fin n → M β) → M (Fin n → β)
  | 0, _ => pure Fin.elim0
  | n + 1, f => do let a ← f 0; let v ← each n fun i => f i.succ; pure (Fin.cons a v)
/-- On every path the program makes at most `m` calls that `p` marks. -/
def Prog.Calls (p : Q → Bool) : Prog Q R α → ℕ → Prop
  | ret _, _ => True
  | draw _ k, m => ∀ b, (k b).Calls p m
  | ask x k, m => (p x).toNat ≤ m ∧ ∀ r, (k r).Calls p (m - (p x).toNat)
/-- Runs a program with its calls answered by the host `h`, which keeps a state and may make calls of its own. This is
how a game or a reduction runs an adversary: once, from start to end, with no rewinding. -/
def Prog.serve (h : (x : Q) → σ → Prog Q' R' (R x × σ)) : Prog Q R α → σ → Prog Q' R' (α × σ)
  | ret a, s => ret (a, s)
  | draw p k, s => draw p fun b => (k b).serve h s
  | ask x k, s => (h x s).bind fun r => (k r.1).serve h r.2
/-- Answers each call of a program by the program `h`, which keeps no state. -/
def Prog.via (h : (x : Q) → Prog Q' R' (R x)) : Prog Q R α → Prog Q' R' α
  | ret a => ret a
  | draw p k => draw p fun b => (k b).via h
  | ask x k => (h x).bind fun r => (k r).via h
/-- The first value other than `none` among at most `n` runs of `p`: a loop with a bound on its passes. -/
def firstSome (p : Prog Q R (Option α)) : ℕ → Prog Q R (Option α)
  | 0 => pure none
  | n + 1 => do (← p).elim (firstSome p n) fun a => pure (some a)
end Common
