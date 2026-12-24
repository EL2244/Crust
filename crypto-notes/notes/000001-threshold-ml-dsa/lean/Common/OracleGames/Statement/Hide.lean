import Common.OracleGames.Statement.Probe
import Common.Prog
import Common.Oracle
/-! # The game Hide: two hosts whose oracles differ on a hidden set

A host answers messages alike in both worlds. Its answers to calls of the oracle differ only at points of a set, which
the host's state and the oracles below fix, and which may move with messages. The oracles below have independent values,
each by its own distribution, and a player reaches them only through the host. ask and look give the same answer and count
alike, and a relay answers the adversary's calls by asks. The last test may read the state, the set and the oracles below.
names is the chance that a program names a point of the present set in world false. This widens the setting of one-way
to hiding (Ambainis, Hamburg and Unruh, Crypto 2019, Theorem 3) to a host with messages and a set that moves. Hidden bounds
programs of any size, so the set must be hidden statistically. A proof whose set is hidden by an assumption first replaces
the secret by an independent value, or takes the form with an extractor in Quantum.Textbook. -/
noncomputable section
namespace Common.Hide
open Classical Function
variable {Q X Z α : Type} {R : Q → Type} {Y : X → Type} {V : Z → Type}

inductive Call (Q X : Type) | send (x : Q) | ask (p : X) | look (p : X)
abbrev Call.Reply (R : Q → Type) (Y : X → Type) : Call Q X → Type | .send x => R x | .ask p | .look p => Y p
abbrev Player (R : Q → Type) (Y : X → Type) (α : Type) := Prog (Call Q X) (Call.Reply R Y) α
/-- read b answers calls in world b, and hit says whether a point lies in the present set. -/
structure Host (R : Q → Type) (Y : X → Type) (V : Z → Type) where
  (σ : Type) (ν : (z : Z) → PMF (V z)) (start : Prog Z V σ) (send : (x : Q) → σ → Prog Z V (R x × σ))
  (read : Bool → σ → (p : X) → Prog Z V (Y p)) (hit : σ → X → Prog Z V Bool)
variable (C : Host R Y V)
def Host.Ok : Prop := (∀ b s p, NoDraw (C.read b s p)) ∧ (∀ s p, NoDraw (C.hit s p)) ∧
  ∀ g s p, fixed g (C.hit s p) = .pure false → fixed g (C.read true s p) = fixed g (C.read false s p)
def Host.answer (b : Bool) : (x : Call Q X) → C.σ → Prog Z V (x.Reply R Y × C.σ)
  | .send x, s => C.send x s
  | .ask p, s | .look p, s => (·, s) <$> C.read b s p
/-- The chance that the last test out passes in world b. -/
def chance (b : Bool) (D : Player R Y α) (out : α → C.σ → Prog Z V Bool) : ℝ :=
  (lazy C.ν (do let r ← D.serve (C.answer b) (← C.start); out r.1 r.2) (fun _ => none) true).toReal
def names (P : Player R Y (Option X)) : ℝ := chance C false P fun o s => o.elim (pure false) (C.hit s)
/-- No program, with any number of calls and messages, names a point of the set with a chance above μ. So a host that adds
secrets at messages caps them in its own code. -/
def Hidden (μ : ℝ) : Prop := ∀ P, names C P ≤ μ
/-- D up to its call of the oracle number i, counted from 0, whose point it names. -/
def cut : Player R Y α → ℕ → Player R Y (Option X)
  | .ret _, _ => .ret none
  | .draw p k, i => .draw p fun b => cut (k b) i
  | .ask (.send x) k, i => .ask (.send x) fun r => cut (k r) i
  | .ask (.ask p) _, 0 | .ask (.look p) _, 0 => .ret (some p)
  | .ask (.ask p) k, i + 1 => .ask (.ask p) fun y => cut (k y) i
  | .ask (.look p) k, i + 1 => .ask (.look p) fun y => cut (k y) i
/-- The bound for a program that calls the oracle at most n times. With Hidden μ the sum is at most n μ. -/
def Counted : Prop := ∀ (Q X Z α : Type) (R : Q → Type) (Y : X → Type) (V : Z → Type) (C : Host R Y V)
  (D : Player R Y α) out n, C.Ok → Law.Calls (fun x => !x matches .send _) D n →
  |chance C true D out - chance C false D out| ≤ ∑ i ∈ Finset.range n, names C (cut D i)
end Common.Hide
