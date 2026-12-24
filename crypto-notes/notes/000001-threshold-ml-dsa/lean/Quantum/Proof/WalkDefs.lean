import Quantum.Proof.Compressed.LiftTree
import Common.OracleGames.Statement.ClosedChain
import Common.Prog
/-! # Walks on one uniform function: definitions

These serve the proofs of Collide, HashChain and HashChain with a closed part. -/
noncomputable section
open Classical Finset
namespace Common.Walk
open Compressed
variable {C V B B' B'' : Type} [Fintype C] [Fintype V] [Nonempty V] [Fintype B] [Fintype B'] [Fintype B'']
variable {op : C → Prop} {r r' k : ℕ}

/-- A joint state of a register B and of the function. -/
abbrev St (B C V : Type) := B → (C → V) → ℂ
def ind (A : DB C V → Prop) (D : DB C V) : ℝ := if A D then 1 else 0
/-- The record, with each closed cell marked as well, so that Rate reads open cells alone. -/
def block (op : C → Prop) (Rc : DB C V) : DB C V := fun c => if op c then Rc c else some (Classical.arbitrary V)
/-- The map acts as r layers of width k on open cells, where each layer is any phase of modulus 1. -/
structure Moves (op : C → Prop) (r k : ℕ) (f : St B C V → St B' C V) : Prop where
  norm : ∀ Ψ, nrm (f Ψ) = nrm Ψ
  agrees : ∀ Rc Ψ, Agrees Rc Ψ → Agrees Rc (f Ψ)
  closed : ∀ j Ψ, ¬ op j → ∑ b, rough j (f Ψ b) = ∑ b, rough j (Ψ b)
  thin : ∀ Rc U Ψ, Thin Rc U Ψ → Thin Rc (U + r * k) (f Ψ)
  gain : ∀ (om : DB C V → ℝ) Rc (i U s : ℕ) G Ψ, (∀ D, 0 ≤ om D) → 0 ≤ G → Rate om (block op Rc) s G 0 → Rc.AtMost i →
    i + U + r * k ≤ s → Thin Rc U Ψ → √(pot om Rc (f Ψ)) ≤ √(pot om Rc Ψ) + 2 * r * √k * G * √(nrm Ψ)
/-- The branches of a measured step, side by side. -/
def stack {ι : Type} (f : ι → St B C V → St B C V) (Ψ : St B C V) : St (B × ι) C V := fun b => f b.2 Ψ b.1
/-- The result of a routine with no draw on the function h. -/
def value {A : Type} [Zero A] (h : C → V) : Prog C (fun _ => V) A → A
  | .ret a => a
  | .draw .. => 0
  | .ask c f => value h (f (h c))
/-- The weight, before the call at j, of the databases E + (j, u) with u in L E. -/
def weight (Rc : DB C V) (j : C) (L : DB C V → Set V) (Ψ : St B C V) : ℝ :=
  ∑ b, ∑ E : DB C V, ∑ u, if E j = none ∧ u ∈ L E then ‖comp (angle Rc) (Ψ b) (E.put j u)‖ ^ 2 else 0
/-- A finite run. call is a classical call that is recorded, and step is a measured step with m outcomes that costs r
layers of width k. -/
inductive Run (B C V : Type) : Type
  | stop
  | call (j : C) (next : V → Run B C V)
  | step (r k m : ℕ) (f : Fin m → St B C V → St B C V) (next : Fin m → Run B C V)
/-- Each step is a move. -/
def Run.Sound (op : C → Prop) : Run B C V → Prop
  | .stop => True
  | .call _ next => ∀ v, (next v).Sound op
  | .step r k _ f next => Moves op r k (stack f) ∧ ∀ o, (next o).Sound op
/-- The counts hold on each branch that has weight: c calls in d layers, n recorded calls, m of them at cells that pt marks. -/
def Run.Fit (pt : C → Bool) : Run B C V → St B C V → (c d n m : ℕ) → Prop
  | .stop, _, _, _, _, _ => True
  | .call j next, Ψ, c, d, n, m => Ψ = 0 ∨ (1 ≤ n ∧ (pt j).toNat ≤ m ∧
      ∀ v, (next v).Fit pt (cut j v Ψ) c d (n - 1) (m - (pt j).toNat))
  | .step r k _ f next, Ψ, c, d, n, m => Ψ = 0 ∨ (r * k ≤ c ∧ r ≤ d ∧ ∀ o, (next o).Fit pt (f o Ψ) (c - r * k) (d - r) n m)
/-- The weight of the branches whose record has the property F at the end. -/
def Run.win (F : DB C V → Prop) : Run B C V → St B C V → DB C V → ℝ
  | .stop, Ψ, Rc => ind F Rc * nrm Ψ
  | .call j next, Ψ, Rc => ∑ v, (next v).win F (cut j v Ψ) (Rc.put j v)
  | .step _ _ _ f next, Ψ, Rc => ∑ o, (next o).win F (f o Ψ) Rc
/-- The sum of φ over the first calls of the run. -/
def Run.total (φ : DB C V → C → St B C V → ℝ) : Run B C V → St B C V → DB C V → ℝ
  | .stop, _, _ => 0
  | .call j next, Ψ, Rc => (if Rc j = none then φ Rc j Ψ else 0) + ∑ v, (next v).total φ (cut j v Ψ) (Rc.put j v)
  | .step _ _ _ f next, Ψ, Rc => ∑ o, (next o).total φ (f o Ψ) Rc
/-- The record has at most n cells, and at most m of them are marked. -/
def Small (pt : C → Bool) (n m : ℕ) (Rc : DB C V) : Prop :=
  Rc.AtMost n ∧ Set.encard {c | Rc c ≠ none ∧ pt c} ≤ m
/-- No layer has read a closed cell that is not recorded. -/
def Flat (op : C → Prop) (Rc : DB C V) (Ψ : St B C V) : Prop := ∀ j, ¬ op j → Rc j = none → ∑ b, rough j (Ψ b) = 0
/-- What the walk reads: a set A of databases for each record, the rate G of layers, the gain lam of a first call, and
a cost and a yield in squares. -/
structure Plan (op : C → Prop) (pt : C → Bool) (F : DB C V → Prop) (c n m : ℕ) (A : DB C V → DB C V → Prop)
    (G lam : ℝ) (cost yield : DB C V → C → St B C V → ℝ) : Prop where
  signs : 0 ≤ G ∧ 0 ≤ lam ∧ (∀ Rc j Ψ, 0 ≤ cost Rc j Ψ ∧ 0 ≤ yield Rc j Ψ) ∧ ∀ Rc j, yield Rc j 0 = 0
  start : ¬ A (fun _ => none) fun _ => none
  last : ∀ Rc D, F Rc → Rc.Within D → A Rc D
  rate : ∀ Rc, Small pt n m Rc → Rate (ind (A Rc)) (block op Rc) (c + n) G 0
  call : ∀ Rc j Ψ, Rc j = none → (∀ v, Small pt n m (Rc.put j v)) → Agrees Rc Ψ → Thin Rc c Ψ → Flat op Rc Ψ →
    √(∑ v, pot (ind (A (Rc.put j v))) (Rc.put j v) (cut j v Ψ) + yield Rc j Ψ) ≤
      √(pot (ind (A Rc)) Rc Ψ + cost Rc j Ψ) + lam * √(nrm Ψ)
/-- The start: the function is in uniform superposition and nothing is recorded. -/
def start (ψ : B → ℂ) : St B C V := fun b _ => ψ b
def entries (D : DB C V) : Finset (C × V) := univ.filter fun a => D a.1 = some a.2
variable {T : Type} {c d n m : ℕ} (t : Run B C V) (ψ : B → ℂ)
/-- The chance that the record has the property F, for a uniform function. -/
def Run.chance (F : DB C V → Prop) : ℝ := t.win F (start ψ) (fun _ => none) / Fintype.card (C → V)
def collideRoot (c d n : ℕ) (γ : ℝ) : ℝ := 2 * √(2 * d * c * (c + n) * γ) + n * √((c + n) * γ)
/-- The sum of the gains, with ε for the largest share. -/
def linkGain (z : HashChain.Sizes) (c d n : ℕ) (ε : ℝ) : ℝ :=
  2 * √(d * c) * (√ε + √(((z.R + z.l) * z.ν + 2) * (c + n) * z.γ)) + n * √((z.ν + 1) * (c + n) * z.γ)
def linkRoot (z : HashChain.Sizes) (c d n m : ℕ) (ε : ℝ) : ℝ :=
  linkGain z c d n ε + √(m * ε + 2 * linkGain z c d n ε * √(m * ε))
def closedRoot (c d ν n m : ℕ) (γ ε : ℝ) : ℝ := √(m * (ε + (c + n) * γ)) +
  2 * √(d * c * (2 * (c + n) + ν ^ 2 * m) * γ) + n * √((c + n + ν * m) * γ)
end Common.Walk
