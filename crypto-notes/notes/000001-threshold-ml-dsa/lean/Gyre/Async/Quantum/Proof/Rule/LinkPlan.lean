import Gyre.Async.Statement.Game.Calls
import Common.OracleGames.Statement.HashChain
import Common.OracleGames.Statement.HidePlain
/-! # The rule Link for handlers that are plain functions of a table

This module models a handler that answers each call as a plain function of a table `τ : X → Y`. For a message, the
handler reads the inputs of a list in turn, beside the inputs that earlier messages read. For a call of an oracle, it
reads at most one input and keeps its state. The module defines the handler with a record of the inputs that messages
read, and the entries of the table at a list of inputs. A bound `Looked` limits the probability that the inputs read
by messages hold a witness or two equal heads. -/
open Common.HashChain
noncomputable section
namespace Common.Link
open Classical
open Gyre.Async.Base (table)
open scoped ENNReal
variable {X Y Q σ α : Type} {R : Q → Type}

/-- A handler that answers calls under a table `τ : X → Y`. Each call `x : Q` has an answer of type `R x`, and the handler
carries a state of type `σ`. The structure also gives the inputs that each call reads, an optional point for each
call, and a predicate `Ok` on states. -/
structure Look (X Y Q : Type) (R : Q → Type) (σ : Type) where
  /-- The handler itself. Under table `τ`, it takes a call `x` and a state, and it returns an answer of type `R x` with
  the next state. -/
  (h : (X → Y) → (x : Q) → σ → R x × σ)
  /-- The list of inputs of the table that the handler reads when it answers call `x` from the given state under table `τ`. -/
  (reads : (X → Y) → Q → σ → List X) (point : Q → Option X)
  (Ok : (X → Y) → (X → Prop) → σ → Prop)
namespace Look
variable (D : Look X Y Q R σ) (o : Q → Bool)
structure Good (part : X → Bool) (w v : ℕ) : Prop where
  still : ∀ τ x s, o x → (D.h τ x s).2 = s
  ask : ∀ τ τ' x s, o x → (∀ y ∈ D.point x, τ' y = τ y) → D.h τ' x s = D.h τ x s
  loc : ∀ U τ τ' x s, ¬ o x → D.Ok τ U s → (∀ y, U y → τ' y = τ y) → (∀ y ∈ D.reads τ x s, τ' y = τ y) →
    D.h τ' x s = D.h τ x s
  ord : ∀ U τ τ' x s j, ¬ o x → D.Ok τ U s → (∀ y, U y → τ' y = τ y) → (∀ y ∈ (D.reads τ x s).take j, τ' y = τ y) →
    (D.reads τ' x s).take (j + 1) = (D.reads τ x s).take (j + 1)
  len : ∀ U τ x s, ¬ o x → D.Ok τ U s → (D.reads τ x s).length ≤ w ∧ ((D.reads τ x s).filter part).length ≤ v
  stay : ∀ U τ τ' s, D.Ok τ U s → (∀ y, U y → τ' y = τ y) → D.Ok τ' U s
  mono : ∀ (U U' : X → Prop) τ s, D.Ok τ U s → (∀ y, U y → U' y) → D.Ok τ U' s
  keep : ∀ U τ x s, ¬ o x → D.Ok τ U s → (∀ y ∈ D.reads τ x s, U y) → D.Ok τ U (D.h τ x s).2
/-- The handler with a record of the inputs that messages read. It returns the answer and next state of `h`. Unless `o x`
holds, it puts the inputs that `reads` lists for the call in front of the record; otherwise it leaves the record
unchanged. -/
def kept (τ : X → Y) (x : Q) (z : σ × List X) : R x × σ × List X :=
  ((D.h τ x z.1).1, (D.h τ x z.1).2, if o x then z.2 else D.reads τ x z.1 ++ z.2)
def Along (S : Finset X) (τ : X → Y) : Prog Q R α → σ → Prop
  | .ret _, _ => True
  | .draw p k, s => ∀ b ∈ p.support, Along S τ (k b) s
  | .ask x k, s => (if o x then ∀ y ∈ D.point x, y ∈ S else ∀ y ∈ D.reads τ x s, y ∈ S) ∧ Along S τ (k (D.h τ x s).1) (D.h τ x s).2
end Look
/-- The entries of the table `τ` at the listed inputs: the finite set of pairs `(y, τ y)` for `y` in `l`. -/
def graph (τ : X → Y) (l : List X) : Finset (X × Y) := (l.map fun y => (y, τ y)).toFinset
def Looked : Prop := ∀ (W X Y T Q σ α : Type) (R : Q → Type) [Fintype Y] [Nonempty Y] [Zero Y] (Γ : Game W X Y T) z
  (D : W → Look X Y Q R σ) o (k : Q → Bool) (a : Prog Q R α) (s : σ) (S : Finset X) (w v n : ℕ) (g : ℝ), Γ.Ok z →
  (∀ ω, (D ω).Good o (fun x => (Γ.part ω x).isSome) w v) → (∀ ω x, ¬ k x → (D ω).point x = none) →
  Resists o k a z (w * n) (v * n) g → Law.Calls (fun c => !o c) a n →
  (∀ ω τ, (D ω).Ok τ (fun _ => False) s) → (∀ ω τ, (D ω).Along o S τ a s) →
  mean Γ.ω (fun ω => mean (unif (S → Y)) fun f => Ahead.val ((D ω).kept o (table S f))
    (fun _ z => ind (Γ.Wins ω (graph (table S f) z.2))) a (s, [])) ≤ .ofReal g
end Common.Link
