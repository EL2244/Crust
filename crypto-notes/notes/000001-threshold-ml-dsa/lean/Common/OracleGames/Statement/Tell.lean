import Common.OracleGames.Statement.TellPlan
import Common.OracleGames.Statement.TellBoth
import Common.Dist
import Common.Prog
import Common.Tools.Mean
import Common.Oracle
/-! # Two additive rules: values that never show, and keys that open

One-way to hiding moves the root of a chance, so near 1/2 it costs the term c sqrt μ. The two rules here are additive,
with terms of the order c² μ. They are rules on the player, for all hosts that meet their conditions. An oracle may read
the game's state, and a set holds whole stems. Draws are uniform and independent on finite types. In Opens a host with no
secret may stand before the game, many calls may name one address and key, and a call may name none. We know no
published bound of this form that counts depth. -/
noncomputable section
namespace Common.Tell
open Classical Finset
variable {Q Q' Ω σ M α : Type} {R : Q → Type} {R' : Q' → Type}

/-- chance, where an ask gets its answer from O in place of h. -/
def chanceOn [Fintype Ω] [Nonempty Ω] (o : Q → Bool) (h : Ω → (x : Q) → σ → R x × σ) (O : Ω → σ → (x : Q) → R x) (s : σ)
    (D : Player R α) (E : α → Ω → σ → Prop) : ℝ := (mean (unif Ω) fun ω =>
  Ahead.val (fun c s => if asks o c then (O ω s c.2, s) else h ω c.2 s) (fun a s => ind (E a ω s)) D s).toReal
/-- The game h and the event win read z and the state, and never w. The oracle O differs from h on a set S alone, which
holds each call for a share μ of all w at most. The event hit holds at each state for a share γ at most. -/
def Squared (o : Q → Bool) (β : Q → Q) (D : Player R α) (c m : ℝ) : Prop :=
  ∀ (Z W σ : Type) [Fintype Z] [Nonempty Z] [Fintype W] [Nonempty W] (h : Z → (x : Q) → σ → R x × σ)
    (O : Z × W → σ → (x : Q) → R x) (S : Z × W → σ → Q → Prop) (hit : Z × W → σ → Prop) s (win : α → Z → σ → Prop)
    (μ γ : ℝ), 0 ≤ μ → (∀ y s x, ¬ S y s x → O y s x = (h y.1 x s).1) → (∀ y s x, S y s (β x) ↔ S y s x) →
    (∀ z s x, (#{w | S (z, w) s x} : ℝ) ≤ μ * Fintype.card W) → (∀ z s, (#{w | hit (z, w) s} : ℝ) ≤ γ * Fintype.card W) →
    chanceOn o (fun y => h y.1) O s D (fun a y s => win a y.1 s ∨ hit y s) ≤ chance o h s D win + sq c m μ γ
/-- The two games of Opens. A call names at most one address j with a key. The draws are public data z, secrets y, which
hold a cell for each address, and a key for each address. The state is the list of classical calls. -/
structure Opening (R : Q → Type) (Z Y J K C : Type) where
  (names : Q → Option (J × K)) (cell : Y → J → C) (read : (x : Q) → C → R x) (table : Z → List Q → (x : Q) → R x)
  (shown : List Q → Set J) (safe : List Q → Set J → Prop)
  (answer : Bool → Z → Y → (J → Option K) → List Q → (x : Q) → R x)
namespace Opening
variable {Z Y J K C : Type} (G : Opening R Z Y J K C)
/-- The keys that the calls xs have shown. -/
def keys (k : J → K) (xs : List Q) (j : J) : Option K := if j ∈ G.shown xs then some (k j) else none
/-- A classical call reads the secrets and the shown keys. -/
def step (b : Bool) (w : Z × Y × (J → K)) (x : Q) (xs : List Q) : R x × List Q :=
  (G.answer b w.1 w.2.1 (G.keys w.2.2 (x :: xs)) xs x, x :: xs)
/-- An ask reads the cell of its address at the true key, and else the table. -/
def oracle (w : Z × Y × (J → K)) (xs : List Q) (x : Q) : R x :=
  ((G.names x).filter fun a => a.2 = w.2.2 a.1).elim (G.table w.1 xs x) fun a => G.read x (G.cell w.2.1 a.1)
/-- The shown set only grows. The safe sets hold the shown set and all subsets of their members, and they only shrink.
On each path and safe set a one-to-one map of the secrets keeps the cells of the set and matches the answers of the
two games. -/
def Law : Prop := (∀ x xs, G.shown xs ⊆ G.shown (x :: xs)) ∧ (∀ xs, G.safe xs (G.shown xs)) ∧
  (∀ xs Θ Θ', Θ' ⊆ Θ → G.safe xs Θ → G.safe xs Θ') ∧ (∀ x xs Θ, G.safe (x :: xs) Θ → G.safe xs Θ) ∧
  ∀ z k xs Θ, G.safe xs Θ → ∃ Ψ : Y → Y, Function.Injective Ψ ∧ ∀ y, (∀ j ∈ Θ, G.cell (Ψ y) j = G.cell y j) ∧
    ∀ x ys, x :: ys <:+ xs → (G.step true (z, Ψ y, k) x ys).1 = (G.step false (z, y, k) x ys).1
end Opening
/-- The first call of a program, if it starts with one. -/
def firstCall : Coin.Prog Q R α → Option Q | .ask x _ => some x | _ => none
/-- The two games are close for the player behind each host an under which calls with one stem name one address and key. -/
def Opens (o : Q → Bool) (β : Q → Q) (D : Player R α) (c m : ℝ) : Prop :=
  ∀ (Q' M Z Y J K C : Type) (R' : Q' → Type) [Fintype Z] [Nonempty Z] [Fintype Y] [Nonempty Y] [Fintype J] [Fintype K]
    [Nonempty K] o' (an : (x : Q) → M → Coin.Prog Q' R' (R x × M)) m₀ (G : Opening R' Z Y J K C)
    (win : α × M → List Q' → Prop), Passes o o' an →
    (∀ x s, o x → (firstCall (an (β x) s)).bind G.names = (firstCall (an x s)).bind G.names) → G.Law →
    let Pr b := chanceOn o' (G.step b) G.oracle [] (via o an D m₀) fun a _ => win a
    |Pr true - Pr false| ≤ (4 * c ^ 2 + m) / Fintype.card K
/-- The premise on asks of the additive claims. -/
def Tells (o : Q → Bool) (D : Player R α) (c m : ℝ) (β : Q → Q := id) : Prop :=
  Resists o D c m β ∧ Squared o β D c m ∧ Opens o β D c m
end Common.Tell
