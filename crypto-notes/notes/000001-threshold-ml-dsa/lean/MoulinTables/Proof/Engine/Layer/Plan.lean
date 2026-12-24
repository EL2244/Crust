import MoulinTables.Statement.Engine.Opened
import Common.Tools.Coupled

/-! # Pads and draws from keys: the two general steps -/
noncomputable section
namespace MoulinTables.Layer
open Finset Function Classical Common SeedEngine SeedEngine.Setting SeedEngine.Specified Opened
open scoped ENNReal

/-! ## The world behind the layer -/
section World
variable {G : Setting} [G.Chosen] (V : Build G) (x₀ : V.S.Other) (S : Finset G.H)
instance : Fintype (V.S.long.Out x₀) := V.S.long.out x₀
instance : Nonempty (V.S.long.Out x₀) := V.S.long.out' x₀
/-- The answer to a read, where `κ` holds the streams of hidden keys under the label `x₀` and `D` the parties that have drawn a salt. -/
def shown (κ : G.KeyName → V.S.long.Out x₀) (D : Set G.H) (j : G.H) (a : G.KeyName) (x : V.S.Other) (r : Option (V.S.long.Out x)) :
    Option (V.S.long.Out x) :=
  if h : x₀ = x ∧ a ∈ hiddenKeys {G.plus} then (if j ∈ D ∧ Has j a then some (h.1 ▸ κ a) else r.map fun _ => h.1 ▸ κ a) else r
/-- Hands each call on. It notes who has drawn a salt, answers these reads from `κ`, and shows a result only after all parties of `S` have drawn. -/
def shield (κ : G.KeyName → V.S.long.Out x₀) : (c : V.Call) → Set G.H → V.Game (c.Ans V.O.Ans × Set G.H)
  | .inl (.inr (.draw j z)), D => (fun g : Option G.Dg => (g, if g.isSome then insert j D else D)) <$> V.top (.draw j z)
  | .inl (.inr (.stream j a x)), D => (fun r => (shown V x₀ κ D j a x r, D)) <$> V.top (.stream j a x)
  | .inl (.inr (.run (.result j n))), D => (fun r : Option G.Result => (if ↑S ⊆ D then r else none, D)) <$> V.top (.run (.result j n))
  | c, D => (·, D) <$> call (R := Outer.Ans V.O.Ans) c
def shielded {α : Type} (κ : G.KeyName → V.S.long.Out x₀) (A : V.Game α) : V.Game α := Prod.fst <$> A.serve (shield V x₀ S κ) ∅
end World
/-- The late world behind the layer is one host, under which the shield with a uniform table changes nothing. -/
def Shields : Prop := ∀ (G : Setting) [G.Chosen] (V : Build G) (X : G.Profile) (M : G.Program → G.Matching) (x₀ : V.S.Other) (S : Finset G.H),
  (∀ x y, X.parse x = some y → ∀ j ∈ S, j ∈ y.prog.targets ∧ j ∉ G.corrupt) →
  ∃ W : Env V.Call (Outer.Ans V.O.Ans), ∀ A : V.Game Prop, late X M (opened V.T X V.I M V.O.opens V.O.simulator A) =
    (mean (unif (G.KeyName → V.S.long.Out x₀)) fun κ => W.law (shielded V x₀ S κ A) True).toReal

/-! ## Cells under hidden keys and under fresh bytes -/
/-- A family of random oracles. Some inputs are cells under a key, with a label that names this key, some are cells under fresh bytes, which give a short seed and a spare value, some are the streams of short seeds, and some are tables.
A table has an entry for each of its labels and a spare value for each of its draws. -/
structure Scheme where
  (A : Type) (V : A → Type) (ν : (z : A) → PMF (V z))
  (I K Fresh Short Use Out Spare T : Type) [i : Fintype I] [k : Fintype K] [k' : Nonempty K] [fresh : Fintype Fresh] [fresh' : Nonempty Fresh]
  [shorts : Fintype Short] [shorts' : Nonempty Short] [spares : Fintype Spare] [spares' : Nonempty Spare]
  (Co Cj : T → Type) [co : ∀ t, Fintype (Co t)] [cj : ∀ t, Fintype (Cj t)]
  Msg : (Σ t, Co t) → Type
  [msg : ∀ l, Fintype (Msg l)] [msg' : ∀ l, Nonempty (Msg l)]
  (ix : (Σ t, Co t) → I) (weight : (Σ t, Co t) → ℕ)
  (cell : K → (Σ t, Co t) → A) (read : ∀ k l, V (cell k l) → Msg l)
  (seed : Fresh → (Σ t, Cj t) → A) (first : ∀ x j, V (seed x j) → Short × Spare)
  (stream : Short → A) (out : ∀ s, V (stream s) → Use → Out) (noise : Use → PMF Out)
  (table : T → A) (pick : ∀ t, V (table t) → (c : Co t) → Msg ⟨t, c⟩) (spare : ∀ t, V (table t) → Cj t → Spare)
attribute [instance] Scheme.i Scheme.k Scheme.k' Scheme.fresh Scheme.fresh' Scheme.shorts Scheme.shorts' Scheme.spares Scheme.spares' Scheme.co Scheme.cj Scheme.msg Scheme.msg'
namespace Scheme
variable (B : Scheme)
structure Ok (δ : ℝ) : Prop where
  pos : 0 ≤ δ
  apart : Injective (Sum.elim (uncurry B.cell) (Sum.elim (uncurry B.seed) (Sum.elim B.stream B.table)))
  reads : ∀ k l, statDist ((B.ν (B.cell k l)).map (B.read k l)) (unif _) ≤ B.weight l * δ
  firsts : ∀ x j, statDist ((B.ν (B.seed x j)).map (B.first x j)) (unif _) ≤ δ
  outs : ∀ s u, statDist ((B.ν (B.stream s)).map (B.out s · u)) (B.noise u) ≤ δ
  tables : ∀ t, (B.ν (B.table t)).map (fun v => (B.pick t v, B.spare t v)) = unif _
/-- What honest code asks: the value under a label, or a draw. -/
abbrev Want := (Σ t, B.Co t) ⊕ (Σ t, B.Cj t) × B.Use
abbrev Want.Ans : B.Want → Type := Two B.Msg fun _ => B.Out × B.Spare
abbrev Code := Prog (B.A ⊕ B.Want) (Two B.V (Want.Ans B))
/-- The answers from the cells, for the keys `κ`. -/
def real (κ : B.I → B.K) : (c : B.A ⊕ B.Want) → Prog B.A B.V (Two B.V (Want.Ans B) c)
  | .inl z => call z
  | .inr (.inl l) => B.read _ l <$> call (B.cell (κ (B.ix l)) l)
  | .inr (.inr (j, u)) => do
    let x ← sample (unif B.Fresh); let r := B.first x j (← call (B.seed x j))
    (fun w => (B.out r.1 w u, r.2)) <$> call (B.stream r.1)
/-- The answers from the tables. -/
def ideal : (c : B.A ⊕ B.Want) → Prog B.A B.V (Two B.V (Want.Ans B) c)
  | .inl z => call z
  | .inr (.inl l) => (B.pick l.1 · l.2) <$> call (B.table l.1)
  | .inr (.inr (j, u)) => do let y ← sample (B.noise u); (fun v => (y, B.spare j.1 v j.2)) <$> call (B.table j.1)
variable {B} in
/-- Each index is drawn once at most, and none of `U` is drawn. -/
def Once {α : Type} : B.Code α → Set (Σ t, B.Cj t) → Prop
  | .ret _, _ => True
  | .draw _ k, U => ∀ b, Once (k b) U
  | .ask (.inr (.inr (j, _))) k, U => j ∉ U ∧ ∀ r, Once (k r) (insert j U)
  | .ask _ k, U => ∀ r, Once (k r) U
def onTable : B.A ⊕ B.Want → Bool | .inl z => decide (z ∈ Set.range B.table) | _ => false
def onCell : B.A ⊕ B.Want → Bool | .inl z => decide (z ∈ Set.range (uncurry B.cell) ∨ z ∈ Set.range (uncurry B.seed) ∨ z ∈ Set.range B.stream) | _ => false
def price : B.A ⊕ B.Want → ℕ | .inl _ => 0 | .inr (.inl l) => B.weight l | .inr (.inr _) => 2
def draws : B.A ⊕ B.Want → Bool | .inr (.inr _) => true | _ => false
end Scheme
/-- Cells under hidden keys and fresh bytes serve as the tables and the draws do. -/
def Keyless : Prop := ∀ (B : Scheme) (δ : ℝ), B.Ok δ → ∀ (D : B.Code Prop) (q d m : ℕ), D.Calls B.onTable 0 → D.Calls B.onCell q → D.Calls B.draws d →
  D.Spent B.price m → Scheme.Once D ∅ → (mean (unif (B.I → B.K)) fun κ => lazy B.ν (D.via (B.real κ)) (fun _ => none) True) ≤
    lazy B.ν (D.via B.ideal) (fun _ => none) True + .ofReal (q / Fintype.card B.K + q / Fintype.card B.Fresh + (q + d) * d / Fintype.card B.Short + m * δ)

end MoulinTables.Layer
