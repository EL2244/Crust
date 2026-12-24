import Freshet.Proof.Views.NotarizeT
/-! # Two locks: what holds along a run while the flag is down

For the target key `κ` and its share `b` drawn before the run, `Good` collects the facts of the game's state and table
that the steps of the follow lemma use. `Inv` holds of every state of a run of `hostPre`: either the flag is up, or the
state is good. -/
noncomputable section
namespace Freshet.Views
open Common ShortLived Classical Finset Function
open scoped ENNReal

variable {St : Setting}

/-- **The facts that the steps use**, on a state whose flag is down. -/
structure Good (a : Rho × Mat) (κ : ℕ) (b : Pair) (s : State St) (T : PTab St) : Prop where
  /-- The bindings and pads of the target's views do not change as the table grows. -/
  settled : Settled a κ s T
  /-- Every vote stands on its party's table and its view's polynomials. -/
  stand : VotesStand s
  /-- Honest notarize votes on one digest of a view share block and table. -/
  consistent : Consistent s
  /-- The target key holds the share drawn before the run. -/
  share : ∀ k, s.keys κ = some k → k.s = b
  /-- Before the target key is fixed, nothing of it stands. -/
  noKey : s.keys κ = none → NoneOf κ s
  /-- Before the target's table is shown, no vote stands in its views. -/
  noTable : (∀ n, s.nonces κ n = none) → ∀ i v, v / St.L = κ → s.v1 i v = none ∧ s.v3 i v = none
  /-- Every party's table has rising numbers. -/
  rising : ∀ i κ' tab ent, s.tabs i κ' = some (tab, ent) → Rising ent
  /-- A party's table of the target stands on the fixed key and all its shown nonces. -/
  tabsShown : ∀ i tab ent, s.tabs i κ = some (tab, ent) → (s.keys κ).isSome ∧ ∀ n < St.L, (s.nonces κ n).isSome
  /-- The nonces of the target are shown together. -/
  together : ∀ n, (s.nonces κ n).isSome → ∀ m < St.L, (s.nonces κ m).isSome
  /-- The multipliers of every honest notarize vote's digest are in the table. -/
  mults : ∀ j v M dig c, j ∉ St.C → s.v1 j v = some (M, dig, c) → T (.g (.mult dig)) ≠ none
  /-- The pad of every honest finalize vote in a view of the target is in the table. -/
  pads : ∀ j v M, v / St.L = κ → j ∉ St.C → s.v3 j v = some M → padOf s T j v ≠ none
  /-- Every honest finalize vote in a view of the target is on its view's bound block. -/
  bound : ∀ j v M, v / St.L = κ → j ∉ St.C → s.v3 j v = some M → ∃ n bd, bindingOf a s T v = some (n, bd) ∧ St.block (v / St.L) bd.msg = M
  /-- An honest notarize vote is on a block of its view. -/
  views : ∀ i v M d c, s.v1 i v = some (M, d, c) → St.view M = v
  /-- An honest finalize vote in a view of the target stands on the table of the honest notarize votes on the view's
  full digest. -/
  v3tab : ∀ j w M M' d q, w / St.L = κ → j ∉ St.C → s.v3 j w = some M → fullOf s w = some (M', d, q) →
    s.tabs j (w / St.L) = s.tabs q (w / St.L)
  /-- A pending pad point belongs to one honest finalize vote of the target. -/
  padOne : ∀ j j' w w' M' M'' z, w / St.L = κ → w' / St.L = κ → j ∉ St.C → j' ∉ St.C → s.v3 j w = some M' →
    ¬ Opened s w M' → s.v3 j' w' = some M'' → padPoint s T j w = some z → padPoint s T j' w' = some z → j = j' ∧ w = w'
  /-- Two views of the target bind two slots. -/
  slots : ∀ v₁ v₂ n bd₁ bd₂, v₁ / St.L = κ → v₂ / St.L = κ → bindingOf a s T v₁ = some (n, bd₁) →
    bindingOf a s T v₂ = some (n, bd₂) → v₁ = v₂

/-- **The invariant**: the flag is up, or the state is good. -/
def Inv (a : Rho × Mat) (κ : ℕ) (b : Pair) (j : J1 St) : Prop := j.2.2 ∨ Good a κ b j.1 j.2.1
end Freshet.Views
