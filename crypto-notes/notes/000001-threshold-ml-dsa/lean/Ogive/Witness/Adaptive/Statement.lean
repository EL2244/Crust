import Ogive.Statement.Adaptive
import Ogive.Witness.Statement
/-! # Witnesses for the adaptive games -/
noncomputable section
namespace Ogive.Witness.Adaptive
open Classical Function Common

/-- **The games can be played with nobody corrupt.** The honest coordinators sign on dealt kits. The proof plays a toy setting where each drawn piece is zero. The party u of the setting lies outside the set, so all
parties of the set have answered the list. -/
def Played : Prop :=
  (∃ (Γ : Setting) (S : Three.Seats Γ), (∀ p, S p ≠ Γ.u) ∧
    0 < (Three.Adaptive.game fun bad log msg => bad = none ∧ Signed log msg).chance fun a => (three S 3 1 a).via Three.Adaptive.lift) ∧
  ∃ (Γ : Setting) (S : Pairs.Seats false Γ), (∀ p, S p ≠ Γ.u) ∧
    0 < (Pairs.Adaptive.game fun bad log msg => bad = none ∧ Signed log msg).chance fun a => (pairs S 2 1 a).via Pairs.Adaptive.lift
/-- **The games can be won:** if the piece is always zero and passes the key check, the forger wins each run. -/
def Won : Prop := ∀ Γ : Setting, Γ.D.piece = pure (some 0) →
  (Γ.ρ.Passes 0 → 1 ≤ (Three.Adaptive.game Adaptive.Unopened).chance (Three.Adaptive.early (forger (Γ := Γ) (.deal 0)))) ∧
  ∀ slots, Γ.ρ.Checked 0 → 1 ≤ (Pairs.Adaptive.game Adaptive.Unopened).chance (Pairs.Adaptive.early (forger (f := .pairs slots) (Γ := Γ) (.deal 0)))
/-- The table that the adversary reads for the party i after its corruption. -/
def after {f : Form} {Γ : Setting} (g : (z : Ora f Γ) → z.Ans) (i : Γ.Party) (z : Ora f (Γ.beside i)) : z.Ans :=
  Adaptive.read z (Ora.seen (Γ := Γ.beside i) Γ.u z (Hop.eval g (Adaptive.shown (some i) (Ora.recast (Γ := Γ.beside i) Γ.u z))))
section
open Three.Adaptive
/-- From the secret y and its own calls, the adversary gets the reply and the keeper of the party i for each request, and what i keeps of each tossed pool. -/
def Acts₃ {Γ : Setting} (g : (z : Ora .three Γ) → z.Ans) (a : Rho × Mat) (x : Γ.Party → Option Pair) (σ : State Γ) (i : Γ.Party) (y : Secret i) : Prop :=
  (∀ m, Asks m → party m = i → let r := Hop.eval g (answer a x (.move m) σ)
    let r' := Hop.eval (after g i) (alone (Γ := Γ.beside i) a y.key y.keeper (m.recast i)); r.1 = m.back i r'.1 ∧ r.2.keepers i = r'.2.1) ∧
  ∀ pid S J J' toss z, σ.making pid = some ⟨S, J, J', some (toss, z)⟩ → ∃ z' ∈ y.kits pid, ∀ k, keep i pid k (some ⟨S, J, J', some (toss, z')⟩) = keep i pid k (σ.making pid)
end
section
open Pairs.Adaptive
def Acts₄ {slots : Bool} {Γ : Setting} (g : (z : Ora (.pairs slots) Γ) → z.Ans) (a : Rho × Mat) (x : Fin 2 → Option Pair) (σ : State slots Γ) (i : Γ.Party)
    (y : Secret slots i) : Prop :=
  ∀ m, Asks m → party m = i → let r := Hop.eval g (answer a x (.move m) σ)
    let r' := Hop.eval (after g i) (alone (Γ := Γ.beside i) a y.key σ.attempts y.keeper (m.recast i)); r.1 = m.back i r'.1 ∧ r.2.keepers i = r'.2.1
end
/-- **A late corruption shows all that the party needs.** At each table and in each state with nobody corrupt, the adversary can act for the party from its secret. -/
def Late : Prop := ∀ Γ : Setting,
  (∀ g a x (σ : Three.Adaptive.State Γ) i, σ.bad = none → ∃ y ∈ (Hop.eval g (Three.Adaptive.answer a x (.corrupt i) σ)).1, Acts₃ g a x σ i y) ∧
  ∀ slots g a x (σ : Pairs.Adaptive.State slots Γ) i, σ.bad = none → ∃ y ∈ (Hop.eval g (Pairs.Adaptive.answer a x (.corrupt i) σ)).1, Acts₄ g a x σ i y
/-- The control: in some state, no secret with an empty keeper does so. -/
def LateNeeds : Prop := ∀ (Γ : Setting) (i : Γ.Party),
  (∀ g a x, ∃ σ : Three.Adaptive.State Γ, σ.bad = none ∧ ∀ key kits, ¬ Acts₃ g a x σ i ⟨key, .empty, kits⟩) ∧
  ∀ slots g a x, ∃ σ : Pairs.Adaptive.State slots Γ, σ.bad = none ∧ ∀ key runs, ¬ Acts₄ g a x σ i ⟨key, .empty, runs⟩
/-- **What two parties hold gives the key:** any two among three signers, and one of each team among two pairs. -/
def TwoShow : Prop := ∀ (Γ : Setting) (A : Mat) (i j : Γ.Party),
  (∀ s, i ≠ j → update (Three.Adaptive.held A i s) i (Three.Adaptive.held A j s i) = s) ∧
  ∀ s, i ∈ Γ.team → j ∉ Γ.team → ![Pairs.Adaptive.held A i s 0, Pairs.Adaptive.held A j s 1] = s
end Ogive.Witness.Adaptive
