import Ml87.Glaze.Centred.Proof.Plants.Machine
-- A copy of `Glaze.Centred.Proof.Plants.Plan` at the constants of ML-DSA-87.
/-! # The hops from key generation in five rounds to shifted deals -/
noncomputable section
namespace Glaze.Game.Generated.Plants
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest OnEngine Named
open Finset hiding image
open Gyre.Links (Primitives closed Nil)
open scoped ENNReal
variable {Γ : Setting} {π : Primitives} {D : Draws Γ.Δ Γ.R} {R R₀ : ℕ} {α : Type}
variable (test : ℕ → Pair → Prop) (C : Finset (Party Γ.ρ)) (U : PieceSet Γ.ρ) (n : Numbers) (Qr : ℕ)

/-! ## The run -/
variable (D R) in
abbrev Outer := Configs D R × Tab (Hashes₇ Γ)
/-- The game with `R` deals over its oracles. -/
def outside (X : Fin R → Full Γ) : (x : Ext D R) → Outer D R → PMF (x.Ans × Outer D R)
  | .inl x, s => (lawWith (ro laws₇) (offering test C n Qr (fun k => (X k).1) x s.1) s.2).map fun r => (r.1.1, r.1.2, r.2)
  | .inr x, s => (lawWith (ro laws₇) ((signing D).verdict (model₇ D n.Qa n.Qs Qr) test C (X x.1).1.2.1 x.2 (s.1 x.1)) s.2).map fun r => (r.1, s.1, r.2)
variable (π D R R₀) in
abbrev State := Mach π D R × Safe π Γ R₀ × Outer D R
/-- The host below the machine, with the safe at level `k`. -/
abbrev under (k : ℕ) (z : Stock Γ π R₀) (u : Link Γ R₀ → Shared32) (X : Fin R → Full Γ) := world C k z u (outside (D := D) test C n Qr X)
/-- The machine at level `j` over the safe at level `k`. -/
def joint (j k : ℕ) (z : Stock Γ π R₀) (u : Link Γ R₀ → Shared32) (X : Fin R → Full Γ) : Host (Inner.Ans (π := π) (Γ := Γ)) (State π D R R₀) :=
  atop (under test C n Qr k z u X) (machine test C U n Qr j z X)
/-- The host that ends the run with the verdict true once `P` holds. -/
def alarmed {Q σ : Type} {V : Q → Type} (P : σ → Prop) (h : Host V σ) : Host V σ := fun x s =>
  (h x s).map (Sum.elim .inl fun r => if P r.2 then .inl true else .inr r)
variable (D R) in
def start (z : Stock Γ π R₀) : State π D R R₀ := ({ register := { keys := z.public } }, ({}, fun _ => none), fun _ => none, fun _ => none)
def early₁ (b : Bool) : ℝ≥0∞ := ind b
/-- The chance of the verdict true, over the deals. -/
def worth (z : Stock Γ π R₀) (h : (Fin R → Full Γ) → Host (Inner.Ans (π := π) (Γ := Γ)) (State π D R R₀)) (p : Caller π Γ) : ℝ≥0∞ :=
  mean (each R fun _ => fullDraw C) fun X => val (h X) early₁ p (fun r => ind r.1) (start D R z)
variable (R R₀) in
def chance (j k : ℕ) (A : Adversary (scheme₅ π D test) (Claimed π Γ)) : ℝ≥0∞ := mean (Env.closed.law (stock Γ π R₀)) fun z => mean (Common.unif _) fun u =>
  worth C z (joint (D := D) (R := R) test C U n Qr j k z u) (caller R R₀ test C n Qr A z)

/-! ## Digests -/
def digestAt (T : Tab (Low.Ans (π := π) (Γ := Γ) (R₀ := R₀))) : Ora₅ π Γ.ρ → Option Dig
  | .coin l c => T (.pub (.coin l c)) | .view v => T (.pub (.view v)) | .commit s l x => T (.pub (.commit s l x))
  | .list s v => T (.pub (.list s v)) | .id x => T (.pub (.id x)) | _ => none
/-- No two points have one digest, no digest that was taken at a corrupt place gets a late preimage, no first digest came twice, and no test under agree passed on a value that had not gone out. -/
structure Sound (s : State π D R R₀) : Prop where
  apart : ∀ y y' d, digestAt s.2.1.2 y = some d → digestAt s.2.1.2 y' = some d → y = y'
  coins : ∀ sid, s.1.number sid ≠ none → ∀ l ∈ C, ∀ i, ∀ y ∈ s.1.opened sid i, ∀ c, s.2.1.2 (.pub (.coin l c)) = some (y.2.cms l) → c = s.1.coins sid l
  echo : ∀ sid, ∀ e ∈ s.1.echo sid, ∀ l ∈ C, ∀ x, s.2.1.2 (.pub (.commit sid l x)) = some (e.1 l) → x = e.2 l
  once : ¬ s.1.twice
  sent : ¬ s.1.forged

/-! ## The hops -/
/-- The bound on all calls. -/
def calls (n : Numbers) (N : ℕ) : ℕ := n.q + 2 ^ (N + 3) * (n.qM + 1)
/-- A claim for the game itself. -/
def Games (claim : ∀ (Γ : Setting) π (D : Draws Γ.Δ Γ.R) test (_ : Finset (Party Γ.ρ)) (_ : PieceSet Γ.ρ) (_ : Numbers) (_Qr _R _R₀ : ℕ)
    (_ : Adversary (scheme₅ π D test) (Claimed π Γ)), Prop) : Prop :=
  ∀ Γ π D test C U n Qr R R₀ A, Γ.ρ ∈ rows → Γ.ρ.T < Γ.ρ.N → Unweighted Γ.Δ → C ⊆ U.1 → Counted₅ n A → claim Γ π D test C U n Qr R R₀ A
/-- A claim for all callers that cost at most `Q`, over the safe at level 5. -/
def Callers (claim : ∀ (Γ : Setting) π (_ : Draws Γ.Δ Γ.R) (_test : ℕ → Pair → Prop) (_ : Finset (Party Γ.ρ)) (_ : PieceSet Γ.ρ) (_ : Numbers) (_Qr _R R₀ : ℕ)
    (_ : Stock Γ π R₀) (_ : Link Γ R₀ → Shared32) (_ : Caller π Γ) (_Q : ℕ), Prop) : Prop :=
  ∀ Γ π D test C U n Qr R R₀ z u p Q, Γ.ρ ∈ rows → Γ.ρ.T < Γ.ρ.N → Unweighted Γ.Δ → C ⊆ U.1 → Paid cost p Q → claim Γ π D test C U n Qr R R₀ z u p Q
/-- From level `j` of the machine to the next. -/
def Hop (j : ℕ) (loss : (R Q : ℝ≥0∞) → ℝ≥0∞) : Prop := Callers fun _ _ D test C U n Qr R _ z u p Q =>
  worth C z (joint (D := D) (R := R) test C U n Qr j 5 z u) p ≤ worth C z (joint (D := D) (R := R) test C U n Qr (j + 1) 5 z u) p + loss R Q
/-- What the machine costs below. -/
def Pays : Prop := ∀ (Γ : Setting) π (D : Draws Γ.Δ Γ.R) test C U n Qr R R₀ j (z : Stock Γ π R₀) X y m, Paid Sub.cost (machine (D := D) (R := R) test C U n Qr j z X y m) (cost y)
/-- What caller and simulator cost. -/
def Costs : Prop := Games fun Γ _ _ test C U n Qr R R₀ A =>
  (∀ z, Paid cost (caller R R₀ test C n Qr A z) (calls n Γ.ρ.N)) ∧ (planting R₀ C U n Qr R A).Calls n.q (2 * n.qM)
/-- The game over the ideal service is the caller over the first levels. -/
def Follows : Prop := Games fun _ _ _ test C U n Qr R R₀ A => served C True (client R₀ C n Qr R A) ≤ (chance R R₀ test C U n Qr 0 0 A).toReal
/-- Guessed keys, forged tags, equal roots, guessed seeds and guessed roots. -/
def Locks : Prop := Stage 0 1 0
def Forges : Prop := Stage 1 1 0
def Clashes : Prop := Stage 2 0 1
def Seeds : Prop := Stage 3 2 0
def Roots : Prop := Stage 4 0 2
/-- **Lemma 1.** While the state is sound, calls come in order. -/
def Ordered : Prop := Games fun Γ π D test C U n Qr R R₀ A => ∀ (z : Stock Γ π R₀) u, let p := caller R R₀ test C n Qr A z
  worth C z (joint (D := D) (R := R) test C U n Qr 0 5 z u) p ≤ worth C z (fun X => alarmed (¬ Sound C ·) (joint (D := D) (R := R) test C U n Qr 1 5 z u X)) p
def Sounds : Prop := Callers fun _ _ D test C U n Qr R _ z u p Q => let h := joint (D := D) (R := R) test C U n Qr 1 5 z u
  worth C z (fun X => alarmed (¬ Sound C ·) (h X)) p ≤ worth C z h p + (Q / 2 ^ 256 + 3 * Q ^ 2 / 2 ^ 512)
def Commits : Prop := Hop 1 fun _ Q => Q / 2 ^ 256 + 2 * Q ^ 2 / 2 ^ 512
def Writes : Prop := Hop 2 fun R Q => R * Q / 2 ^ 256 + 2 * Q ^ 2 / 2 ^ 512
def Masks : Prop := Hop 3 fun _ _ => 0
def Names : Prop := Hop 4 fun _ Q => Q ^ 2 / 2 ^ 512
def Sessions : Prop := Hop 5 fun _ _ => 0
/-- No value of `t` is likely, given what the deal shows at the start. -/
def Spread : Prop := ∀ (ρ : Row) (C : Finset (Party ρ)) (U : PieceSet ρ) (w : Early ρ → Pair) (t : Early ρ → Common.Vec 8 Fq), ρ ∈ rows → ρ.T < ρ.N → C ⊆ U.1 →
  mean (drawing (summed ρ #Cᶜ)) (fun x => let e := early U.1 C x; ind (image x.1.2 (shift x.2.1 (w e)).secret = t e)) ≤ 1 / 2 ^ 600
def Rare : Prop := Spread → Hop 6 fun _ Q => Q ^ 2 / 2 ^ 512
/-- The last level is the simulator beside the game with `R` deals. -/
def Folds : Prop := Games fun _ _ _ test C U n Qr R R₀ A => (chance R R₀ test C U n Qr 7 0 A).toReal ≤ offered test C U n Qr (planting R₀ C U n Qr R A)

end Glaze.Game.Generated.Plants
