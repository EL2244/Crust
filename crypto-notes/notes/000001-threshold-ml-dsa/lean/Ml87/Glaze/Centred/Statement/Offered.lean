import Ml87.Glaze.Centred.Statement.Names
import Ml87.Glaze.Centred.Game.Statement.Shifted
-- A copy of `Glaze.Centred.Statement.Offered` at the constants of ML-DSA-87.
/-! # The centred row under keys that a coalition may drop and shift

The middle of the proof for key generation. `Game/Statement/Shifted` bounds forgery under one key that the adversary shifts, with exact draws and with files that the adversary names.
`NamesShifted` and `RedrawnShifted` carry this to parties that install files and draw by programs. `offered` is what key generation leaves to a coalition: `R` deals with no check, which it may
drop, shift by false openings and sign under, with the verdicts of the honest key checks. `picking` guesses one of the deals and runs the others itself.

`C` holds the corrupt parties and `U` is a set of `T - 1` parties around it. The adversary of these games also sees the pieces and estimates of `U`, which the simulator of key generation needs.
Work is not counted: `picking` draws all `R` deals at the start and runs the key checks and installs of the other keys. -/
noncomputable section
namespace Glaze.Game.Generated
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest OnEngine Named
open Finset hiding image
variable {ρ : Row} {Γ : Setting} {α : Type}

/-! ## One shifted key -/
/-- A protocol over the ideal coins whose parties start from their parts of a key. -/
structure Keyed (Γ : Setting) : Type 1 extends Above Γ where
  load : (scheme₃ Γ).State → S.State
/-- The protocol with the draws `D`, and the one with files and names. -/
abbrev drawnBy (D : Draws Γ.Δ Γ.R) : Keyed Γ := { ν := (glaze Γ).ν, S := D.scheme, setup := D.scheme.setup, step := D.scheme.step, load := (·, {}) }
abbrev signing (D : Draws Γ.Δ Γ.R) : Keyed Γ := { above D with load s := ((s, {}), {}) }
namespace Keyed
variable (P : Keyed Γ) (M : Model P.scheme) (test : ℕ → Pair → Prop) (C : Finset (Party Γ.ρ)) (U : PieceSet Γ.ρ)
/-- The set-up for the draws `x` and the shift `w`. -/
def begun (x : Drawn Γ.ρ) (w : Pair) : (types Γ).Pub × (Party Γ.ρ → P.S.State) × Ideal Γ :=
  let y := begun₃ x w; (y.1, fun i => P.load (y.2.1 i), y.2.2)
/-- A forgery under the shifted key, and all honest rests pass. -/
def verdict (d : Deal Γ.ρ) (f : Forgery (types Γ)) (g : Option (Config P.scheme)) : Prog P.O P.RO Prop :=
  g.elim (pure False) fun g => do pure ((← M.unapproved 0 f g) ∧ ∀ i ∉ C, Clear Γ.Δ test d i)
def shifted (A : Shifter P.scheme (Forgery (types Γ))) : ℝ := (Env.random P.ν).Pr do
  let x ← sample (drawing (deal Γ.ρ))
  let (f, g) ← (A (early U.1 C x)).serve (shifting M C (P.begun x)) none
  P.verdict M test C x.2.1 f g
end Keyed
/-- At most `q` oracle calls and `qM` other moves. -/
def Shifter.Counted {O : Type} {RO : O → Type} {S : Scheme (types Γ) O RO} (n : Numbers) (A : Shifter S α) : Prop :=
  ∀ e, Law.Calls (Late.isOracle _) (A e) n.q ∧ Law.Calls (! Late.isOracle _ ·) (A e) n.qM
variable {D : Draws Γ.Δ Γ.R} (test : ℕ → Pair → Prop) (C : Finset (Party Γ.ρ)) (U : PieceSet Γ.ρ) (n : Numbers) (Qr : ℕ) {R : ℕ}
/-- `unnamed`, across the shift. -/
def unnamed' (A : Shifter (signing D).scheme α) : Shifter (drawnBy D).scheme α := fun e =>
  Prod.fst <$> (A e).serve (carry (fun y => clerk C n.Qa n.Qs Qr y.1.1.1) (fun y => (y.1, fun i => (y.2 i).map (·, {})))
    fun y g => (⟨y.1, C.toList.map .corrupt⟩, g.2)) (none, ⟨0, []⟩, {})
/-- `Draws.recast`, across the shift. -/
def recast' (A : Shifter (drawnBy D).scheme α) : Shifter (scheme₃ Γ) α := fun e =>
  let move (x : Move (scheme₃ Γ)) : Prog (Move (scheme₃ Γ)) Move.Reply x.Reply := call x
  Prod.fst <$> (A e).serve (carry (S := (drawnBy D).scheme) (fun _ x (_ : Unit) => (·, ()) <$> match x with
      | .oracle x => move (.oracle x) | .step i run x => move (.step i run x) | .ideal c x => move (.ideal c x) | .corrupt _ => pure none)
    (fun y : Input (scheme₃ Γ) => (y.1, fun i => (y.2 i).map (drawnBy D).load)) fun _ _ => ()) (none, ())

/-! ## What a coalition can do -/
/-- The noise `ψ` of one party. -/
def ownNoise (ρ : Row) : PMF Pair := ρ.α₀.elim (pure 0) fun a => wide ρ (ρ.variance · (a / ρ.m))
/-- A deal whose `u₀` holds the noises of `h` parties. -/
def summed (ρ : Row) (h : ℕ) : PMF (Deal ρ) := do
  let d ← deal ρ; let ψ ← each h fun _ => ownNoise ρ
  pure ⟨d.piece, update d.estimate ∅ (if ρ.α₀ = none then 0 else ∑ U, d.piece U + ∑ l, ψ l)⟩
/-- A call of an oracle, a move under one of `R` keys, or the verdict of an honest party on one of them. -/
abbrev Offer (D : Draws Γ.Δ Γ.R) (R : ℕ) := Hash₇ Γ ⊕ Fin R × (Late (signing D).scheme ⊕ Party Γ.ρ)
abbrev Offer.Reply : Offer D R → Type := Two (Hashes₇ Γ) fun x => Two (Late.Reply _) (fun _ => Prop) x.2
abbrev Chooser (D : Draws Γ.Δ Γ.R) (R : ℕ) := (Fin R → Early Γ.ρ) → Prog (Offer D R) Offer.Reply (Option (Fin R) × Forgery (types Γ))
abbrev Configs (D : Draws Γ.Δ Γ.R) (R : ℕ) := Fin R → Option (Config (signing D).scheme)
/-- The draws for `R` keys. -/
def draws (R : ℕ) : PMF (Fin R → Drawn Γ.ρ) := each R fun _ => drawing (summed Γ.ρ #Cᶜ)
def offering (X : Fin R → Drawn Γ.ρ) : (x : Offer D R) → Configs D R → Prog (Hash₇ Γ) (Hashes₇ Γ) (x.Reply × Configs D R)
  | .inl z, g => (·, g) <$> call z
  | .inr (r, .inl x), g => (fun y => (y.1, update g r y.2)) <$> shifting (model₇ D n.Qa n.Qs Qr) C ((signing D).begun (X r)) x (g r)
  | .inr (r, .inr i), g => pure (i ∉ C → Clear Γ.Δ test (X r).2.1 i, g)
/-- The chance of a forgery under one of the keys, for which all honest rests pass. -/
def offered (A : Chooser D R) : ℝ := (Env.random laws₇).Pr do
  let X ← sample (draws C R)
  let ((r, f), g) ← (A fun r => early U.1 C (X r)).serve (offering test C n Qr X) fun _ => none
  r.elim (pure False) fun r => (signing D).verdict (model₇ D n.Qa n.Qs Qr) test C (X r).2.1 f (g r)
/-- At most `q` calls of oracles in their own form, and `m` other moves. -/
def Chooser.Calls (A : Chooser D R) (q m : ℕ) : Prop := ∀ E, Law.Calls Sum.isLeft (A E) q ∧ Law.Calls Sum.isRight (A E) m

/-! ## The guess -/
/-- Moves under the key `r` pass on, with `extra` added to the shift and all verdicts taken as true. The other keys run here. -/
def picker (r : Fin R) (extra : Pair) (X : Fin R → Drawn Γ.ρ) : (x : Offer D R) → Configs D R →
    Prog (Late (signing D).scheme) (Late.Reply _) (x.Reply × Configs D R) :=
  let here (x g) := (offering test C n Qr X x g).via fun z => call (R := Late.Reply (signing D).scheme) (.inl (.oracle z))
  fun
  | .inr (r', .inl (.inl x)), g => if r' = r then (·, g) <$> call (R := Late.Reply _) (.inl x) else here (.inr (r', .inl (.inl x))) g
  | .inr (r', .inl (.inr w)), g => if r' = r then (·, g) <$> call (R := Late.Reply _) (.inr (extra + w)) else here (.inr (r', .inl (.inr w))) g
  | .inr (r', .inr i), g => if r' = r then pure (True, g) else here (.inr (r', .inr i)) g
  | x, g => here x g
/-- The adversary under one shifted key. The noise in `u₀` stands for `m` noises, and it draws the others. -/
def picking [NeZero R] (A : Chooser D R) : Shifter (signing D).scheme (Forgery (types Γ)) := fun e => do
  let r ← sample (Common.unif (Fin R)); let X ← sample (draws C R)
  let extra := ∑ l, (← sample (each (#Cᶜ - Γ.ρ.m) fun _ => ownNoise Γ.ρ)) l
  let e : Early Γ.ρ := (e.1, e.2.1 + extra, fun i => (e.2.2 i).map fun p => (shift p.1 extra, p.2))
  (·.1.2) <$> (A (update (fun r => early U.1 C (X r)) r e)).serve (picker test C n Qr r extra X) fun _ => none
/-- The counts under the guessed key. -/
def guessed : Numbers := { n with q := n.q + 2 ^ 30 * n.qM }

/-! ## The claims -/
/-- **Lemma N3 of proofs/glaze-centred.md under a shifted key.** -/
def NamesShifted : Prop := ∀ (Γ : Setting) (D : Draws Γ.Δ Γ.R) test C U (n : Numbers) Qr (A : Shifter (signing D).scheme _), A.Counted n →
  (signing D).shifted (model₇ D n.Qa n.Qs Qr) test C U A ≤
    (drawnBy D).shifted (D.model n.Qa n.Qs Qr) test C U (unnamed' C n Qr A) + nameLoss n ∧ (unnamed' C n Qr A).Counted n.unnamed
/-- **Other draws under a shifted key** cost what they cost under a dealt key. -/
def RedrawnShifted : Prop := ∀ (Γ : Setting) (D : Draws Γ.Δ Γ.R) test C U (n : Numbers) Qr (A : Shifter (drawnBy D).scheme _) (ε a d : ℝ),
  Unweighted Γ.Δ → Checks Γ.Δ test → 0 ≤ ε → 1 < a → 0 ≤ d → D.Near ε a d → A.Counted n →
  (drawnBy D).shifted (D.model n.Qa n.Qs Qr) test C U A ≤ redrawn (n.Qa * honest C) ε a d (shifted test C n Qr U (recast' A)) ∧ (recast' A).Counted n
/-- **Lemma G′ (e) and (f) of proofs/glaze-keygen.md, the guess.** It costs the factor `R`, and one noise for `m` noises the factor `1 + 2⁻⁵³`. -/
def Picks : Prop := ∀ (Γ : Setting) (D : Draws Γ.Δ Γ.R) test (C : Finset (Party Γ.ρ)) (U : PieceSet Γ.ρ) (n : Numbers) Qr R [NeZero R] (A : Chooser D R),
  Γ.ρ ∈ rows → Γ.Δ.OnRows → Unweighted Γ.Δ → C ⊆ U.1 → A.Calls n.q n.qM → let B := picking test C U n Qr A
  offered test C U n Qr A ≤ (1 + 2⁻¹ ^ 53) * R * (signing D).shifted (model₇ D n.Qa n.Qs Qr) test C U B ∧ B.Counted (guessed n)

end Glaze.Game.Generated
