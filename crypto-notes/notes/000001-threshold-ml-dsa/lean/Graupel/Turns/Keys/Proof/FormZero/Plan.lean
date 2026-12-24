import Graupel.Turns.Crew.Proof.Pass.Base
import Graupel.Turns.Keys.Proof.BoxPlan
import Graupel.Turns.Keys.Proof.Stages
import Graupel.Turns.Keys.Statement.FormZero
/-! # After key generation, form 0 by turns: the games and the hops -/
noncomputable section
namespace Graupel.Turns.Keys.FormZero
open Classical Function Common Common.Threshold Common.Hop
open Graupel.Turns.Crew (Sizes Session Mask Cells Here Late Ghost Aim Conf oracles ownCell lowCell search)
open Graupel.Turns.Crew.Pass (Host Noted tabledHost guardedHost)
open Graupel.Tamper (Change)
open Graupel.Tamper.Release (Opens)
variable {E : Evaluator} (F : Crew.Primitives E) (Z : Sizes) (o : Origin) (C : Finset Party) {α σ : Type}

/-! ## The games -/
def gameOf (u : σ) (h : Host F Z Crew.Cells.Ans σ) (last : α → Noted → Conf F Z × σ → Here Bool) (turn : Conf F Z → σ → σ) :
    Game (Given E) (Reply o (Crew.Moves F Z) Change) α :=
  (dealt F Z C).playing o C Crew.Cells.dist (fun z => lower (oracles z)) u (fun x s => lower (h x s)) (noting F Z Opens)
    (fun a l s => lower (last a l s)) false turn
/-- The strings of sessions are read as in the wrapper. -/
def routed (l : List Mask) : (c : Cells) → Here c.Ans | .inr (.inl z) => moved ownCell l z | c => call c
variable {F Z} in
/-- The host h, which lists the calls of the oracle for masks before the change and reads the strings at listed points. -/
def aware (h : Host F Z Crew.Cells.Ans σ) : Host F Z Crew.Cells.Ans (σ × Bool × List Mask)
  | .oracle (.inr q), (g, u, false, l) => (·, g, u, false, q :: l) <$> ownCell (.base q)
  | x, (g, u, b, l) => (fun r => (r.1, r.2.1, r.2.2, b, l)) <$> (h x (g, u)).via (routed l)
/-- At the change the calls that hit are kept, and touch marks their strings as read. -/
def turning (touch : List (Session × Attempt) → σ → σ) (g : Conf F Z) (u : σ × Bool × List Mask) : σ × Bool × List Mask :=
  let l := u.2.2.filter fun q => decide (Hits F C g.state q); (touch (l.map fun q => (q.session, q.attempt)) u.1, true, l)
variable (aim : Aim F Z (α × Noted))
def judged (a : α) (l : Noted) (g : Conf F Z × σ) : Here Bool := Crew.verdict F Z aim (a, l) g.1.log
def tabled (named : Bool) := gameOf F Z o C () (tabledHost F Z C named) (judged F Z aim) fun _ u => u
def late (guard : Bool) := gameOf F Z o C (Crew.Late.start, false, []) (aware (guardedHost F Z C guard)) (judged F Z aim)
  (turning F Z C fun t u => { u with touched := t })
def placed := gameOf F Z o C ((Crew.Late.start, Crew.Ghost.start), false, [])
  (aware (Crew.hosting F Z (Crew.Ghost.answer F C call) fun r x s _ => Crew.Ghost.act F Z C call (lowCell) r x s))
  (fun a l g => Crew.Ghost.last F Z call aim (a, l) (g.1, g.2.1)) (turning F Z C fun t u => ({ u.1 with touched := t }, u.2))

/-! ## The hops -/
def Always (p : ∀ (E : Evaluator) (F : Crew.Primitives E) (Z : Sizes) (o : Origin) (_ : Finset Party), Forger F Z o → Prop) : Prop :=
  ∀ E F Z o C A, p E F Z o C A
/-- Random functions in place of the PRF, in two steps. -/
def Random : Prop := Always fun _ F Z o C A =>
  forge F Z o C Opens A ≤ (tabled F Z o C (Crew.Pass.passing F Z) false).chance A + advPrfs F Z o C A
/-- A party reads one opener for each batch and attempt. -/
def ByName : Prop := Always fun _ F Z o C A => ∀ aim, (tabled F Z o C aim false).chance A ≤ (tabled F Z o C aim true).chance A
/-- The keys of the masks stay hidden until all pieces were sent. -/
def Masks : Prop := Box.Near → Always fun _ F Z o C A => ∀ aim qH M, Bounded o A qH M →
  (tabled F Z o C aim true).chance A ≤ (late F Z o C aim false).chance A + qH / 2 ^ 256
/-- The openers of a session stay hidden until it is open. -/
def Openers : Prop := Always fun _ F Z o C A => ∀ aim qH M, Bounded o A qH M →
  (late F Z o C aim false).chance A ≤ (late F Z o C aim true).chance A + (qH + 2 ^ 13 * M) / 2 ^ 383
/-- Pads and coins may be read at Graupel's views. -/
def Placed : Prop := Always fun _ F Z o C A => ∀ aim, (late F Z o C aim true).chance A ≤ (placed F Z o C aim).chance A
/-- The wrapper in Graupel's game on random functions follows the last game, or it lists a collision. -/
def Follows : Prop := Always fun _ F Z o C A => (placed F Z o C (Crew.Pass.passing F Z)).chance A ≤ advCollision F Z o C A +
  (prf F.toPrimitives false).chance fun _ => (toPrf F Z o C).run (wrapped F Z o C A) ()
/-- Graupel's game with the keys of the PRF's game gives no more than the real game. -/
def Keyed : Prop := ∀ (E : Evaluator) (F : Crew.Primitives E) Z o C B, (prf F.toPrimitives true).chance
  (fun _ => (toPrf F Z o C).run B ()) ≤ Keys.forge F.toPrimitives (Z.f + 1) Z.N o C Opens B
def Counted : Prop := Always fun _ F Z o C A => ∀ qH M, Bounded o A qH M → Bounded o (wrapped F Z o C A) (qH + 2 ^ 15 * (M + 1)) M
theorem fromGraupel_of (near : Box.Near) (random : Random) (named : ByName) (masks : Masks) (openers : Openers) (placed : Placed)
    (follows : Follows) (keyed : Keyed) (counted : Counted) : FromGraupel := fun E F Z o C A qH M h => by
  refine ⟨counted E F Z o C A qH M h, ?_⟩
  have a := random E F Z o C A
  have b := named E F Z o C A (Crew.Pass.passing F Z)
  have c := masks near E F Z o C A (Crew.Pass.passing F Z) qH M h
  have d := openers E F Z o C A (Crew.Pass.passing F Z) qH M h
  have e := placed E F Z o C A (Crew.Pass.passing F Z)
  have f := follows E F Z o C A
  have g : (prf F.toPrimitives false).chance (fun _ => (toPrf F Z o C).run (wrapped F Z o C A) ()) ≤
      (prf F.toPrimitives true).chance (fun _ => (toPrf F Z o C).run (wrapped F Z o C A) ()) +
        advantage (prf F.toPrimitives) ((toPrf F Z o C).run (wrapped F Z o C A) ()) :=
    sub_le_iff_le_add'.1 ((le_abs_self _).trans_eq (abs_sub_comm ..))
  have k := keyed E F Z o C (wrapped F Z o C A)
  unfold added search
  generalize ((qH : ℝ) + 2 ^ 13 * M) / 2 ^ 383 = x at d ⊢
  dsimp only at a f ⊢
  linarith
end Graupel.Turns.Keys.FormZero
