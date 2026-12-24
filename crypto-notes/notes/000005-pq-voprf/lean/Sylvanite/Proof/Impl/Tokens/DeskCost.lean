import Sylvanite.Proof.Impl.Tokens.DeskParts
import Sylvanite.Spec.Final.ThinOuter
import Sylvanite.Proof.Impl.Tokens.IndClaims
import Sylvanite.Proof.Math.Quantum.PrfOuter
import Sylvanite.Proof.Impl.Tokens.ClosedFree
import Sylvanite.Proof.Math.Final.Strings.Refs
import Sylvanite.Proof.Impl.Tokens.IndIdeal
import Sylvanite.Proof.Impl.Tokens.DirKeys
/-! The calls of `coarse`, and emulation. -/
open Aeneas Aeneas.Std ENNReal sylvanite_tokens
namespace Sylvanite.Tok.Desk
open Final hiding Bytes
open Final.Model machine Impl Impl.Tok Impl.Tok.Cl Engine Gate Tok.Ind Sylvanite.Ind

variable {Q : Type} {R : Q → Type} {M M' : Model Q R} {α : Type} {Λ : Keys.Lists} {F : Feed Λ} {l : Limits} {D P : ℕ}
  {k : Kind} {ok : accept.Config → Prop}

section
variable {u : M.E ⊕ Q → ℕ} {a : ℕ}

theorem cost_send (n i) : (send (M := M) n i).Cost (Sum.elim u (a * weight ·)) a :=
  ((Comp.Cost.ask _).mono (by cases i <;> simp [weight])).map _

theorem cost_whole (n) : (whole (M := M) n).Cost (Sum.elim u (a * weight ·)) 0 := (Comp.Cost.ask _).mono (by simp [weight])

theorem cost_drive (n i broken now fuel x) : (drive (M := M) n i broken now fuel x).Cost (Sum.elim u (a * weight ·)) (a * fuel) := by
  induction fuel generalizing x with
  | zero => unfold drive; exact .pure ..
  | succ f ih =>
    rcases x with _ | x <;> unfold drive
    · exact .pure ..
    · split
      · exact ((cost_send ..).bind ih).mono (by rw [mul_add, mul_one, add_comm])
      · exact .pure ..

theorem cost_give (w : Hall Λ) (h c ev fault broken now) :
    (give (M := M) P w h c ev fault broken now).Cost (Sum.elim u (a * weight ·)) (a * 18) :=
  ((cost_whole _).bind fun _ => ((cost_send ..).bind (cost_drive _ _ _ _ 17)).bind fun _ =>
    (cost_whole _).bind fun _ => .pure _ 0).mono (by omega)

theorem cost_answer (w : Hall Λ) (h c s x now) : (answer (M := M) P w h c s x now).Cost (Sum.elim u (a * weight ·)) (a * 18) := by
  unfold answer
  dsimp only
  (repeat' split) <;> first | exact cost_give .. | exact .pure ..

theorem cost_hall (q s) : (hall (M := M) F l D P ok q s).Cost (Sum.elim u (a * weight ·)) (a * cost q) := by
  cases q <;> simp only [hall, cost]
  case setup => split; exacts [((Comp.Cost.ask _).mono (by simp [weight])).map _ |>.map _, .pure ..]
  case make => exact .pure ..
  case start =>
    split
    swap; · exact .pure ..
    split; · exact .pure ..
    split; · exact .pure ..
    exact ((cost_whole _).bind fun _ => (cost_send ..).bind fun _ => .pure _ 0).mono (by omega)
  case go => (repeat' split) <;> first | exact cost_answer .. | exact .pure ..
  case ask => exact ((Comp.Cost.ask _).mono (by simp [weight])).map _
  case look => exact (cost_whole _).map _

theorem coarse_cost {n} {A : Game M Λ α} (h : A.Cost (Sum.elim u (a * cost ·)) n) :
    (coarse F l D P ok A).Cost (Sum.elim u (a * weight ·)) n := (cost_wrap cost_hall h _).map _
end

theorem coarse_zero {u : M.E ⊕ Q → ℕ} {n} {A : Game M Λ α} (h : A.Cost (Sum.elim u 0) n) :
    (coarse F l D P ok A).Cost (Sum.elim u 0) n :=
  (coarse_cost (u := u) (a := 0) (h.mono_weight (by rintro (_ | _) <;> simp))).mono_weight (by rintro (_ | _) <;> simp)

theorem sized_coarse {κ u y} {A : Game M Λ Bool} (h : Impl.Tok.Sized cost l κ u A y) :
    Impl.Tok.Sized weight l κ u (coarse F l D P ok A) y :=
  ⟨coarse_zero h.1, (coarse_cost (u := fun _ => 0) (a := 1) (h.2.1.mono_weight (by rintro (_ | _) <;> simp))).mono_weight
    (by rintro (_ | _) <;> simp), h.2.2⟩

theorem coarse_re {σ} (i : PMF σ) (st) (A : Game M Λ α) :
    coarse (M := M.re i st) F l D P ok A = coarse (M := M) F l D P ok A := by
  have d (n j b now f x) : drive (M := M.re i st) n j b now f x = drive (M := M) n j b now f x := by
    induction f generalizing x with
    | zero => unfold drive; rfl
    | succ f ih => rcases x with _ | x <;> unfold drive; rfl; rw [funext ih]; rfl
  have g (w : Hall Λ) (h c ev f b now) : give (M := M.re i st) P w h c ev f b now = give (M := M) P w h c ev f b now := by
    unfold give; dsimp only; rw [funext (d c.owner (3 * h + c.shelf) b now 17)]; rfl
  have an (w : Hall Λ) (h c s x now) : answer (M := M.re i st) P w h c s x now = answer (M := M) P w h c s x now := by
    unfold answer
    dsimp only
    (repeat' split) <;> first | exact g _ _ _ _ _ _ _ | rfl
  have : hall (M := M.re i st) F l D P ok = hall (M := M) F l D P ok := by
    funext q s; cases q
    case go => simp only [hall]; (repeat' split) <;> first | exact an _ _ _ _ _ _ | rfl
    all_goals rfl
  simp only [coarse, this]
  erw [wrap_re (M := M)]

end Sylvanite.Tok.Desk
