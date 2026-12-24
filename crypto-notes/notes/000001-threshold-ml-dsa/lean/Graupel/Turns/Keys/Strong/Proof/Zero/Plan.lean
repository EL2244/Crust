import Graupel.Turns.Keys.Proof.FormZero.Plan
import Graupel.Turns.Keys.Strong.Statement.Zero
/-! # After key generation, the strong forms of form 0 by turns: the games and the hops -/
noncomputable section
namespace Graupel.Turns.Keys.Strong.Zero
open Classical Function Common Common.Threshold Common.Hop
open Graupel.Turns.Crew (Sizes Here Conf oracles lowCell search pairPrf approvalPrf)
open Graupel.Turns.Crew.Pass (Noted tabledHost)
open Graupel.Tamper.Release (Opens)
open FormZero (gameOf aware turning)
variable {E : Evaluator} (F : Crew.Primitives E) (Z : Sizes) (o : Origin) (C : Finset Party) {α σ : Type} (win : Aim F Z α)

/-! ## The games -/
/-- The verdict of a goal that may read all oracles. -/
def deciding (a : α) (l : Noted) (g : Conf F Z) : Here Bool := (fun b => decide b) <$> (win l a g).via oracles
/-- The first and the last game of the proof for forgeries, with this verdict. -/
def tabled := gameOf F Z o C () (tabledHost F Z C false) (fun a l g => deciding F Z win a l g.1) fun _ u => u
def placed := gameOf F Z o C ((Crew.Late.start, Crew.Ghost.start), false, [])
  (aware (Crew.hosting F Z (Crew.Ghost.answer F C call) fun r x s _ => Crew.Ghost.act F Z C call lowCell r x s))
  (fun a l g => if Apart F.toPrimitives g.2.1.2.hashed then deciding F Z win a l g.1 else pure true)
  (turning F Z C fun t u => ({ u.1 with touched := t }, u.2))

/-! ## The hops -/
def Always (p : ∀ (_ : Form) (E : Evaluator) (F : Crew.Primitives E) (Z : Sizes) (o : Origin) (_ : Finset Party),
    Caller F Z o Listed → Prop) : Prop := ∀ form E F Z o C A, p form E F Z o C A
/-- Random functions in place of the PRF, in two steps. -/
def Random : Prop := Always fun form _ F Z o C A => chance F Z o C Opens (goal F Z form) A ≤ (tabled F Z o C (goal F Z form)).chance A +
  (advantage (pairPrf F) ((toPairPrf F Z o C (goal F Z form)).run A ()) +
    advantage (approvalPrf F) ((toApprovalPrf F Z o C (goal F Z form)).run A ()))
/-- The four hops on names, masks, openers and places, around an adversary that also reads the commitments. -/
def Crossing : Prop := Always fun form _ F Z o C A => ∀ qH M, Bounded o A qH M →
  (tabled F Z o C (goal F Z form)).chance A ≤ (placed F Z o C (goal F Z form)).chance A + search (qH + 2 ^ 14 * M) M
/-- The wrapper in Graupel's game on random functions follows the last game, or it lists a collision. -/
def Follows : Prop := Always fun form _ F Z o C A => (placed F Z o C (goal F Z form)).chance A ≤ advCollision F Z o C A +
  (prf F.toPrimitives false).chance fun _ => keyed F Z o C form A
/-- Graupel's game with the keys of the PRF's game gives no more than the real game. -/
def Keyed : Prop := ∀ (form : Form) (E : Evaluator) (F : Primitives E) T N o C B, (prf F true).chance
  (fun _ => (Plain.toPrf F T N o C (Plain.goal F T N form)).run B ()) ≤ Plain.chance F T N o C Opens (Plain.goal F T N form) B
def Counted : Prop := ∀ (E : Evaluator) (F : Crew.Primitives E) Z o C (A : Caller F Z o Listed),
  (∀ qH M, Bounded o A qH M → Bounded o (wrapped F Z o C A) (qH + 2 ^ 15 * (M + 1)) M) ∧
  ∀ n, (∀ i, Leaves (·.2.2.length ≤ n) (A i)) → ∀ i, Leaves (·.2.2.length ≤ n) (wrapped F Z o C A i)
/-- Each count lies below the count on ciphertexts, at one more ε in the clear. -/
def Counts : Prop := ∀ (form : Form) (E : Evaluator) (F : Crew.Primitives E) Z (o : Origin) C (c : Count) (ε : ℝ) A, 0 ≤ ε →
  o.Correct E ε → chance F Z o C c.test (goal F Z form) A ≤ chance F Z o C Opens (goal F Z form) A + (c.error ε - ε)
theorem fromGraupel_of (random : Random) (crossing : Crossing) (follows : Follows) (keyed' : Keyed) (counted : Counted) :
    FromGraupel := fun form E F Z o C A qH M h => by
  refine ⟨(counted E F Z o C A).1 qH M h, (counted E F Z o C A).2, ?_⟩
  have a := random form E F Z o C A
  have b := crossing form E F Z o C A qH M h
  have c := follows form E F Z o C A
  have d : (prf F.toPrimitives false).chance (fun _ => keyed F Z o C form A) ≤
      (prf F.toPrimitives true).chance (fun _ => keyed F Z o C form A) + advantage (prf F.toPrimitives) (keyed F Z o C form A) :=
    sub_le_iff_le_add'.1 ((le_abs_self _).trans_eq (abs_sub_comm ..))
  have e : (prf F.toPrimitives true).chance (fun _ => keyed F Z o C form A) ≤ _ := keyed' form E _ _ _ o C (wrapped F Z o C A)
  unfold added
  dsimp only at a b c ⊢
  linarith
end Graupel.Turns.Keys.Strong.Zero
