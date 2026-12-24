import Graupel.KeySeed.Proof
import Graupel.Turns.Whole.Proof.Pass.Clear
import Graupel.Turns.Whole.Statement.Pass.Seeded
/-! # Graupel with tokens, the count at a pass: a dealer with seeds -/
namespace Graupel.Turns.Whole.Pass
open Common Common.Threshold
theorem seeded_of (a : Unforgeable) (b : MembersAlone) : Seeded := fun E F Z C ε A qH qS M D fit few pos right caps hq => by
  intro B bound
  have e : (keyed F Z C).chance B = chance F Z (goal F Z) C B := by
    rw [chance_eq]
    simp only [KeySeed.Keyed.chance, keyed, keys, LawfulMonad.bind_assoc, pure_bind]
    rfl
  have step := (KeySeed.transfer _ _ _ _ _ _ (keyed F Z C) A).1 qS D hq
  exact ⟨e, step.trans (add_le_add (e.trans_le (a E F Z C ε B qH M fit few pos right caps)) le_rfl),
    fun no => step.trans (add_le_add (e.trans_le ((b E F Z C ε fit few pos right no).1 B qH M caps)) le_rfl)⟩
section
variable {E : Evaluator} (F : Primitives E) (Z : Sizes) (C : Finset Party)
theorem serve_keys {α : Type} (κ : Keys) (p : Prog (Move (scheme F Z)) Move.Reply α) (s) :
    p.serve (keyedClear F Z C).answer (κ, s) = (fun r => (r.1, κ, r.2)) <$> p.serve (clearAnswer F Z κ) s := by
  induction p generalizing s with
  | ret a => rfl
  | draw q k ih => exact congrArg _ (funext fun b => ih b s)
  | ask x k ih =>
    refine (Proof.Text.map_then ..).trans (Eq.trans ?_ (Proof.Text.then_map ..).symm)
    exact congrArg _ (funext fun r => ih r.1 r.2)
theorem clear_eq (B : Adversary F Z (Forgery types)) : (keyedClear F Z C).chance B = forgeClear F Z C B := by
  unfold forgeClear
  simp only [KeySeed.Keyed.chance, keys, LawfulMonad.bind_assoc]
  refine congrArg _ (bind_congr fun κ => (Proof.Text.map_then ..).trans ?_)
  simp only [keyed, fromKeys, LawfulMonad.bind_assoc, pure_bind]
  exact bind_congr fun a => bind_congr fun K => bind_congr fun b =>
    (congrArg (· >>= _) (serve_keys F Z C κ _ _)).trans (Proof.Text.map_then ..)
end
theorem seededClear_of (a : ClearBounds) : SeededClear := fun E F Z C ε A qH qS M D fit few pos right caps hq => by
  intro B bound
  have e := clear_eq F Z C B
  have step := (KeySeed.transfer _ _ _ _ _ _ (keyedClear F Z C) A).1 qS D hq
  have b := (a E F Z C ε M fit few pos right).1 B qH caps
  exact ⟨e, step.trans (add_le_add (e.trans_le b.1) le_rfl), fun no => step.trans (add_le_add (e.trans_le (b.2 no)) le_rfl)⟩
end Graupel.Turns.Whole.Pass
