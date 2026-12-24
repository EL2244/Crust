import Graupel.Keygen.Joins.Proof.Wire.Opens
import Graupel.Keygen.Joins.Proof.Wire.Starts
import Graupel.Keygen.Joins.Proof.Wire.Run
import Graupel.Keygen.Joins.Proof.Wire.Costs
import Graupel.Keygen.Links.Main
/-! # The steps of the plan give the claims on real messages -/
noncomputable section
namespace Graupel.Keygen.Links.Joins
open Classical Finset Function Common Whole _root_.Graupel.Keygen.Joins
open Counts (ofReal_guesses pr_aside)

/-- The bound asks for no count of oracle calls. -/
theorem onRandom_of {Λ : Tools} {T N C loads} {α : Type} {F : After Λ.Hist α} {A : Adversary Λ T N C loads F} {q M : ℕ}
    (h : Law.Calls isHash (A ()) q) (h' : Law.Calls isMessage (A ()) M) (l : T ≤ N) (l' : N ≤ 128) :
    (wire Λ T N C loads F).chance N C A ≤ Whole.Joins.forge T N C loads F (simulate T N C F A) + guesses q M := by
  obtain ⟨fresh, tests, vows⟩ := tidy_of h h' l
  have a : 0 ≤ Whole.Joins.forge T N C loads F (simulate T N C F A) := Env.pr_nonneg ..
  have b : 0 ≤ guesses q M := by unfold guesses; positivity
  refine ENNReal.toReal_le_of_le_ofReal (add_nonneg a b) ((opens Λ T N C loads α F A).trans_le ?_)
  rw [ENNReal.ofReal_add a b, ← starts, ofReal_guesses, ← add_assoc]
  refine (lays Λ N C _ fresh).trans ((hides Vows.claim Λ N C _ _ _ tests vows).trans (add_le_add_left ((delays ..).trans ?_) _))
  exact (plants Named.claim Prints.claim Plant.claim Λ N C _ _ vows).trans
    (add_le_add_left (mean_mono _ fun v _ => (flattens ..).trans (simulates Λ T N C loads α F v A l l')) _)
theorem onRandom : OnRandom := fun _ _ _ _ _ _ _ _ _ _ _ h l l' => onRandom_of h.2.1 h.2.2 l l'
theorem toIdeal_of (down : Whole.Joins.ToIdeal) : ToIdeal := fun Λ T N C loads α F A qH q M h l l' few => by
  have a := Links.keys Λ _ _ (opened A) (.random Public.dist)
  have b : (Env.random Public.dist).Pr (aside (Tools.Secret.dist Λ) (opened A)) = (wire Λ T N C loads F).chance N C A :=
    pr_aside _ _ (wire Λ T N C loads F).ν (fun _ => rfl) (fun _ => rfl) _
  have c := onRandom Λ T N C loads α F A qH q M h l l'
  have d := down T N C loads _ α F _ _ _ l l' few (costs Λ T N C loads α F A qH q M h)
  rw [show ((qH + 3 * M : ℕ) : ℝ) + M = qH + 4 * M by push_cast; ring] at d
  unfold forgery keyed keyTerms Channels.prfMany
  linarith
end Graupel.Keygen.Links.Joins
