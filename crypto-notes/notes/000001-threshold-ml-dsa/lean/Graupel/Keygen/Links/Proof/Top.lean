import Graupel.Keygen.Links.Proof.Plan
import Graupel.Keygen.Whole.Main
import Common.Hops.Proof.ExpandA.Exact
/-! # The steps of the plan give the claims -/
noncomputable section
namespace Graupel.Keygen.Links.Counts
open Classical Finset Function Common Common.Threshold Whole
open scoped ENNReal

set_option exponentiation.threshold 600 in
theorem ofReal_guesses (q M : ℕ) : ENNReal.ofReal (guesses q M) = ((q + 256 * M : ℕ) : ℝ≥0∞) ^ 2 / 2 ^ 512 +
    (((128 * M : ℕ) : ℝ≥0∞) / 2 ^ 256 + 2 * ((q + 256 * M : ℕ) : ℝ≥0∞) ^ 2 / 2 ^ 512) := by
  have fin (a : ℝ≥0∞) (n : ℕ) (h : a ≠ ⊤) : a / 2 ^ n ≠ ⊤ := ENNReal.div_ne_top h (by positivity)
  have a := fin (((q + 256 * M : ℕ) : ℝ≥0∞) ^ 2) 512 (by finiteness)
  have b := fin ((128 * M : ℕ) : ℝ≥0∞) 256 (by finiteness)
  have c := fin (2 * ((q + 256 * M : ℕ) : ℝ≥0∞) ^ 2) 512 (by finiteness)
  rw [← ENNReal.ofReal_toReal (ENNReal.add_ne_top.2 ⟨a, ENNReal.add_ne_top.2 ⟨b, c⟩⟩),
    ENNReal.toReal_add a (ENNReal.add_ne_top.2 ⟨b, c⟩), ENNReal.toReal_add b c]
  simp only [ENNReal.toReal_div, ENNReal.toReal_pow, ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofNat, guesses]
  congr 1; push_cast; ring
theorem _root_.Graupel.Keygen.Links.onRandom (opens : Opens) (tidy : Tidy) (lays : Lays) (hides : Hides) (delays : Delays) (plants : Plants) (flattens : Flattens)
    (simulates : Simulates) (starts : Starts) : OnRandom := fun Λ T N C loads E F A qH q M h l l' => by
  obtain ⟨fresh, tests, vows⟩ := tidy Λ T N C loads E F A qH q M h l
  have a : 0 ≤ Whole.forge T N C loads F (simulate T N C F A) := Env.pr_nonneg ..
  have b : 0 ≤ guesses q M := by unfold guesses; positivity
  refine ENNReal.toReal_le_of_le_ofReal (add_nonneg a b) ((opens Λ T N C loads E F A).trans_le ?_)
  rw [ENNReal.ofReal_add a b, ← starts, ofReal_guesses, ← add_assoc]
  refine (lays Λ N C _ fresh).trans ((hides Λ N C _ _ _ tests vows).trans (add_le_add_left ((delays ..).trans ?_) _))
  exact (plants Λ N C _ _ vows).trans (add_le_add_left (mean_mono _ fun v _ => (flattens ..).trans (simulates Λ T N C loads E F v A l l')) _)
theorem pr_aside {S Z : Type} {VS : S → Type} {V : Z → Type} (u : (z : S) → PMF (VS z)) (ν : (z : Z) → PMF (V z))
    (μ : (z : S ⊕ Z) → PMF (Two VS V z)) (h : ∀ z, μ (.inl z) = u z) (h' : ∀ z, μ (.inr z) = ν z) (p : Prog (S ⊕ Z) (Two VS V) Prop) :
    (Env.random u).Pr (aside ν p) = (Env.random μ).Pr p := by
  rw [Env.Pr, Env.Pr, Env.law_random, Env.law_random, ExpandA.Swap.lazy_aside]
  congr 3; funext z; cases z; exacts [(h _).symm, (h' _).symm]
theorem _root_.Graupel.Keygen.Links.toIdeal (keys : Keys) (down : OnRandom) : ToIdeal := fun Λ T N C loads E F A qH q M h l l' => by
  have a := keys Λ _ _ (opened A) (.random Public.dist)
  have b : (Env.random Public.dist).Pr (aside (Tools.Secret.dist Λ) (opened A)) = (wire Λ T N C loads F).chance N C A :=
    pr_aside _ _ (wire Λ T N C loads F).ν (fun _ => rfl) (fun _ => rfl) _
  have c := down Λ T N C loads E F A qH q M h l l'
  unfold forgery keyed keyTerms Channels.prfMany
  linarith
theorem _root_.Graupel.Keygen.Links.unforgeable (down : ToIdeal) (costs : Costs) : Unforgeable := fun Λ T N C loads E F A qH q M h ε l l' few e blind right => by
  have a := Whole.Main.unforgeable T N C loads E F ε _ _ _ l l' few e blind right (costs Λ T N C loads E F A qH q M h)
  rw [show qH + 3 * M + 3 * M = qH + 6 * M by ring, show ((qH + 3 * M : ℕ) : ℝ) + M = qH + 4 * M by push_cast; ring] at a
  exact (down Λ T N C loads E F A qH q M h l l').trans (add_le_add_left (add_le_add_left a _) _)
end Graupel.Keygen.Links.Counts
