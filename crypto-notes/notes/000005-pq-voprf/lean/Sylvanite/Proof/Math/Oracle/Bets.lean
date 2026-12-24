import Sylvanite.Spec.Lemmas.Math.Oracle.Bets
import Sylvanite.Spec.Oracle
import Sylvanite.Proof.Math.Privacy.Close
/-!
Lemmas for bets on a hidden table: additivity and monotonicity of expectations, and a bound on an event of a uniform
table from its bound over one entry.
-/
open scoped ENNReal
namespace Sylvanite.Bets
open PMF Privacy

theorem Ex_add {α} (p : PMF α) (f g : α → ℝ≥0∞) :
    Ex p (fun a => f a + g a) = Ex p f + Ex p g := by
  simp only [Ex, mul_add, ENNReal.tsum_add]

theorem Ex_const {α} (p : PMF α) (c : ℝ≥0∞) : Ex p (fun _ => c) = c := by
  rw [Ex, ENNReal.tsum_mul_right, p.tsum_coe, one_mul]

theorem Ex_mono {α} (p : PMF α) {f g : α → ℝ≥0∞} (h : ∀ a ∈ p.support, f a ≤ g a) :
    Ex p f ≤ Ex p g := ENNReal.tsum_le_tsum fun a => by
  by_cases ha : p a = 0
  · simp [ha]
  · gcongr; exact h a ha

theorem Pr_bind_Ex {α β} (p : PMF α) (k : α → PMF β) (E : β → Prop) :
    Pr (p.bind k) E = Ex p fun a => Pr (k a) E := Pr_bind ..

open Classical in
theorem Pr_eq_Ex {α} (p : PMF α) (E : α → Prop) : Pr p E = Ex p fun a => if E a then 1 else 0 := by
  conv_lhs => rw [← p.bind_pure, Pr_bind_Ex]
  congr 1; funext a; exact Pr_pure a E

variable {I : Type} [Fintype I] [DecidableEq I] {M : I → Type} [∀ i, Fintype (M i)]
  [∀ i, Nonempty (M i)]

/-- An event that has probability at most `w` over entry `i`, whatever the other entries, has probability at most `w`
over the whole uniform table. -/
theorem Pr_uniform_le_of_update (i : I) (E : (∀ i, M i) → Prop) {w : ℝ≥0∞}
    (h : ∀ G, Pr (uniformOfFintype (M i)) (fun v => E (Function.update G i v)) ≤ w) :
    Pr (uniformOfFintype (∀ i, M i)) E ≤ w := by
  conv_lhs => rw [← uniform_update i]
  simp only [PMF.map]
  rw [PMF.bind_comm]
  exact Pr_bind_le _ _ _ fun G _ => (Pr_map _ (Function.update G i) E).trans_le (h G)

end Sylvanite.Bets
