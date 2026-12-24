import Whiteout.Proof.General.Reductions
/-! # The hops in a chain -/

open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators Classical
namespace Whiteout.General
open AdaptiveHints.Proof
variable {τ : Ty}

lemma Pr_le_one {S : Type} (p : PMF S) (E : S → Prop) : Pr p E ≤ 1 := by
  unfold Pr
  refine (p.toOuterMeasure.mono (Set.subset_univ _)).trans (le_of_eq ?_)
  exact (p.toOuterMeasure_apply_eq_one_iff _).2 (Set.subset_univ _)

lemma sum_pmf {S : Type} [Fintype S] (p : PMF S) : ∑ a, p a = 1 := by
  rw [← p.tsum_coe, tsum_fintype]

variable [Nonempty τ.Salt]

theorem good_A {P : Par τ} {𝒜 : Adv τ} {L : Led P} {w : Wid τ} (H : Hyp P L w) {p1 p2 cD eS : ℝ≥0∞}
    (h01 : Hop01 P 𝒜) (h12 : Hop12 P 𝒜) (h2d : Hop2d P 𝒜) (hd3 : Hopd3 P 𝒜) (h34 : Hop34 P 𝒜)
    (h4F : Hop4F P 𝒜 L) (h46 : Step46 𝒜 H) (h67 : Step67 𝒜 H) (hM : L.Mgf) (he : L.epsSpec ≤ eS)
    (hS : Smoothing P w) (hE : Entropy P p1 p2) (hD : Defer P cD) (n : ℕ) :
    win0 P 𝒜 n ≤ eps1 (τ := τ) p1 n + cD ^ n * (eps4 (τ := τ) p2 n + eS +
      R6 w n * R7 w * ∫⁻ x, B1 𝒜 H n x ∂(Rounded.inReal P.Abar w.a)) := by
  have h4 : win4 P 𝒜 L.fit n ≤ R6 w n * R7 w * ∫⁻ x, B1 𝒜 H n x ∂(Rounded.inReal P.Abar w.a) := by
    rw [mul_assoc]; refine (h46 hS n).trans ?_; gcongr; exact h67 n
  have h3 : wind P 𝒜 n ≤ eps4 (τ := τ) p2 n + eS +
      R6 w n * R7 w * ∫⁻ x, B1 𝒜 H n x ∂(Rounded.inReal P.Abar w.a) :=
    calc wind P 𝒜 n ≤ win4 P 𝒜 (fun _ _ _ => True) n + eps4 (τ := τ) p2 n :=
          (hd3 n).trans (h34 p1 p2 hE n)
      _ ≤ (R6 w n * R7 w * (∫⁻ x, B1 𝒜 H n x ∂(Rounded.inReal P.Abar w.a)) + eS)
            + eps4 (τ := τ) p2 n := by
          gcongr; exact (h4F H.sound hM n).trans (add_le_add h4 he)
      _ = _ := by ring
  calc win0 P 𝒜 n ≤ win1 P 𝒜 n + eps1 (τ := τ) p1 n := h01 p1 p2 hE n
    _ ≤ cD ^ n * wind P 𝒜 n + eps1 (τ := τ) p1 n := by
        gcongr; exact (h12 n).trans (h2d cD hD n)
    _ ≤ _ := by rw [add_comm]; gcongr

end Whiteout.General
