import Common.Ladder.Proof.Each
import Common.Ladder.Statement.Convolve
/-! # Hybrids over independent samples -/
noncomputable section
namespace Common.Ladder
open Classical Finset Function
open scoped ENNReal
variable {Q A β : Type} {R : Q → Type} {N : ℕ}

/-- The first `j` coordinates come from `p`, and the others from `p'`. -/
def upTo (p p' : PMF β) (j : ℕ) : Fin N → PMF β := fun i => if i.val < j then p else p'
theorem at_eq (p p' : PMF β) (τ : Fin N) (κ : PMF β) :
    (fun i => if i < τ then p else if i = τ then κ else p') = update (upTo p p' τ) τ κ := by
  funext i
  by_cases h : i = τ
  · subst h; simp
  · rw [update_of_ne h, upTo, if_neg h]; rfl
theorem update_real (p p' : PMF β) (τ : Fin N) : update (upTo p p' τ) τ p = upTo p p' (τ + 1) := by
  funext i
  by_cases h : i = τ
  · subst h; simp [upTo]
  · rw [update_of_ne h, upTo, upTo]
    have : i.val ≠ τ.val := fun e => h (Fin.ext e)
    exact if_congr (by omega) rfl rfl
theorem update_ideal (p p' : PMF β) (τ : Fin N) : update (upTo p p' τ) τ p' = upTo p p' τ := by
  funext i
  by_cases h : i = τ
  · subst h; simp [upTo]
  · rw [update_of_ne h]
theorem upTo_zero (p p' : PMF β) : (upTo p p' 0 : Fin N → PMF β) = fun _ => p' := by funext i; simp [upTo]
theorem upTo_last (p p' : PMF β) : (upTo p p' N : Fin N → PMF β) = fun _ => p := by funext i; simp [upTo]
/-- Drawing the challenge from `κ` and putting it at place `τ`. -/
theorem same_at {γ : Type} (p p' κ : PMF β) (τ : Fin N) (f : (Fin N → β) → Prog Q R γ) :
    Same (sample κ >>= fun t => sample (each N fun i => if i < τ then p else if i = τ then pure t else p') >>= f)
      (sample (each N (update (upTo p p' τ) τ κ)) >>= f) := by
  simp only [at_eq]
  rw [← bind_each_update]
  exact (Same.sample_bind κ (fun x => each N (update (upTo p p' τ) τ (pure x))) f).symm
theorem telescope (H : ℕ → ℝ) : ∑ τ : Fin N, (H (τ + 1) - H τ) = H N - H 0 := by
  rw [Fin.sum_univ_eq_sum_range (fun j => H (j + 1) - H j), sum_range_sub]

theorem samples : Samples := fun W N χ D => by
  let H : ℕ → ℝ := fun j => W.env.Pr (W.matrix >>= fun a =>
    sample (each N (upTo (image a.2 <$> χ) (unif (Vec 6 Fq)) j)) >>= D a)
  have step : ∀ τ : Fin N, W.mlwe χ (atSample χ D τ) = H (τ + 1) - H τ := fun τ => by
    unfold World.mlwe lwe
    congr 1 <;> refine Same.pr (Same.right _ fun a => ?_) _
    · refine ((Same.sample_map χ (image a.2) (atSample χ D τ a)).symm.trans (same_at _ _ _ τ (D a))).trans ?_
      rw [update_real]
    · refine (same_at _ _ _ τ (D a)).trans ?_
      rw [update_ideal]
  simp only [step]
  rw [telescope]
  unfold lwe
  congr 1 <;> refine Same.pr (Same.right _ fun a => ?_) _
  · rw [upTo_last, pmf_map, each_map N (fun _ => χ) fun _ => image a.2]
    exact (Same.sample_map _ _ (D a)).symm
  · rw [upTo_zero, each_unif]
end Common.Ladder
