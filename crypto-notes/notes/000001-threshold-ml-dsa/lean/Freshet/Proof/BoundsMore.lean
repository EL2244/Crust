import Freshet.Statement.BoundsMore
/-! # Proofs of the counts behind Theorems 1 and 3 -/
open Finset
open scoped BigOperators
namespace Freshet.BoundsMore

theorem twoAnswers_core : TwoAnswers := by
  intro R M N _ _ _ _ _ A W t z z' c c' h1 h2
  rw [map_sub, h1, h2, sub_smul]
  abel

/-- The sum over `j' ≠ j` is the whole sum less the term at `j`. -/
theorem sum_ne (J : ℕ) (f : Fin J → ℝ) (j : Fin J) :
    ∑ j', (if j = j' then 0 else f j') = ∑ j', f j' - f j := by
  have : ∑ j', f j' = ∑ j', (if j = j' then f j' else 0) + ∑ j', (if j = j' then 0 else f j') := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j' _ => ?_
    split_ifs <;> simp
  rw [this, Finset.sum_ite_eq]
  simp

theorem forkCount_core : ForkCount := by
  intro J p hp
  have hsq : (∑ j, p j) * (∑ j, p j) = ∑ j, ∑ j', p j * p j' := Finset.sum_mul_sum _ _ _ _
  have hsplit : ∑ j, ∑ j', (if j = j' then 0 else p j * p j') = ∑ j, ∑ j', p j * p j' - ∑ j, p j * p j := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => sum_ne J (fun j' => p j * p j') j
  have hle : ∑ j, p j * p j ≤ ∑ j, p j :=
    Finset.sum_le_sum fun j _ => by nlinarith [(hp j).1, (hp j).2]
  rw [hsplit, ← hsq]
  nlinarith

theorem ne_sum_nonneg {J : ℕ} (p : Fin J → ℝ) (hp : ∀ j, 0 ≤ p j) :
    0 ≤ ∑ j, ∑ j', (if j = j' then 0 else p j * p j') :=
  Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun j' _ => by
    split_ifs
    · exact le_rfl
    · exact mul_nonneg (hp j) (hp j')

theorem mean_mono {Ω : Type} [Fintype Ω] {w : Ω → ℝ} (hw : ∀ ω, 0 ≤ w ω) {f g : Ω → ℝ} (h : ∀ ω, f ω ≤ g ω) :
    mean w f ≤ mean w g :=
  Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (h ω) (hw ω)

theorem forkMarkov_core : ForkMarkov := by
  intro Ω _ J w p ε δ hw hp hδ hJ hmean
  have hJ' : (0 : ℝ) < J := by exact_mod_cast hJ
  have hpt : ∀ ω, (J * δ) * (if 1 + J * δ < ∑ j, p ω j then 1 else 0) ≤
      ∑ j, ∑ j', (if j = j' then 0 else p ω j * p ω j') := by
    intro ω
    split_ifs with hE
    · have h1 := forkCount_core J (p ω) (hp ω)
      have hJδ : 0 < J * δ := mul_pos hJ' hδ
      nlinarith
    · simpa using ne_sum_nonneg (p ω) fun j => (hp ω j).1
  have h2 : mean w (fun ω => (J * δ) * (if 1 + J * δ < ∑ j, p ω j then 1 else 0)) =
      (J * δ) * mean w (fun ω => if 1 + J * δ < ∑ j, p ω j then 1 else 0) := by
    unfold mean; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun ω _ => by ring
  have h3 := (mean_mono hw hpt).trans hmean
  rw [h2] at h3
  rw [le_div_iff₀ hδ]
  have hJδ : 0 < J * δ := mul_pos hJ' hδ
  nlinarith

/-- The mean chance of the view, by the forking count: at most `1/J + δ + (J - 1) ε / δ`. -/
theorem mean_chance (Ω : Type) [Fintype Ω] (J : ℕ) (w : Ω → ℝ) (p : Ω → Fin J → ℝ) (ε δ : ℝ)
    (hw : ∀ ω, 0 ≤ w ω) (hw1 : ∑ ω, w ω = 1) (hp : ∀ ω j, 0 ≤ p ω j ∧ p ω j ≤ 1) (hδ : 0 < δ) (hJ : 1 ≤ J)
    (hmean : mean w (fun ω => ∑ j, ∑ j', if j = j' then 0 else p ω j * p ω j') ≤ J * (J - 1) * ε) :
    mean w (fun ω => (∑ j, p ω j) / J) ≤ 1 / J + δ + (J - 1) * ε / δ := by
  have hJ' : (0 : ℝ) < J := by exact_mod_cast hJ
  have hbad := forkMarkov_core Ω J w p ε δ hw hp hδ hJ hmean
  have hpt : ∀ ω, (∑ j, p ω j) / J ≤ (1 / J + δ) + (if 1 + J * δ < ∑ j, p ω j then 1 else 0) := by
    intro ω
    have hS : ∑ j, p ω j ≤ J := by
      calc ∑ j, p ω j ≤ ∑ _j : Fin J, (1 : ℝ) := Finset.sum_le_sum fun j _ => (hp ω j).2
        _ = J := by simp
    split_ifs with hE
    · rw [div_le_iff₀ hJ']
      have : 0 ≤ (1 / (J : ℝ) + δ) * J := by positivity
      nlinarith
    · rw [div_le_iff₀ hJ']
      have : (1 / (J : ℝ) + δ) * J = 1 + J * δ := by field_simp
      push Not at hE
      linarith
  have h1 := mean_mono hw hpt
  have h2 : mean w (fun ω => (1 / J + δ) + (if 1 + J * δ < ∑ j, p ω j then 1 else 0)) =
      (1 / J + δ) + mean w (fun ω => if 1 + J * δ < ∑ j, p ω j then 1 else 0) := by
    unfold mean
    simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hw1, one_mul]
  linarith

theorem nonceCount_core : NonceCount := by
  intro Ω _ R w q ε δ hw hw1 hq hδ hR hmean
  exact mean_chance Ω R w q ε δ hw hw1 hq hδ hR hmean

end Freshet.BoundsMore
