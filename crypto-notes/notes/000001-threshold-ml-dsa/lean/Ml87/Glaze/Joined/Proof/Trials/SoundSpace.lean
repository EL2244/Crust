import Ml87.Glaze.Common.Tools.Mean
-- A copy of `Glaze.Joined.Proof.Trials.SoundSpace` at the constants of ML-DSA-87.
/-! # Sums over integers that lie apart -/
noncomputable section
namespace Glaze.Game.Joined.Trials
open Common hiding Vec
open Classical
open Finset hiding image
open scoped ENNReal
variable {h : ℤ → ℝ≥0∞} {D : ℕ}

/-- Points at least `D` apart. The one nearest zero costs 1, and each other one gets `D` integers toward it. -/
theorem tsum_apart {ι : Type} (b : ι → ℤ) (hD : 0 < D) (hb : ∀ i j, i ≠ j → (D : ℤ) ≤ |b i - b j|) (h1 : ∀ k, h k ≤ 1)
    (ha : ∀ k k', |k| ≤ |k'| → h k' ≤ h k) : ∑' i, h (b i) ≤ 1 + (∑' k, h k) / D := by
  rcases isEmpty_or_nonempty ι with e | e
  · simp
  obtain ⟨o, ho⟩ : ∃ o, ∀ i, (b o).natAbs ≤ (b i).natAbs := ⟨Function.argmin fun i => (b i).natAbs, fun i => Function.argmin_le (fun i => (b i).natAbs) i⟩
  rw [ENNReal.tsum_eq_add_tsum_ite o]
  refine add_le_add (h1 _) ((ENNReal.le_div_iff_mul_le (.inl (by simpa using hD.ne')) (.inl (by simp))).2 ?_)
  let φ (p : {i // i ≠ o} × Fin D) : ℤ := if b o < b p.1 then b p.1 - p.2 else b p.1 + p.2
  have inj : Function.Injective φ := by
    rintro ⟨⟨i, hi⟩, u⟩ ⟨⟨j, hj⟩, v⟩ e
    have := hb i o hi; have := hb j o hj; have := u.2; have := v.2
    simp only [φ] at e
    by_cases c : i = j
    · subst c; congr 1; ext; split_ifs at e <;> omega
    · have := hb i j c
      split_ifs at e <;> grind
  refine le_trans (le_of_eq ?_) ((ENNReal.tsum_le_tsum (f := fun p : {i // i ≠ o} × Fin D => h (b p.1)) fun p => ha _ _ ?_).trans
    (ENNReal.tsum_comp_le_tsum_of_injective inj h))
  · rw [ENNReal.tsum_prod']
    simp only [tsum_fintype, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ENNReal.tsum_mul_left]
    rw [mul_comm]
    refine congrArg _ (.trans (tsum_congr fun i => ?_) (tsum_subtype {i | i ≠ o} fun i => h (b i)).symm)
    by_cases c : i = o <;> simp [c]
  · have := hb _ o p.1.2; have := ho p.1; have := p.2.2
    simp only [φ]; split_ifs <;> grind

/-- Points with labels. Different labels lie at least `D` apart, and the weights of one label sum to at most `S`. -/
theorem tsum_labels {L : Type} (A : Set ℤ) (ℓ : ℤ → L) (W : ℤ → ℝ≥0∞) {S : ℝ≥0∞} (hD : 0 < D)
    (hb : ∀ k ∈ A, ∀ k' ∈ A, ℓ k ≠ ℓ k' → (D : ℤ) ≤ |k - k'|) (hS : ∀ o ∈ A, ∑' k : {k // k ∈ A ∧ ℓ k = ℓ o}, W k ≤ S) (h1 : ∀ k, h k ≤ 1)
    (ha : ∀ k k', |k| ≤ |k'| → h k' ≤ h k) : ∑' k : A, h k * W k ≤ S * (1 + (∑' k, h k) / D) := by
  let g (k : A) : ℓ '' A := ⟨ℓ k, k, k.2, rfl⟩
  have (l : ℓ '' A) : ∃ o ∈ A, ℓ o = l ∧ ∀ k ∈ A, ℓ k = l → o.natAbs ≤ k.natAbs := by
    obtain ⟨o, ⟨a, b⟩, c⟩ := (measure Int.natAbs).wf.has_min {k | k ∈ A ∧ ℓ k = l} l.2
    exact ⟨o, a, b, fun k x y => not_lt.1 (c k ⟨x, y⟩)⟩
  choose o oA oℓ om using this
  rw [← ENNReal.tsum_fiberwise _ g, mul_comm]
  refine le_trans ?_ (mul_le_mul_left (tsum_apart o hD (fun i j n => hb _ (oA i) _ (oA j) (by rw [oℓ, oℓ]; exact fun e => n (Subtype.ext e))) h1 ha) S)
  rw [← ENNReal.tsum_mul_right]
  refine ENNReal.tsum_le_tsum fun l => le_trans ?_ (mul_le_mul_right (hS _ (oA l)) _)
  rw [← ENNReal.tsum_mul_left]
  let ψ (k : g ⁻¹' {l}) : {k // k ∈ A ∧ ℓ k = ℓ (o l)} := ⟨k.1, k.1.2, (congrArg Subtype.val k.2).trans (oℓ l).symm⟩
  refine le_trans (ENNReal.tsum_le_tsum fun k => mul_le_mul_left (ha _ _ ?_) _)
    (ENNReal.tsum_comp_le_tsum_of_injective (f := ψ) (fun a b e => Subtype.ext (Subtype.ext (Subtype.mk.inj e))) fun k => h (o l) * W k)
  have := om l k.1 k.1.2 (congrArg Subtype.val k.2)
  rw [Int.abs_eq_natAbs, Int.abs_eq_natAbs]; exact_mod_cast this

end Glaze.Game.Joined.Trials
