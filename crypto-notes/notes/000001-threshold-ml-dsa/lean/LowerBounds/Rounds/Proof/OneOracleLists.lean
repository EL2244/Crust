import LowerBounds.Rounds.Proof.OneOracleSplit
import LowerBounds.Rounds.Proof.Guess
/-! The host after the average over the family: if each forger with a guess is dear, some coalition of the coordinator
and `f` hosts lists with a share `f (σ - 2^{-11})/(n - 1)`, on average over the family. -/
noncomputable section
namespace LowerBounds.Rounds
open Classical Function Finset LowerBounds.Oracle Fips204

variable {n ℓ nb : ℕ} {Ω St Msg Cl : Type} [Inhabited St]

/-- Some set carries at least the mean. -/
theorem exists_avg_le {ι : Type} (s : Finset ι) (hs : s.Nonempty) (a : ι → ℝ) (c : ℝ)
    (h : c ≤ (∑ i ∈ s, a i) / s.card) : ∃ i ∈ s, c ≤ a i := by
  by_contra hn
  push Not at hn
  have hc : (0 : ℝ) < s.card := by exact_mod_cast hs.card_pos
  have : ∑ i ∈ s, a i < ∑ _i ∈ s, c := sum_lt_sum_of_nonempty hs hn
  rw [sum_const, nsmul_eq_mul, le_div_iff₀ hc] at *
  linarith

namespace Signer
variable (S : Signer n ℓ nb Ω St Msg) (X₀ : Xof) (b : Bound) (c₀ : Chal) (T : Move (Pk × (Fin n → St)) Cl) (D f : ℕ)
variable [Fintype Ω]

set_option exponentiation.threshold 600 in
/-- **The host, after the average.** Given the couplings of signing and of the forgers with a guess to the family, and a
level of 192 against each forger with a guess, some coalition lists with the share of the claim. -/
theorem one_oracle_lists {Q q : ℕ} (hf : 0 < f) (hfn : f + 1 < n) (σ : ℝ) (hσ : σ ≤ S.signs X₀ b c₀ T D f)
    (hA : S.signs X₀ b c₀ T D f ≤ avg (fun r : Fam ℓ nb => pr fun x : Str 64 × Ω × (Str 64 → W1 → Str 48) =>
      S.famSignsOk X₀ b c₀ T D f r x.1 x.2.1 x.2.2) + Q / 2 ^ 512)
    (hC : avg (fun r : Fam ℓ nb => pr fun x : Str 64 × Ω × (Str 64 → W1 → Str 48) =>
      S.famLoneE X₀ b c₀ D r x.1 x.2.1 x.2.2) ≤ ∑ t ∈ range (q + 1), S.guess X₀ b D t + 1 / 2 ^ 118)
    (hlev : ∀ t ≤ q, S.guess X₀ b D t * 2 ^ 192 ≤ Q + q + 4) (hQq : Q + q ≤ 2 ^ 90) :
    ∃ F ∈ S.sets f, f * (σ - 1 / 2 ^ 11) / (n - 1) ≤ avg fun r : Fam ℓ nb =>
      pr fun x : Str 64 × Ω × (Str 64 → W1 → Str 48) => S.famHashesE X₀ b c₀ T D F r x.1 x.2.1 x.2.2 := by
  have hn' : (0 : ℝ) < n - 1 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast (by omega : 2 ≤ n)
    linarith
  have hsets : (S.sets f).Nonempty := powersetCard_nonempty.2 (by
    rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]; omega)
  -- The forgers with a guess.
  have hg := guess_sum_proof q (Q + q + 4) 192 (fun t => S.guess X₀ b D t) fun t ht => by
    have := hlev t ht; push_cast; linarith
  have hnum : ((q : ℝ) + 1) * ((Q + q + 4 : ℕ) : ℝ) / 2 ^ 192 + 1 / 2 ^ 118 + Q / 2 ^ 512 ≤ 1 / 2 ^ 11 := by
    have h1 : (q : ℝ) + 1 ≤ 2 ^ 90 + 1 := by
      have : (q : ℝ) ≤ 2 ^ 90 := by exact_mod_cast (by omega : q ≤ 2 ^ 90)
      linarith
    have h2 : ((Q + q + 4 : ℕ) : ℝ) ≤ 2 ^ 90 + 4 := by push_cast; exact_mod_cast (by omega : Q + q + 4 ≤ 2 ^ 90 + 4)
    have h3 : (Q : ℝ) ≤ 2 ^ 90 := by exact_mod_cast (by omega : Q ≤ 2 ^ 90)
    have h4 : ((q : ℝ) + 1) * ((Q + q + 4 : ℕ) : ℝ) ≤ (2 ^ 90 + 1) * (2 ^ 90 + 4) :=
      mul_le_mul h1 h2 (by positivity) (by positivity)
    have h5 : ((q : ℝ) + 1) * ((Q + q + 4 : ℕ) : ℝ) / 2 ^ 192 + 1 / 2 ^ 118 + Q / 2 ^ 512 ≤
        (2 ^ 90 + 1) * (2 ^ 90 + 4) / 2 ^ 192 + 1 / 2 ^ 118 + 2 ^ 90 / 2 ^ 512 := by gcongr
    have h6 : ((2 : ℝ) ^ 90 + 1) * (2 ^ 90 + 4) / 2 ^ 192 + 1 / 2 ^ 118 + 2 ^ 90 / 2 ^ 512 ≤ 1 / 2 ^ 11 := by
      norm_num
    linarith
  -- Signing splits into a host beside the coordinator, or the coordinator alone.
  have hsplit : avg (fun r : Fam ℓ nb => pr fun x : Str 64 × Ω × (Str 64 → W1 → Str 48) =>
      S.famSignsOk X₀ b c₀ T D f r x.1 x.2.1 x.2.2) ≤
      avg (fun r : Fam ℓ nb => pr fun x : Str 64 × Ω × (Str 64 → W1 → Str 48) =>
        S.famSgQ X₀ b c₀ T D f r x.1 x.2.1 x.2.2) +
      avg (fun r : Fam ℓ nb => pr fun x : Str 64 × Ω × (Str 64 → W1 → Str 48) =>
        S.famLoneE X₀ b c₀ D r x.1 x.2.1 x.2.2) := by
    rw [← avg_add]; exact avg_mono fun r => S.fam_someone X₀ b c₀ T D f r
  have hsq : σ - 1 / 2 ^ 11 ≤ avg fun r : Fam ℓ nb => pr fun x : Str 64 × Ω × (Str 64 → W1 → Str 48) =>
      S.famSgQ X₀ b c₀ T D f r x.1 x.2.1 x.2.2 := by
    push_cast at hg hnum
    linarith
  -- The share of each coalition.
  have hsh : f / (n - 1) * avg (fun r : Fam ℓ nb => pr fun x : Str 64 × Ω × (Str 64 → W1 → Str 48) =>
      S.famSgQ X₀ b c₀ T D f r x.1 x.2.1 x.2.2) ≤
      (∑ F ∈ S.sets f, avg fun r : Fam ℓ nb => pr fun x : Str 64 × Ω × (Str 64 → W1 → Str 48) =>
        S.famHashesE X₀ b c₀ T D F r x.1 x.2.1 x.2.2) / (S.sets f).card := by
    have e : ∀ g : Finset (Fin n) → Fam ℓ nb → ℝ,
        (∑ F ∈ S.sets f, avg fun r => g F r) / (S.sets f).card = avg fun r => (∑ F ∈ S.sets f, g F r) / (S.sets f).card :=
      fun g => by simp only [div_eq_mul_inv]; rw [avg_mul_right, avg_sum]
    rw [e, ← avg_mul_left]
    exact avg_mono fun r => S.fam_share X₀ b c₀ T D f hf hfn r
  refine exists_avg_le _ hsets _ _ (le_trans ?_ hsh)
  rw [mul_div_right_comm]
  exact mul_le_mul_of_nonneg_left hsq (div_nonneg (Nat.cast_nonneg _) hn'.le)

end Signer
end LowerBounds.Rounds
