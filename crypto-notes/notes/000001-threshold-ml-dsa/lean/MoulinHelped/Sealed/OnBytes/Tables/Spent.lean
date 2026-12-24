import MoulinHelped.Proof.ByteSpent
/-! # A stream spends its words with chance at most 2^-4000 -/
open Common Moulin
noncomputable section
namespace MoulinHelped.Byte
open Classical Finset Shared.Games Moulin.Proof MoulinHelped
open Moulin.Engine (nth)
open scoped ENNReal

set_option exponentiation.threshold 4100 in
theorem union_far {N R D a b x : ℕ} (e : 3 * R = N + D) (hD : 4000 ≤ D) (hR : R ≤ N)
    (h1 : a ≤ N.choose R * (b ^ R * x ^ (N - R))) (h2 : 8 * b ≤ x) : a * 2 ^ 4000 ≤ x ^ N := by
  have c : N.choose R ≤ 2 ^ N := Nat.choose_le_two_pow N R
  have s1 : a * 8 ^ R ≤ 2 ^ N * x ^ N := by
    calc a * 8 ^ R ≤ N.choose R * (b ^ R * x ^ (N - R)) * 8 ^ R := Nat.mul_le_mul_right _ h1
      _ = N.choose R * ((8 * b) ^ R * x ^ (N - R)) := by rw [mul_pow]; ring
      _ ≤ 2 ^ N * (x ^ R * x ^ (N - R)) := Nat.mul_le_mul c (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h2 R))
      _ = 2 ^ N * x ^ N := by rw [← pow_add, Nat.add_sub_cancel' hR]
  have s2 : (8 : ℕ) ^ R = 2 ^ N * 2 ^ D := by rw [show (8 : ℕ) = 2 ^ 3 by norm_num, ← pow_mul, e, pow_add]
  rw [s2, ← mul_assoc, mul_comm a, mul_assoc] at s1
  have s3 : a * 2 ^ D ≤ x ^ N := Nat.le_of_mul_le_mul_left s1 (by positivity)
  exact (Nat.mul_le_mul_left a (Nat.pow_le_pow_right (by norm_num) hD)).trans s3


set_option exponentiation.threshold 4100 in
set_option linter.constructorNameAsVariable false in
theorem spent_few (w bits m : ℕ) (hbad : 8 * #{B : Fin w → Fin 256 | m ≤ wordOf bits w B} ≤ 256 ^ w) :
    #{U : Fin nWords → Fin w → Fin 256 | (keptOf m bits w U).length < 2 ^ 21} * 2 ^ 4000 ≤ (256 ^ w) ^ nWords := by
  have hE : ∀ U ∈ (univ.filter fun U : Fin nWords → Fin w → Fin 256 => (keptOf m bits w U).length < 2 ^ 21),
      2 ^ 21 + 1025 ≤ #{i | U i ∈ (univ.filter fun B : Fin w → Fin 256 => m ≤ wordOf bits w B)} := by
    intro U hU
    rw [mem_filter, len_kept] at hU
    have e1 : (univ.filter fun i => U i ∈ (univ.filter fun B : Fin w → Fin 256 => m ≤ wordOf bits w B)) =
        univ.filter fun i => ¬ wordOf bits w (U i) < m := by ext i; simp
    rw [e1, Finset.filter_not, card_sdiff, Finset.inter_univ, card_univ, Fintype.card_fin]
    have : #{i | wordOf bits w (U i) < m} < 2 ^ 21 := hU.2
    generalize #{i | wordOf bits w (U i) < m} = c at this ⊢
    have hn : nWords = 2 ^ 22 + 1024 := rfl
    rw [hn]
    omega
  have u := union_count _ (2 ^ 21 + 1025) _ hE
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at u
  exact union_far (D := 2 ^ 21 + 2051) three_R (by norm_num) R_le u hbad

theorem spent_below (m w bits K : ℕ) (hw : w * nWords ≤ 2 ^ 25) (hb : w = (m.log2 + 1 + 7) / 8) (hbits : bits = m.log2 + 1)
    (hK : 256 ^ w = K * 2 ^ bits) (h8 : 8 * (K * (2 ^ bits - m)) ≤ 256 ^ w) :
    (unif Stream).toOuterMeasure {s | s.Spent m} ≤ .ofReal (1 / 2 ^ 4000) := by
  have E : {s : Stream | s.Spent m} = words w hw ⁻¹' {U | (keptOf m bits w U).length < 2 ^ 21} := by
    ext s; simp only [Set.mem_ofPred_eq, Set.mem_preimage, Stream.Spent, kept_eq m w hw hb, hbits]
  have c := spent_few w bits m (by rw [card_bad w bits m K hK]; exact h8)
  have hC : Fintype.card (Fin nWords → Fin w → Fin 256) = (256 ^ w) ^ nWords := by
    simp only [Fintype.card_fun, Fintype.card_fin]
  have C0 : (256 ^ w) ^ nWords ≠ 0 := pow_ne_zero _ (pow_ne_zero _ (by norm_num))
  rw [E, ← PMF.toOuterMeasure_map_apply, words_law, PMF.toOuterMeasure_uniformOfFintype_apply, Fintype.card_subtype, hC]
  simp only [Set.mem_ofPred_eq]
  generalize #{U : Fin nWords → Fin w → Fin 256 | (keptOf m bits w U).length < 2 ^ 21} = a at c ⊢
  generalize (256 ^ w) ^ nWords = C at c C0 ⊢
  have key : (a : ℝ≥0∞) * 2 ^ 4000 ≤ C := by exact_mod_cast c
  have p0 : (2 : ℝ≥0∞) ^ 4000 ≠ 0 := pow_ne_zero _ two_ne_zero
  have pt : (2 : ℝ≥0∞) ^ 4000 ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofNat_ne_top
  have b0 : (C : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 C0
  have bt : (C : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have r : ENNReal.ofReal (1 / 2 ^ 4000) = 1 / 2 ^ 4000 := by
    rw [one_div, ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat, one_div]
  refine le_of_le_of_eq ?_ r.symm
  generalize (2 : ℝ≥0∞) ^ 4000 = T at p0 pt key ⊢
  refine (ENNReal.div_le_iff b0 bt).2 ?_
  calc (a : ℝ≥0∞) = (a : ℝ≥0∞) * T / T := (ENNReal.mul_div_cancel_right p0 pt).symm
    _ ≤ (C : ℝ≥0∞) / T := ENNReal.div_le_div_right key _
    _ = 1 / T * (C : ℝ≥0∞) := by rw [ENNReal.div_eq_inv_mul, one_div]
theorem spent_far : ∀ m ∈ [Moulin.P, q], (unif Stream).toOuterMeasure {s | s.Spent m} ≤ .ofReal (1 / 2 ^ 4000) := by
  intro m hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl
  · exact spent_below Moulin.P 6 44 16 (by norm_num [nWords]) (by rw [log2_P]) (by rw [log2_P]) (by norm_num)
      (by norm_num [Moulin.P])
  · exact spent_below q 3 23 2 (by norm_num [nWords]) (by rw [log2_q]) (by rw [log2_q]) (by norm_num)
      (by norm_num [q])
end MoulinHelped.Byte
