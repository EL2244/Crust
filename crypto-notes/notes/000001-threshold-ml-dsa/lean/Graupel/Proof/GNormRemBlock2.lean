import Graupel.Proof.GNormRemBeta
import Graupel.Proof.GNormRemBlock
import Graupel.Proof.Rejection.Chaos
open Graupel.Rejection.Abstract

open MeasureTheory Finset Real
open scoped Nat

namespace Mldsa.LawG.At120.Hrem

variable {ι : Type} [Fintype ι] [DecidableEq ι]

lemma okZ_spec {r b : ℕ} (h : okZ r b = true) :
    (ch r b).2.2.2 < 22 ∧ 0 < zE (ch r b).2.2.2 ∧ zE (ch r b).2.2.2 ≤ 1 ∧
      (1 ≤ zE (ch r b).2.2.2 ∨ hi b ≠ 0) := by
  simp only [okZ, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, ext_len] at h
  exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩

theorem block_a {d : ℕ → ℝ} (hd : DBH d) (r b : ℕ) (hz : okZ r b = true) (Ks : Finset ℕ)
    (hK : ∀ K ∈ Ks, lo b ≤ K ∧ (hi b = 0 ∨ K < hi b)) :
    ∑ K ∈ Ks, aRK d r K ≤ ((zpart r b : ℚ) : ℝ) := by
  obtain ⟨hi22, h0, h1, h2⟩ := okZ_spec hz
  set i := (ch r b).2.2.2 with hidx
  set z : ℝ := ((zE i : ℚ) : ℝ) with hzdef
  have hz0 : 0 < z := by rw [hzdef]; exact_mod_cast h0
  have hz1 : z ≤ 1 := by rw [hzdef]; exact_mod_cast h1
  have gen := (l2S0 (Fin 1)).gen d r z ((XE i : ℚ) : ℝ) Ks hz0.le (X_ext hd i hi22)
  unfold zpart
  rw [← hidx]
  split_ifs with hlt
  ·
    have hne : hi b ≠ 0 := by
      rcases h2 with h2 | h2
      · exact absurd h2 (not_le.2 hlt)
      · exact h2
    have hKle : ∀ K ∈ Ks, K ≤ hi b - 1 := fun K hK' => by
      rcases (hK K hK').2 with h | h
      · exact absurd h hne
      · omega
    have key : ∀ K ∈ Ks, aRK d r K ≤ aRK d r K * z ^ K * (1 / z) ^ (hi b - 1) := by
      intro K hK'
      have hp : z ^ (hi b - 1) ≤ z ^ K := pow_le_pow_of_le_one hz0.le hz1 (hKle K hK')
      have h3 : 1 ≤ z ^ K * (1 / z) ^ (hi b - 1) := by
        rw [one_div_pow, mul_one_div, le_div_iff₀ (by positivity), one_mul]; exact hp
      have := Num.aRK_nonneg d r K
      nlinarith
    calc ∑ K ∈ Ks, aRK d r K ≤ ∑ K ∈ Ks, aRK d r K * z ^ K * (1 / z) ^ (hi b - 1) :=
          sum_le_sum key
      _ = (∑ K ∈ Ks, aRK d r K * z ^ K) * (1 / z) ^ (hi b - 1) := by rw [sum_mul]
      _ ≤ ((XE i : ℚ) : ℝ) ^ r * (1 / z) ^ (hi b - 1) :=
          mul_le_mul_of_nonneg_right gen (by positivity)
      _ = _ := by rw [hzdef]; push_cast; ring
  ·
    have hz1' : z = 1 := le_antisymm hz1 (by
      have : (1 : ℚ) ≤ zE i := not_lt.1 hlt
      rw [hzdef]; exact_mod_cast this)
    rw [hz1'] at gen
    simp only [one_pow, mul_one] at gen
    simpa using gen

lemma Hn_cast : ((Hn : ℕ) : ℝ) = 20480 := by norm_num [Hn]

lemma Cn_eq (r : ℕ) : ((Cn r : ℚ) : ℝ) = ((Nat.choose 20480 r : ℕ) : ℝ) := by
  rw [Nat.choose_eq_descFactorial_div_factorial, Nat.cast_div (Nat.factorial_dvd_descFactorial _ _)
    (by positivity)]
  simp [Cn, Hn]

lemma betaQ_nonneg (r b : ℕ) : 0 ≤ betaQ r b := by
  unfold betaQ vq; split_ifs <;> positivity

lemma okB_spec {r b : ℕ} (h : okB r b = true) :
    ((ch r b).1 = 0 ∧ 1 ≤ (ch r b).2.1 ∧ 2 * (ch r b).2.1 ≤ lo b) ∨
    ((ch r b).1 ≠ 0 ∧ vq r b ≤ 1 ∧ 1 ≤ lo b ∧ 1 ≤ r ∧
      (1 + (((64 * Hn : ℕ) : ℚ) / ((64 * Hn + 2 * lo b * r : ℕ) : ℚ)) ^ 64) / 2 ≤ vq r b) := by
  unfold okB at h
  split_ifs at h with hk
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h; exact Or.inl ⟨hk, h⟩
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact Or.inr ⟨hk, h.1.1.1, h.1.1.2, h.1.2, h.2⟩

theorem beta_block {U : Matrix ι ι ℝ} (hU : Flat U) (hH : Fintype.card ι = 20480) {r b : ℕ}
    (hB : okB r b = true) (S : Finset ι) (hS : S.card = r) (hr : 1 ≤ r) {K : ℕ} (hK : lo b ≤ K) :
    betaS U S K ≤ ((betaQ r b : ℚ) : ℝ) := by
  rcases okB_spec hB with ⟨hk, hp, h2⟩ | ⟨hk, hv1, hL, -, hv⟩
  · have := beta_kh hU S (K := K) hp (h2.trans hK)
    rw [hS, hH] at this
    refine this.trans (le_of_eq ?_)
    have e : betaQ r b = (r : ℚ) * (df (ch r b).2.1 : ℚ) * ((r : ℚ) / Hn) ^ (ch r b).2.1 := by
      simp only [betaQ, hk, if_true]
    rw [e]; push_cast; rw [Hn_cast, df_eq]
  · have hSne : S.Nonempty := Finset.card_pos.1 (by omega)
    have hvR : (1 + (64 * (Fintype.card ι : ℝ) / (64 * Fintype.card ι + 2 * (lo b : ℕ) * S.card)) ^ 64)
        / 2 ≤ ((vq r b : ℚ) : ℝ) := by
      have := (Rat.cast_le (K := ℝ)).2 hv
      rw [hH, hS]
      push_cast at this ⊢
      rw [Hn_cast] at this
      exact this
    have := beta_tr hU S hSne hL hK (by exact_mod_cast hv1) hvR
    rw [hS, hH] at this
    refine this.trans (le_of_eq ?_)
    have e : betaQ r b = 2 * r * vq r b ^ (Hn / r) := by
      simp only [betaQ, hk, if_false]
    rw [e]; push_cast; rfl

theorem block_sq {d : ℕ → ℝ} {U : Matrix ι ι ℝ} (hc : Ctx d U) (r b : ℕ) (hr : 1 ≤ r)
    (hB : okB r b = true) (hz : okZ r b = true) (Ks : Finset ℕ)
    (hK : ∀ K ∈ Ks, lo b ≤ K ∧ (hi b = 0 ∨ K < hi b)) :
    ∑ K ∈ Ks, ∫ y, FrK d U r K y ^ 2 ∂(gaussian ι) ≤ ((termQ r b : ℚ) : ℝ) := by
  set C : ℝ := ((Fintype.card ι).choose r : ℝ) with hC
  set β : ℝ := ((betaQ r b : ℚ) : ℝ) with hβ
  have hβ0 : 0 ≤ β := by rw [hβ]; exact_mod_cast betaQ_nonneg r b
  have hm0 : 0 ≤ min 1 (C * β) := le_min zero_le_one (by positivity)
  have each : ∀ K ∈ Ks, ∫ y, FrK d U r K y ^ 2 ∂(gaussian ι) ≤ C * aRK d r K * min 1 (C * β) :=
    fun K hK' => (l2S0 ι).main d U r K β hc.db.d0 hc.flat.orth hβ0 fun S hS =>
      beta_block hc.flat hc.card hB S hS hr (hK K hK').1
  have ha := block_a hc.db r b hz Ks hK
  calc ∑ K ∈ Ks, ∫ y, FrK d U r K y ^ 2 ∂(gaussian ι) ≤ ∑ K ∈ Ks, C * aRK d r K * min 1 (C * β) :=
        sum_le_sum each
    _ = C * min 1 (C * β) * ∑ K ∈ Ks, aRK d r K := by
        rw [mul_sum]; exact sum_congr rfl fun K _ => by ring
    _ ≤ C * min 1 (C * β) * ((zpart r b : ℚ) : ℝ) := by gcongr
    _ = _ := by
        rw [hC, hc.card, ← Cn_eq, hβ]
        simp only [termQ]; push_cast; ring

end Mldsa.LawG.At120.Hrem
