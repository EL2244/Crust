import Pingo.Coin.Statement.Lack
import Pingo.Coin.Proof.Log

/-! # The derived numbers of the rows

Each formula reads `ln 2` in a monotone way, so two rational bounds on it turn the claim into inequalities between
rationals, which the kernel checks on each row. -/
noncomputable section
namespace Pingo.Coin.Proof
open Finset

/-- The inequalities between rationals that give the values of a row. -/
def Check (r : Row) : Prop :=
  ((r.Bt : ℚ) * logHi * 10 ^ 4 ≤ 2 ^ 22 * r.B4 ∧ (2 : ℚ) ^ 22 * r.B4 ≤ (r.Bt + 1) * logLo * 10 ^ 4) ∧
  (1 < r.v0 ∧ ((r.v0 : ℚ) - 1) * logHi * 100 ≤ 256 * r.level2 ∧ (256 : ℚ) * r.level2 ≤ r.v0 * logLo * 100) ∧
  (1 < r.v1 ∧ ((r.v1 : ℚ) - 1) * logHi * 100 ≤ 256 * (r.level2 + 600) ∧
    (256 : ℚ) * (r.level2 + 600) ≤ r.v1 * logLo * 100) ∧
  r.far = 256 * ((r.v0 + r.v1 + 8192) / 512) ∧
  (256 ∣ r.far ∧ |(r.far : ℚ) - (2 ^ 12 - 128 + (r.v0 + r.v1) / 2)| < 128) ∧
  ((r.half : ℚ) - 1 / 2 ≤ 2 ^ 26 * r.Bt ^ 2 * logLo ∧ (2 : ℚ) ^ 26 * r.Bt ^ 2 * logHi < r.half + 1 / 2) ∧
  ((r.theta : ℚ) ≤ 2 ^ 63 * (1 + 226 / 10 ^ 4 * r.Bt / 2 ^ 14 + 256 / 10 ^ 5 / logHi) ∧
    (2 : ℚ) ^ 63 * (1 + 226 / 10 ^ 4 * r.Bt / 2 ^ 14 + 256 / 10 ^ 5 / logLo) < r.theta + 1) ∧
  (45 ≤ r.extra ∧ 2574 ^ 2 * r.sets < 10 ^ 4 * 4 ^ (r.extra - 44) ∧ 10 ^ 4 * 4 ^ (r.extra - 45) ≤ 2574 ^ 2 * r.sets ∧
    (r.sets : ℚ) ≤ ((2 ^ (r.extra - 44) - 1 / 2 ^ 39) / (2574 / 100)) ^ 2)

instance (r : Row) : Decidable (Check r) := by unfold Check; infer_instance

lemma check_rows : ∀ r ∈ rows, Check r := by decide +kernel

lemma logLo_pos : (0 : ℝ) < logLo := by exact_mod_cast (by decide +kernel : (0 : ℚ) < logLo)

lemma ceil_eq {v a : ℕ} (hv : 1 < v) (h1 : ((v : ℚ) - 1) * logHi * 100 ≤ 256 * a) (h2 : (256 : ℚ) * a ≤ v * logLo * 100) :
    (v : ℤ) = ⌈(a : ℝ) / 100 / delta⌉ := by
  have h1' : ((v : ℝ) - 1) * logHi * 100 ≤ 256 * a := by exact_mod_cast h1
  have h2' : (256 : ℝ) * a ≤ v * logLo * 100 := by exact_mod_cast h2
  have hv' : (1 : ℝ) < v := by exact_mod_cast hv
  symm
  rw [Int.ceil_eq_iff, lt_div_iff₀ delta_pos, div_le_iff₀ delta_pos, delta]
  push_cast
  constructor
  · nlinarith [lt_logHi]
  · nlinarith [logLo_lt]

lemma values_of_check {r : Row} (h : Check r) : r.Values := by
  obtain ⟨⟨b1, b2⟩, ⟨a0, a1, a2⟩, ⟨c0, c1, c2⟩, hf, ⟨n1, n2⟩, ⟨h1, h2⟩, ⟨t1, t2⟩, e0, e1, e2, e3⟩ := h
  have lp := log_pos
  have dp := delta_pos
  refine ⟨?_, ceil_eq a0 a1 a2, ?_, hf, ⟨n1, ?_⟩, ?_, ?_, ⟨by omega, e1, fun e he => ?_⟩, fun m => ⟨?_, fun b hb => ?_⟩⟩
  · have b1' : (r.Bt : ℝ) * logHi * 10 ^ 4 ≤ 2 ^ 22 * r.B4 := by exact_mod_cast b1
    have b2' : (2 : ℝ) ^ 22 * r.B4 ≤ (r.Bt + 1) * logLo * 10 ^ 4 := by exact_mod_cast b2
    have e : varpi * r.B = 2 ^ 22 * r.B4 / 10 ^ 4 / Real.log 2 := by
      unfold varpi delta Row.B; field_simp; norm_num
    have p : (0 : ℝ) ≤ r.Bt := Nat.cast_nonneg _
    symm
    rw [Int.floor_eq_iff, e, le_div_iff₀ lp, div_lt_iff₀ lp]
    push_cast
    constructor
    · nlinarith [lt_logHi]
    · nlinarith [logLo_lt]
  · have := ceil_eq (a := r.level2 + 600) c0 (by exact_mod_cast c1) (by exact_mod_cast c2)
    rw [this, Row.level]
    congr 2
    push_cast
    ring
  · have := (Rat.cast_lt (K := ℝ)).2 n2
    push_cast at this
    exact this
  · have h1' : (r.half : ℝ) - 1 / 2 ≤ 2 ^ 26 * r.Bt ^ 2 * logLo := by
      have := (Rat.cast_le (K := ℝ)).2 h1
      push_cast at this
      exact this
    have h2' : (2 : ℝ) ^ 26 * r.Bt ^ 2 * logHi < r.half + 1 / 2 := by
      have := (Rat.cast_lt (K := ℝ)).2 h2
      push_cast at this
      exact this
    have e : 2 ^ 62 * (r.Bt : ℝ) ^ 2 / (varpi ^ 2 * delta) = 2 ^ 26 * r.Bt ^ 2 * Real.log 2 := by
      unfold varpi delta; field_simp; ring
    have p : (0 : ℝ) ≤ 2 ^ 26 * r.Bt ^ 2 := by positivity
    symm
    rw [round_eq, Int.floor_eq_iff, e]
    push_cast
    constructor
    · nlinarith [mul_le_mul_of_nonneg_left logLo_lt.le p]
    · nlinarith [mul_le_mul_of_nonneg_left lt_logHi.le p]
  · have t1' : (r.theta : ℝ) ≤ 2 ^ 63 * (1 + 226 / 10 ^ 4 * r.Bt / 2 ^ 14 + 256 / 10 ^ 5 / logHi) := by
      have := (Rat.cast_le (K := ℝ)).2 t1
      push_cast at this
      exact this
    have t2' : (2 : ℝ) ^ 63 * (1 + 226 / 10 ^ 4 * r.Bt / 2 ^ 14 + 256 / 10 ^ 5 / logLo) < r.theta + 1 := by
      have := (Rat.cast_lt (K := ℝ)).2 t2
      push_cast at this
      exact this
    have e : 2 ^ 63 / delta * (delta + 0.0226 * (r.Bt / varpi) + 1 / 10 ^ 5) =
        2 ^ 63 * (1 + 226 / 10 ^ 4 * r.Bt / 2 ^ 14 + 256 / 10 ^ 5 / Real.log 2) := by
      unfold varpi delta; field_simp; norm_num; ring
    have u1 : (256 / 10 ^ 5 : ℝ) / logHi ≤ 256 / 10 ^ 5 / Real.log 2 :=
      div_le_div_of_nonneg_left (by norm_num) lp lt_logHi.le
    have u2 : (256 / 10 ^ 5 : ℝ) / Real.log 2 ≤ 256 / 10 ^ 5 / logLo :=
      div_le_div_of_nonneg_left (by norm_num) logLo_pos logLo_lt.le
    symm
    rw [Int.floor_eq_iff, e]
    push_cast
    constructor
    · linarith
    · linarith
  · by_contra c
    have : 4 ^ e ≤ 4 ^ (r.extra - 45) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have he' : 2574 ^ 2 * r.sets < 10 ^ 4 * 4 ^ e := he
    omega
  · obtain ⟨e, he⟩ : ∃ e, r.extra = e + 44 := ⟨r.extra - 44, by omega⟩
    rw [he, Nat.add_sub_cancel] at e3
    have e3' : (r.sets : ℝ) ≤ ((2 ^ e - 1 / 2 ^ 39) / (2574 / 100)) ^ 2 := by
      have := (Rat.cast_le (K := ℝ)).2 e3
      push_cast at this
      exact this
    have one : (1 : ℝ) ≤ 2 ^ e := one_le_pow₀ one_le_two
    have s : √r.sets ≤ (2 ^ e - 1 / 2 ^ 39) / (2574 / 100) :=
      Real.sqrt_le_iff.2 ⟨div_nonneg (by linarith [show (1 : ℝ) / 2 ^ 39 ≤ 1 by norm_num]) (by norm_num), e3'⟩
    rw [le_div_iff₀ (by norm_num)] at s
    have pm : (0 : ℝ) < 2 ^ m := by positivity
    show 9 * 2.86 * (2 : ℝ) ^ (m + 43) * √r.sets + 2 ^ (m + 4) ≤ 2 ^ (m + r.extra) / 2
    rw [he, pow_add, pow_add, pow_add, pow_add]
    nlinarith [mul_le_mul_of_nonneg_left s pm.le]
  · by_contra c
    obtain ⟨e, he⟩ : ∃ e, r.extra = e + 45 := ⟨r.extra - 45, by omega⟩
    rw [he, Nat.add_sub_cancel] at e2
    have e2' : (10 : ℝ) ^ 4 * 4 ^ e ≤ 2574 ^ 2 * r.sets := by exact_mod_cast e2
    have s : 2 ^ e / (2574 / 100) ≤ √r.sets := by
      refine Real.le_sqrt_of_sq_le ?_
      rw [div_pow, div_le_iff₀ (by norm_num), ← pow_mul, mul_comm e 2, pow_mul]
      norm_num at e2' ⊢
      linarith
    rw [div_le_iff₀ (by norm_num)] at s
    have hb' : 9 * 2.86 * (2 : ℝ) ^ (m + 43) * √r.sets + 2 ^ (m + 4) ≤ 2 ^ b / 2 := hb
    have le : (2 : ℝ) ^ b ≤ 2 ^ (m + (e + 44)) := pow_le_pow_right₀ one_le_two (by omega)
    have pm : (0 : ℝ) < 2 ^ m := by positivity
    rw [pow_add, pow_add] at hb' le
    nlinarith [mul_le_mul_of_nonneg_left s pm.le]

theorem rowValues : RowValues := fun r hr => values_of_check (check_rows r hr)

lemma sizes_rows : ∀ r ∈ rows, (1 ≤ r.f ∧ 2 * r.f + 1 ≤ r.T ∧ r.T ≤ r.N ∧ r.T ≤ 17) ∧
    (r.f + 1 ≤ r.active ∧ r.active ≤ r.T ∧ r.T - r.f ≤ r.N - r.active + 1) ∧ (400 < r.B4 ∧ r.B4 ≤ 1700) ∧
    (1 ≤ r.nE ∧ r.nE ≤ 21) ∧ (r.v0 < r.v1 ∧ r.v1 < 2 ^ 12) ∧ (256 * r.nE ≤ r.far ∧ r.far + 256 ≤ 2 ^ 13) ∧
    (r.key = .stock ∨ r.key = .family → r.active = r.f + 1) ∧ (2 * (32 * 1183 ^ 2) ≤ r.V1 ∧ 2 * 1183 ^ 2 ≤ r.V2) ∧
    1200 ^ 2 < r.V2 ∧ 645 ^ 2 * r.V1 < 4010 ^ 2 * r.V2 := by
  decide +kernel

theorem rowSizes : RowSizes := ⟨rfl, fun r hr =>
  let ⟨a, b, c, d, e, g, h, i, j⟩ := sizes_rows r hr
  ⟨a, b, c, d, e, g, h, i, j⟩⟩

/-- The room in units of `δ`: 2,736 or more on both sides. -/
lemma room_rows : ∀ r ∈ rows, r.v1 + 2735 ≤ r.far ∧ r.far + 255 + 2736 ≤ r.v0 + 2 ^ 13 := by decide +kernel

theorem room : Room := by
  have a := Real.log_two_gt_d9
  have b := Real.log_two_lt_d9
  refine ⟨⟨by unfold delta; linarith, by unfold delta; linarith⟩, fun r hr => ?_⟩
  obtain ⟨h1, h2⟩ := room_rows r hr
  have h1' : (r.v1 : ℝ) + 2735 ≤ r.far := by exact_mod_cast h1
  have h2' : (r.far : ℝ) + 255 + 2736 ≤ r.v0 + 2 ^ 13 := by exact_mod_cast h2
  have d : 7.39 ≤ 2736 * delta := by unfold delta; linarith
  exact ⟨d.trans (mul_le_mul_of_nonneg_right (by linarith) delta_pos.le),
    d.trans (mul_le_mul_of_nonneg_right (by linarith) delta_pos.le)⟩

end Pingo.Coin.Proof
