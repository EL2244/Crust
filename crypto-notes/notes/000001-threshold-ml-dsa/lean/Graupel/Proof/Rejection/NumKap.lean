import Graupel.Proof.Rejection.NumKapAna
import Graupel.Proof.Rejection.NumSpec
open Graupel.Rejection.Abstract

open MeasureTheory ProbabilityTheory Finset
open scoped Nat

namespace Mldsa.LawG.Num.Kap

def S0 (p : ℕ) (t : ℚ) : ℚ := ∑ j ∈ range (p + 1), if 2 ≤ j then (co p 0 j : ℚ) * t ^ (j - 2) else 0
def Sm (p m : ℕ) (t : ℚ) : ℚ :=
  ∑ j ∈ range (p - 1 + 1), if 1 ≤ j then (co (p - 1) m j : ℚ) * t ^ (j - 1) else 0
def far (q : ℕ) (t : ℚ) : ℚ := S0 (2 * q) t / q +
  ∑ m ∈ Icc 2 31, Sm (2 * q) m t ^ 2 / (((2 * m)! : ℚ) * (theta m * nu2 (2 * q) m))
def cell (q D K : ℕ) (L : List ℕ) (i : ℕ) : Bool :=
  Nat.ble (33 ^ q * ∑ j ∈ range (2 * q + 1), L.getD j 0 * (i + 1) ^ (2 * q - j))
    (32 ^ q * (i ^ 2 + K * D ^ 2) ^ q)
def chk (q D n K : ℕ) (L : List ℕ) : Bool :=
  (List.range (2 * q + 1)).all (fun j => Nat.ble (co (2 * q) 0 j * D ^ j) (L.getD j 0)) &&
    (List.range n).all (cell q D K L) && decide (far q ((D : ℚ) / n) ≤ K)

lemma theta_pos (m : ℕ) : (0 : ℝ) < (theta m : ℚ) := by
  have : (0 : ℚ) < theta m := by unfold theta; positivity
  exact_mod_cast this

lemma nu2_pos (p m : ℕ) (hm : 2 ≤ m) : (0 : ℝ) < (nu2 p m : ℚ) := by
  have : (0 : ℚ) < nu2 p m := by
    unfold nu2
    have : (0 : ℚ) < m := by exact_mod_cast (by omega : 0 < m)
    split_ifs <;> positivity
  exact_mod_cast this

lemma sum_theta : ∑ m ∈ Icc 2 31, 1 / ((theta m : ℚ) : ℝ) ≤ 1 / 32 := by
  have : ∑ m ∈ Icc 2 31, 1 / theta m ≤ (1 / 32 : ℚ) := by decide +kernel
  have h := (Rat.cast_le (K := ℝ)).2 this
  push_cast at h
  exact h

lemma near {q D n K : ℕ} {L : List ℕ} (hq : 1 ≤ q) (hD : 0 < D)
    (h1 : ∀ j < 2 * q + 1, co (2 * q) 0 j * D ^ j ≤ L.getD j 0) (h2 : ∀ i < n, cell q D K L i = true)
    {B ψ : ℝ} (hψ : ψ ^ q = II (2 * q) 0 B) (hB : |B| < n / D) : 33 / 32 * ψ ≤ B ^ 2 + K := by
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  set i := ⌊|B| * D⌋₊ with hi
  have hb0 : 0 ≤ |B| * D := by positivity
  have hin : i < n := (Nat.floor_lt hb0).2 (by rwa [lt_div_iff₀ hD'] at hB)
  have lo : (i : ℝ) ≤ |B| * D := Nat.floor_le hb0
  have hi' : |B| * D ≤ i + 1 := (Nat.lt_floor_add_one _).le
  have hc := h2 i hin
  unfold cell at hc
  rw [Nat.ble_eq] at hc
  have hc' := (Nat.cast_le (α := ℝ)).2 hc
  push_cast at hc'
  have hN : II (2 * q) 0 B * (D : ℝ) ^ (2 * q) ≤
      ∑ j ∈ range (2 * q + 1), (L.getD j 0 : ℝ) * ((i : ℝ) + 1) ^ (2 * q - j) := by
    refine (mul_le_mul_of_nonneg_right ((le_abs_self _).trans (II_le _ _ _)) (by positivity)).trans ?_
    rw [sum_mul]
    refine sum_le_sum fun j hj => ?_
    have hj' : j < 2 * q + 1 := mem_range.1 hj
    have a1 : (co (2 * q) 0 j : ℝ) * (D : ℝ) ^ j ≤ (L.getD j 0 : ℝ) := by exact_mod_cast h1 j hj'
    have a2 : (|B| * D) ^ (2 * q - j) ≤ ((i : ℝ) + 1) ^ (2 * q - j) := pow_le_pow_left₀ hb0 hi' _
    have e : (D : ℝ) ^ (2 * q) = D ^ j * D ^ (2 * q - j) := by rw [← pow_add]; congr 1; omega
    calc _ = ((co (2 * q) 0 j : ℝ) * (D : ℝ) ^ j) * (|B| * D) ^ (2 * q - j) := by
          rw [e, mul_pow]; ring
      _ ≤ _ := mul_le_mul a1 a2 (by positivity) (by positivity)
  have hsq : (i : ℝ) ^ 2 + K * D ^ 2 ≤ (B ^ 2 + K) * D ^ 2 := by
    have := pow_le_pow_left₀ (Nat.cast_nonneg i) lo 2
    rw [mul_pow, sq_abs] at this
    linarith
  have h3 : ((i : ℝ) ^ 2 + K * D ^ 2) ^ q ≤ (B ^ 2 + K) ^ q * (D : ℝ) ^ (2 * q) := by
    rw [pow_mul, ← mul_pow]; exact pow_le_pow_left₀ (by positivity) hsq _
  have h4 : (33 * ψ) ^ q * (D : ℝ) ^ (2 * q) ≤ (32 * (B ^ 2 + K)) ^ q * (D : ℝ) ^ (2 * q) := by
    rw [mul_pow, mul_pow, hψ, mul_assoc, mul_assoc]
    calc _ ≤ _ := mul_le_mul_of_nonneg_left hN (by positivity)
      _ ≤ _ := hc'
      _ ≤ _ := mul_le_mul_of_nonneg_left h3 (by positivity)
  have h5 := le_of_mul_le_mul_right h4 (by positivity)
  have h6 := le_of_pow_le_pow_left₀ (by omega : q ≠ 0) (by positivity) h5
  linarith

lemma far0 {q : ℕ} (hq : 1 ≤ q) {t : ℚ} {B ψ : ℝ} (hψ0 : 0 ≤ ψ) (hψ : ψ ^ q = II (2 * q) 0 B)
    (hB : 1 ≤ |B| * t) : B ^ 2 ≤ ψ ∧ ψ - B ^ 2 ≤ (S0 (2 * q) t / q : ℚ) := by
  have hB0 : B ≠ 0 := by rintro rfl; norm_num at hB
  have hx : 0 < B ^ 2 := by positivity
  have h1 : B ^ 2 ≤ ψ := by
    refine le_of_pow_le_pow_left₀ (by omega : q ≠ 0) hψ0 ?_
    rw [hψ, ← pow_mul]; exact pow_le_II (even_two_mul q) B
  refine ⟨h1, ?_⟩
  have h2 := bern hq hx h1
  have h3 : II (2 * q) 0 B ≤ |B| ^ (2 * q) + ∑ j ∈ range (2 * q + 1),
      (if 2 ≤ j then (co (2 * q) 0 j : ℝ) * |B| ^ (2 * q - j) else 0) := by
    refine ((le_abs_self _).trans (II_le _ _ _)).trans (le_of_eq ?_)
    obtain ⟨r, hr⟩ : ∃ r, 2 * q + 1 = r + 1 + 1 := ⟨2 * q - 1, by omega⟩
    rw [hr, sum_range_succ', sum_range_succ', sum_range_succ', sum_range_succ']
    simp [co_zero_zero, co_zero_one]
    ring
  have h4 := maj_le (co (2 * q) 0) (2 * q) 2 (by omega) (abs_nonneg B) hB
  have e1 : |B| ^ (2 * q) = (B ^ 2) ^ q := by rw [pow_mul, sq_abs]
  have e2 : |B| ^ (2 * q - 2) = (B ^ 2) ^ (q - 1) := by
    rw [show 2 * q - 2 = 2 * (q - 1) by omega, pow_mul, sq_abs]
  have e3 : ((S0 (2 * q) t : ℚ) : ℝ) = ∑ j ∈ range (2 * q + 1),
      (if 2 ≤ j then (co (2 * q) 0 j : ℝ) * (t : ℝ) ^ (j - 2) else 0) := by
    unfold S0; push_cast; refine sum_congr rfl fun j _ => ?_; split_ifs <;> simp
  rw [← e3, e2] at h4
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hp : 0 < (B ^ 2) ^ (q - 1) := pow_pos hx _
  rw [Rat.cast_div, Rat.cast_natCast, le_div_iff₀ hq']
  refine le_of_mul_le_mul_left ?_ hp
  rw [hψ] at h2
  nlinarith

lemma farm {q : ℕ} (hq : 1 ≤ q) {m : ℕ} (hm : 1 ≤ m) {t : ℚ} {B ψ : ℝ} (h1 : B ^ 2 ≤ ψ)
    (hB : 1 ≤ |B| * t) :
    II (2 * q - 1) m B ^ 2 ≤ ((Sm (2 * q) m t : ℚ) : ℝ) ^ 2 * ψ ^ (2 * q - 2) := by
  have h3 : |II (2 * q - 1) m B| ≤ ∑ j ∈ range (2 * q - 1 + 1),
      (if 1 ≤ j then (co (2 * q - 1) m j : ℝ) * |B| ^ (2 * q - 1 - j) else 0) := by
    refine (II_le _ _ _).trans (le_of_eq ?_)
    rw [sum_range_succ', sum_range_succ']
    simp [co_zero _ _ hm]
  have h4 := maj_le (co (2 * q - 1) m) (2 * q - 1) 1 (by omega) (abs_nonneg B) hB
  have e3 : ((Sm (2 * q) m t : ℚ) : ℝ) = ∑ j ∈ range (2 * q - 1 + 1),
      (if 1 ≤ j then (co (2 * q - 1) m j : ℝ) * (t : ℝ) ^ (j - 1) else 0) := by
    unfold Sm; push_cast; refine sum_congr rfl fun j _ => ?_; split_ifs <;> simp
  rw [← e3] at h4
  have h5 := pow_le_pow_left₀ (abs_nonneg _) (h3.trans h4) 2
  rw [sq_abs, mul_pow, ← pow_mul, mul_comm (2 * q - 1 - 1) 2, pow_mul, sq_abs,
    show 2 * q - 1 - 1 = 2 * q - 2 by omega] at h5
  rw [mul_comm _ (ψ ^ _)]
  exact h5.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (sq_nonneg B) h1 _) (sq_nonneg _))

theorem chk_sound {q D n K : ℕ} {L : List ℕ} (hq : 1 ≤ q) (hD : 0 < D) (hn : 0 < n)
    (hc : chk q D n K L = true) (hν : NuOK (2 * q)) (A : ℝ) :
    nrm gaussian₁ (2 * q) (fun y => A + h' 2 y) ^ 2 - A ^ 2 +
      ∑ m ∈ Icc 2 31, jA q A m ^ 2 / (((theta m : ℚ) : ℝ) * ((nu2 (2 * q) m : ℚ) : ℝ)) ≤ K / 2 := by
  simp only [chk, Bool.and_eq_true, List.all_eq_true, List.mem_range, Nat.ble_eq,
    decide_eq_true_eq] at hc
  obtain ⟨⟨c1, c2⟩, c3⟩ := hc
  have hψ := psi_pow hq A
  have hj := jA_sq hq A
  have hH := jA_le hq A
  set s := nrm gaussian₁ (2 * q) (fun y => A + h' 2 y) ^ 2 with hs
  have hs0 : 0 ≤ s := sq_nonneg _
  have hB2 : (√2 * A) ^ 2 = 2 * A ^ 2 := by rw [mul_pow, Real.sq_sqrt (by norm_num)]
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rcases lt_or_ge |√2 * A| (n / D) with hB | hB
  · have h1 := near hq hD c1 c2 hψ hB
    have h2 : ∑ m ∈ Icc 2 31, jA q A m ^ 2 / (((theta m : ℚ) : ℝ) * ((nu2 (2 * q) m : ℚ) : ℝ))
        ≤ s * (1 / 32) := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left sum_theta hs0)
      rw [mul_sum]
      refine sum_le_sum fun m hm => ?_
      have hm2 := (mem_Icc.1 hm).1
      have a := hν m hm2
      push_cast at a
      have t := theta_pos m
      have v := nu2_pos (2 * q) m hm2
      rw [div_le_iff₀ (mul_pos t v)]
      calc _ ≤ s * ((nu2 (2 * q) m : ℚ) : ℝ) := (hH m).trans (mul_le_mul_of_nonneg_left a hs0)
        _ = _ := by field_simp
    linarith
  · have hB' : 1 ≤ |√2 * A| * (((D : ℚ) / n : ℚ) : ℝ) := by
      push_cast
      rw [div_le_iff₀ hD'] at hB
      rw [← mul_div_assoc, le_div_iff₀ hn']; linarith
    obtain ⟨h1, h2⟩ := far0 hq (by positivity) hψ hB'
    have hB0 : √2 * A ≠ 0 := by intro e; rw [e] at hB'; norm_num at hB'
    have hψ0 : 0 < 2 * s := lt_of_lt_of_le (by positivity) h1
    have h3 : ∑ m ∈ Icc 2 31, jA q A m ^ 2 / (((theta m : ℚ) : ℝ) * ((nu2 (2 * q) m : ℚ) : ℝ)) ≤
        (∑ m ∈ Icc 2 31, ((Sm (2 * q) m ((D : ℚ) / n) : ℚ) : ℝ) ^ 2 /
          (((2 * m)! : ℝ) * (((theta m : ℚ) : ℝ) * ((nu2 (2 * q) m : ℚ) : ℝ)))) / 2 := by
      rw [sum_div]
      refine sum_le_sum fun m hm => ?_
      have hm2 := (mem_Icc.1 hm).1
      have t := theta_pos m
      have v := nu2_pos (2 * q) m hm2
      have a := farm hq (by omega : 1 ≤ m) h1 hB'
      have b : jA q A m ^ 2 ≤ ((Sm (2 * q) m ((D : ℚ) / n) : ℚ) : ℝ) ^ 2 / (2 * ((2 * m)! : ℝ)) := by
        rw [hj m, div_le_div_iff₀ (by positivity) (by positivity)]
        calc _ ≤ _ := mul_le_mul_of_nonneg_right a (by positivity)
          _ = _ := by ring
      calc _ ≤ _ := div_le_div_of_nonneg_right b (mul_pos t v).le
        _ = _ := by field_simp
    have h4 := (Rat.cast_le (K := ℝ)).2 c3
    unfold far at h4
    rw [Rat.cast_add, Rat.cast_sum] at h4
    simp only [Rat.cast_div (Sm _ _ _ ^ 2), Rat.cast_pow, Rat.cast_mul, Rat.cast_natCast] at h4
    linarith

end Mldsa.LawG.Num.Kap
