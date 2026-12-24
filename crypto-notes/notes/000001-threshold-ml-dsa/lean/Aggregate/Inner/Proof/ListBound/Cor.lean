import Aggregate.Inner.Proof.ListBound.Bound

namespace Aggregate.Circuit.ListBound
open Finset

theorem sum_lin_mul_lin (a b c d : ℝ) (N : ℕ) :
    ∑ j ∈ range N, (a - b * j) * (c - d * j)
      = N * a * c - (a * d + b * c) * (N * (N - 1) / 2) + b * d * ((N - 1) * N * (2 * N - 1) / 6) := by
  induction N with
  | zero => simp
  | succ N ih => rw [sum_range_succ, ih]; push_cast; ring

theorem psi_le (D B : ℕ) (hD : 1 ≤ D) (hB : 1 ≤ B) : psi D B ≤ 4 * D * B := by
  unfold psi
  obtain ⟨D, rfl⟩ : ∃ k, D = k + 1 := ⟨D - 1, by omega⟩
  obtain ⟨B, rfl⟩ : ∃ k, B = k + 1 := ⟨B - 1, by omega⟩
  have h1 : 2 * (D + 1) - 1 = 2 * D + 1 := by omega
  have h2 : 2 * (B + 1) - 1 = 2 * B + 1 := by omega
  have h3 : B + 1 - 2 * (D + 1) - 1 ≤ B := by omega
  rw [h1, h2]
  nlinarith

theorem surplus (D r m s N M H1 l : ℝ) (hD : 0 < D) (hl : 0 < l) (hm : 3 ≤ m)
    (hs : s = (m + 1 / 2) * r) (hs3 : 7 / 2 ≤ s) (hN1 : s ≤ N) (hN2 : N - 1 < s)
    (hM : D * s ≤ M) (hH : l * s ^ 2 / 3 ≤ H1) :
    D * r ^ 2 * (m * m * H1 - (m * l + 1 * H1) * (m * (m - 1) / 2) + 1 * l * ((m - 1) * m * (2 * m - 1) / 6))
      < N * M * H1 - (M * l + D * H1) * (N * (N - 1) / 2) + D * l * ((N - 1) * N * (2 * N - 1) / 6) := by
  obtain ⟨u, rfl⟩ : ∃ u, N = s + u := ⟨N - s, by ring⟩
  have hu0 : 0 ≤ u := by linarith
  have hu1 : u < 1 := by linarith
  obtain ⟨μ, rfl⟩ : ∃ μ, M = D * s + μ := ⟨M - D * s, by ring⟩
  have hμ : 0 ≤ μ := by linarith
  obtain ⟨η, rfl⟩ : ∃ η, H1 = l * s ^ 2 / 3 + η := ⟨H1 - l * s ^ 2 / 3, by ring⟩
  have hη : 0 ≤ η := by linarith
  have hw : 0 ≤ u * (1 - u) := mul_nonneg hu0 (by linarith)
  have a1 : 0 ≤ μ * ((s + u) * (l * s ^ 2 / 3 + η - l * ((s + u - 1) / 2))) := by
    have : 0 ≤ s ^ 2 / 3 - (s + u - 1) / 2 := by nlinarith
    have : 0 ≤ l * s ^ 2 / 3 + η - l * ((s + u - 1) / 2) := by nlinarith [mul_nonneg hl.le this]
    positivity
  have a2 : 0 ≤ η * (D * (s + u * (1 - u)) / 2 + D * r ^ 2 / 8) := by positivity
  have a3 : 0 < l * D * (s / 6 + u * (1 - u) * (s ^ 2 - 3 * s - 2 * u + 1) / 6) := by
    have : 0 ≤ s ^ 2 - 3 * s - 2 * u + 1 := by nlinarith
    have : 0 ≤ u * (1 - u) * (s ^ 2 - 3 * s - 2 * u + 1) := mul_nonneg hw this
    have : 0 < s / 6 + u * (1 - u) * (s ^ 2 - 3 * s - 2 * u + 1) / 6 := by linarith
    positivity
  have a4 : 0 ≤ l * D * r ^ 2 * (s ^ 2 / 24 + (m ^ 3 - m) / 6) := by
    have : 0 ≤ m ^ 3 - m := by nlinarith [mul_nonneg (by linarith : 0 ≤ m) (by nlinarith : 0 ≤ m ^ 2 - 1)]
    positivity
  have key : (s + u) * (D * s + μ) * (l * s ^ 2 / 3 + η)
        - ((D * s + μ) * l + D * (l * s ^ 2 / 3 + η)) * ((s + u) * (s + u - 1) / 2)
        + D * l * ((s + u - 1) * (s + u) * (2 * (s + u) - 1) / 6)
      - D * r ^ 2 * (m * m * (l * s ^ 2 / 3 + η) - (m * l + 1 * (l * s ^ 2 / 3 + η)) * (m * (m - 1) / 2)
        + 1 * l * ((m - 1) * m * (2 * m - 1) / 6))
      = μ * ((s + u) * (l * s ^ 2 / 3 + η - l * ((s + u - 1) / 2)))
        + η * (D * (s + u * (1 - u)) / 2 + D * r ^ 2 / 8)
        + l * D * (s / 6 + u * (1 - u) * (s ^ 2 - 3 * s - 2 * u + 1) / 6)
        + l * D * r ^ 2 * (s ^ 2 / 24 + (m ^ 3 - m) / 6) := by
    subst hs; ring
  linarith

theorem small_terms (D r t : ℝ) (hD : 7 ≤ D) (hr0 : 0 < r) (hr : 2 ≤ r ^ 2) (ht : 7 / 2 ≤ t) :
    2 * t ^ 2 * r ^ 2 / 3 + D * (r ^ 2 - 1) + (r + 1) ≤ 0.11 * D * r ^ 3 * t ^ 2 := by
  have hr1 : 1.414 ≤ r := by nlinarith
  have ht2 : 12.25 ≤ t ^ 2 := by nlinarith
  have h1 : 2 * t ^ 2 * r ^ 2 / 3 ≤ 0.0675 * D * r ^ 3 * t ^ 2 := by
    have : 2 / 3 ≤ 0.0675 * (D * r) := by nlinarith
    have h := mul_le_mul_of_nonneg_right this (by positivity : 0 ≤ t ^ 2 * r ^ 2)
    nlinarith
  have h2 : D * (r ^ 2 - 1) ≤ 0.032 * D * r ^ 3 * t ^ 2 := by
    have : r ^ 2 - 1 ≤ 0.39 * r ^ 3 := by
      nlinarith [mul_nonneg hr0.le (sq_nonneg (r - 1.71)), sq_nonneg (r - 1.71)]
    have h3 : 0.39 * r ^ 3 ≤ 0.032 * r ^ 3 * t ^ 2 := by
      have : 0 ≤ r ^ 3 := by positivity
      nlinarith
    have h := mul_le_mul_of_nonneg_left (this.trans h3) (by linarith : 0 ≤ D)
    linarith
  have h3 : r + 1 ≤ 0.0105 * D * r ^ 3 * t ^ 2 := by
    have h4 : r + 1 ≤ 0.9 * r ^ 3 := by nlinarith
    have h5 : 85.75 ≤ D * t ^ 2 := by nlinarith
    have h6 := mul_le_mul_of_nonneg_right h5 (by positivity : 0 ≤ r ^ 3)
    nlinarith [pow_pos hr0 3]
  linarith

theorem count_lt (D r t A l B H ψ : ℝ) (hD : 7 ≤ D) (hr0 : 0 < r) (hr : 2 ≤ r ^ 2) (ht : 7 / 2 ≤ t)
    (hl : 0 < l) (hA : D * r ≤ A) (hB1 : 1 ≤ B) (hB : B < t * r) (hH0 : 0 ≤ H) (hH : H < l * (t * r) ^ 2 / 3)
    (hψ0 : 0 ≤ ψ) (hψ : ψ ≤ 4 * D * B) :
    (2 * B - 1) * H + l * (D * r ^ 2 - D - 1) * B + (D * r ^ 2 - D) / (A - D) * (l * B + H * ψ)
      < l * (D * r ^ 2) * t ^ 3 * r ^ 2 * (4 * (1 + r⁻¹) / 3 + 0.11) := by
  have hr1 : 1.414 ≤ r := by nlinarith
  set s := t * r with hs
  have hs0 : 0 < s := by positivity
  have hD0 : 0 < D := by linarith
  have hAD : 0 < D * (r - 1) := mul_pos hD0 (by linarith)
  have hq : (D * r ^ 2 - D) / (A - D) ≤ r + 1 := by
    rw [div_le_iff₀ (by nlinarith)]
    have : (r + 1) * (D * r - D) ≤ (r + 1) * (A - D) := by gcongr
    nlinarith
  have e1 : (2 * B - 1) * H < 2 * s * (l * s ^ 2 / 3) := by
    have : (2 * B - 1) * H ≤ 2 * s * H := by gcongr; linarith
    have : 2 * s * H < 2 * s * (l * s ^ 2 / 3) := by gcongr
    linarith
  have e2 : l * (D * r ^ 2 - D - 1) * B ≤ l * (D * (r ^ 2 - 1)) * s := by
    have : 0 ≤ D * r ^ 2 - D - 1 := by nlinarith
    have h' : D * r ^ 2 - D - 1 ≤ D * (r ^ 2 - 1) := by linarith
    have h'' : 0 ≤ D * (r ^ 2 - 1) := by linarith
    gcongr
  have e3 : l * B + H * ψ ≤ l * s + (l * s ^ 2 / 3) * (4 * D * s) := by
    have : ψ ≤ 4 * D * s := hψ.trans (by gcongr)
    gcongr
  have e4 : (D * r ^ 2 - D) / (A - D) * (l * B + H * ψ) ≤ (r + 1) * (l * s + (l * s ^ 2 / 3) * (4 * D * s)) := by
    have : 0 ≤ l * B + H * ψ := by positivity
    gcongr
  have h5 := mul_le_mul_of_nonneg_left (small_terms D r t hD hr0 hr ht) (by positivity : 0 ≤ l * s)
  have key : l * (D * r ^ 2) * t ^ 3 * r ^ 2 * (4 * (1 + r⁻¹) / 3 + 0.11)
      = (r + 1) * ((l * s ^ 2 / 3) * (4 * D * s)) + l * s * (0.11 * D * r ^ 3 * t ^ 2) := by
    rw [hs]; field_simp
  have key2 : l * s * (2 * t ^ 2 * r ^ 2 / 3 + D * (r ^ 2 - 1) + (r + 1))
      = 2 * s * (l * s ^ 2 / 3) + l * (D * (r ^ 2 - 1)) * s + (r + 1) * (l * s) := by
    rw [hs]; ring
  rw [key]
  nlinarith

set_option maxHeartbeats 800000 in
theorem cor2_params (n D A l m : ℕ) (hD : 7 ≤ D) (hρ : 2 * D ≤ n) (hl : 1 ≤ l) (hm : 3 ≤ m) (_hAn : A ≤ n)
    (hA : (1 + 1 / (2 * (m : ℝ))) * Real.sqrt (n * D) ≤ A) :
    ∃ B H M : ℕ, 1 ≤ B ∧ 1 ≤ H ∧ 1 ≤ M ∧ D < A ∧ M ≤ m * A ∧ D * B < M ∧ l * B ≤ H ∧ m ≤ B + 1 ∧
      n * ∑ b ∈ Finset.range m, (m - b) * (H + 1 - l * b)
        < ∑ j ∈ Finset.range (B + 1), (M - D * j) * (H + 1 - l * j) ∧
      ((mcaBound n D A l B H : ℚ) : ℝ)
        < l * n * ((m : ℝ) + 1 / 2) ^ 3 / ((D : ℝ) / n) * (4 * (1 + Real.sqrt ((D : ℝ) / n)) / 3 + 0.11) ∧
      (l : ℝ) * n * ((m : ℝ) + 1 / 2) ^ 3 / ((D : ℝ) / n) * (4 * (1 + Real.sqrt ((D : ℝ) / n)) / 3 + 0.11)
        < 8 * l * n * ((m : ℝ) + 1 / 2) ^ 3 / (3 * ((D : ℝ) / n)) := by
  have hD' : (7 : ℝ) ≤ D := by exact_mod_cast hD
  have hρ' : 2 * (D : ℝ) ≤ n := by exact_mod_cast hρ
  have hl' : (1 : ℝ) ≤ l := by exact_mod_cast hl
  have hm' : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have hD0 : (0 : ℝ) < D := by linarith
  have hn0 : (0 : ℝ) < n := by linarith
  set r := Real.sqrt ((n : ℝ) / D) with hr
  have hr0 : 0 < r := Real.sqrt_pos.2 (by positivity)
  have hrr : r ^ 2 = n / D := Real.sq_sqrt (by positivity)
  have hn : (n : ℝ) = D * r ^ 2 := by rw [hrr]; field_simp
  have hr2 : 2 ≤ r ^ 2 := by rw [hrr, le_div_iff₀ hD0]; exact hρ'
  have hr1 : 1.414 ≤ r := by nlinarith only [hr0, hr2]
  have hsq : Real.sqrt (n * D) = D * r := by
    rw [hn, show (D : ℝ) * r ^ 2 * D = (D * r) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  have hsρ : Real.sqrt ((D : ℝ) / n) = r⁻¹ := by rw [hr, ← Real.sqrt_inv, inv_div]
  rw [hsq] at hA
  set t : ℝ := m + 1 / 2 with ht
  have ht' : 7 / 2 ≤ t := by linarith
  set s := t * r with hs
  have hst : t ≤ s := by nlinarith only [hs, ht', hr1]
  have hs3 : 7 / 2 ≤ s := by linarith
  have hmA : D * s ≤ m * A := by
    have : (m : ℝ) * ((1 + 1 / (2 * (m : ℝ))) * (D * r)) = D * s := by
      rw [hs, ht]; field_simp
    rw [← this]; gcongr
  have hADr : D * r ≤ A := by
    have : (D : ℝ) * r ≤ (1 + 1 / (2 * (m : ℝ))) * (D * r) := by
      have : 0 ≤ 1 / (2 * (m : ℝ)) * (D * r) := by positivity
      linarith
    linarith
  obtain ⟨B, hBN⟩ : ∃ B : ℕ, ⌈s⌉₊ = B + 1 := ⟨⌈s⌉₊ - 1, by
    have : 0 < ⌈s⌉₊ := Nat.ceil_pos.2 (by linarith)
    omega⟩
  obtain ⟨H, hHN⟩ : ∃ H : ℕ, ⌈l * s ^ 2 / 3⌉₊ = H + 1 := ⟨⌈l * s ^ 2 / 3⌉₊ - 1, by
    have : 0 < ⌈l * s ^ 2 / 3⌉₊ := Nat.ceil_pos.2 (by positivity)
    omega⟩
  set M := ⌈D * s⌉₊ with hM
  have hB1 : s ≤ B + 1 := by have := Nat.le_ceil s; rw [hBN] at this; exact_mod_cast this
  have hB2 : (B : ℝ) < s := Nat.lt_ceil.1 (by omega)
  have hH1 : l * s ^ 2 / 3 ≤ H + 1 := by
    have := Nat.le_ceil (l * s ^ 2 / 3); rw [hHN] at this; exact_mod_cast this
  have hH2 : (H : ℝ) < l * s ^ 2 / 3 := Nat.lt_ceil.1 (by omega)
  have hM1 : D * s ≤ M := Nat.le_ceil _
  have hBpos : 1 ≤ B := by
    have : (1 : ℝ) < B + 1 - 1 := by linarith
    have : (1 : ℝ) < B := by linarith
    exact_mod_cast this.le
  have hDB : D * B < M := by
    have : (D : ℝ) * B < M := lt_of_lt_of_le (by gcongr) hM1
    exact_mod_cast this
  have hlB : l * B ≤ H := by
    have h1 : (B : ℝ) < s ^ 2 / 3 := by nlinarith only [hB2, hs3]
    have : (l : ℝ) * B < H + 1 := by
      calc (l : ℝ) * B < l * (s ^ 2 / 3) := by gcongr
        _ = l * s ^ 2 / 3 := by ring
        _ ≤ H + 1 := hH1
    have : l * B < H + 1 := by exact_mod_cast this
    omega
  have hmB : m ≤ B + 1 := by
    have : (m : ℝ) ≤ B + 1 := by linarith
    exact_mod_cast this
  have hDA : D < A := by
    have h1 : (D : ℝ) * 1 < D * r := mul_lt_mul_of_pos_left (by linarith only [hr1]) hD0
    have : (D : ℝ) < A := by linarith only [h1, hADr]
    exact_mod_cast this
  refine ⟨B, H, M, hBpos, (Nat.mul_le_mul hl hBpos).trans hlB, by omega, hDA, ?_, hDB, hlB, hmB, ?_, ?_, ?_⟩
  · rw [hM, Nat.ceil_le]; exact_mod_cast hmA
  · have e1 : ((∑ b ∈ range m, (m - b) * (H + 1 - l * b) : ℕ) : ℝ)
        = ∑ b ∈ range m, ((m : ℝ) - 1 * b) * ((H + 1 : ℝ) - l * b) := by
      rw [Nat.cast_sum]
      refine sum_congr rfl fun b hb => ?_
      have hb' := mem_range.1 hb
      have : l * b ≤ H + 1 := (Nat.mul_le_mul_left l (by omega : b ≤ B)).trans (by omega)
      rw [Nat.cast_mul, Nat.cast_sub hb'.le, Nat.cast_sub this]; push_cast; ring
    have e2 : ((∑ j ∈ range (B + 1), (M - D * j) * (H + 1 - l * j) : ℕ) : ℝ)
        = ∑ j ∈ range (B + 1), ((M : ℝ) - D * j) * ((H + 1 : ℝ) - l * j) := by
      rw [Nat.cast_sum]
      refine sum_congr rfl fun j hj => ?_
      have hj' := mem_range.1 hj
      have h1 : l * j ≤ H + 1 := (Nat.mul_le_mul_left l (by omega : j ≤ B)).trans (by omega)
      have h2 : D * j ≤ M := (Nat.mul_le_mul_left D (by omega : j ≤ B)).trans hDB.le
      rw [Nat.cast_mul, Nat.cast_sub h2, Nat.cast_sub h1]; push_cast; ring
    have := surplus D r m s (B + 1) M (H + 1) l hD0 (by linarith) hm' hs hs3 hB1 (by linarith) hM1 hH1
    rw [← Nat.cast_lt (α := ℝ), Nat.cast_mul, e1, e2, sum_lin_mul_lin, sum_lin_mul_lin, hn]
    push_cast
    exact this
  · have hψ : ((psi D B : ℕ) : ℝ) ≤ 4 * D * B := by exact_mod_cast psi_le D B (by omega) hBpos
    have := count_lt D r t A l B H (psi D B) hD' hr0 hr2 ht' (by linarith) hADr (by exact_mod_cast hBpos) hB2
      (by positivity) hH2 (by positivity) hψ
    unfold mcaBound
    push_cast
    rw [hsρ]
    have e : (l : ℝ) * n * t ^ 3 / (D / n) = l * (D * r ^ 2) * t ^ 3 * r ^ 2 := by
      rw [hn]; field_simp
    rw [e, hn]
    exact this
  · rw [hsρ]
    have hri : r⁻¹ ≤ 0.75 := by rw [inv_le_comm₀ hr0 (by norm_num)]; norm_num; linarith
    have hpos : 0 < (l : ℝ) * n * t ^ 3 / (D / n) := by positivity
    have e : 8 * (l : ℝ) * n * t ^ 3 / (3 * (D / n)) = l * n * t ^ 3 / (D / n) * (8 / 3) := by
      field_simp
    rw [e]
    gcongr
    linarith

end Aggregate.Circuit.ListBound
