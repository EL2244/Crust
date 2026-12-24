import QuorumLock.Proof.Span.Codim
/-! # Lower bounds on the exponent for five multipliers -/
namespace QuorumLock
open Finset

theorem needed_lt (r N u : ℕ) (hN : 0 < N) (hr : 0 < r) (hu : 0 < u) :
    min r ((r * u + N - 1) / N) * N < r * u + N := by
  have h1 := Nat.div_mul_le_self (r * u + N - 1) N
  have h2 := Nat.mul_le_mul_right N (min_le_right r ((r * u + N - 1) / N))
  have := Nat.mul_pos hr hu
  omega

theorem drop_N {A W N s : ℕ} (h : A * N < s + W * N) {R : ℕ} (hs : s ≤ R * N) : A < R + W := by
  by_contra hc
  have := Nat.mul_le_mul_right N (not_lt.1 hc)
  rw [Nat.add_mul] at this; omega

theorem t_cons (r N e0 e1 e2 e3 e4 t0 t1 t2 t3 t4 : ℕ) (hN : 2 * (e0 + e1 + e2 + e3 + e4) + 2 ≤ N)
    (h0 : t0 * N < r * (e0 + e0 + 1) + N) (h1 : t1 * N < r * (e0 + e1 + e1 + 1) + N)
    (h2 : t2 * N < r * (e0 + e1 + e2 + e2 + 1) + N) (h3 : t3 * N < r * (e0 + e1 + e2 + e3 + e3 + 1) + N)
    (h4 : t4 * N < r * (e0 + e1 + e2 + e3 + e4 + e4 + 1) + N) (w0 w1 w2 w3 w4 W : ℕ)
    (hw : 0 < w0 + w1 + w2 + w3 + w4)
    (hW : w0 * (e0 + e0 + 1) + w1 * (e0 + e1 + e1 + 1) + w2 * (e0 + e1 + e2 + e2 + 1) +
      w3 * (e0 + e1 + e2 + e3 + e3 + 1) + w4 * (e0 + e1 + e2 + e3 + e4 + e4 + 1) ≤ W * N) :
    w0 * t0 + w1 * t1 + w2 * t2 + w3 * t3 + w4 * t4 < r * W + (w0 + w1 + w2 + w3 + w4) := by
  refine drop_N (N := N) (s := r * (w0 * (e0 + e0 + 1) + w1 * (e0 + e1 + e1 + 1) + w2 * (e0 + e1 + e2 + e2 + 1) +
      w3 * (e0 + e1 + e2 + e3 + e3 + 1) + w4 * (e0 + e1 + e2 + e3 + e4 + e4 + 1))) ?_
    (by rw [mul_assoc]; exact Nat.mul_le_mul_left r hW)
  have a0 := Nat.mul_le_mul_left w0 (Nat.succ_le_of_lt h0)
  have a1 := Nat.mul_le_mul_left w1 (Nat.succ_le_of_lt h1)
  have a2 := Nat.mul_le_mul_left w2 (Nat.succ_le_of_lt h2)
  have a3 := Nat.mul_le_mul_left w3 (Nat.succ_le_of_lt h3)
  have a4 := Nat.mul_le_mul_left w4 (Nat.succ_le_of_lt h4)
  simp only [Nat.succ_eq_add_one] at a0 a1 a2 a3 a4
  nlinarith

theorem t_sum (r N e0 e1 e2 e3 e4 t0 t1 t2 t3 t4 : ℕ) (hN : 2 * (e0 + e1 + e2 + e3 + e4) + 2 ≤ N) (hN' : N ≤ 201)
    (h0 : t0 * N < r * (e0 + e0 + 1) + N) (h1 : t1 * N < r * (e0 + e1 + e1 + 1) + N)
    (h2 : t2 * N < r * (e0 + e1 + e2 + e2 + 1) + N) (h3 : t3 * N < r * (e0 + e1 + e2 + e3 + e3 + 1) + N)
    (h4 : t4 * N < r * (e0 + e1 + e2 + e3 + e4 + e4 + 1) + N) :
    (r = 7 → t0 + t1 + t2 + t3 + t4 ≤ 23) ∧ (r = 8 → t0 + t1 + t2 + t3 + t4 ≤ 27) ∧
      (r = 9 → t0 + t1 + t2 + t3 + t4 ≤ 30) := by
  have c := t_cons r N e0 e1 e2 e3 e4 t0 t1 t2 t3 t4 hN h0 h1 h2 h3 h4
  have s0 := c 1 0 0 0 0 1 (by omega) (by omega)
  have p01 := c 1 2 0 0 0 2 (by omega) (by omega)
  have p02 := c 1 0 2 0 0 2 (by omega) (by omega)
  have p03 := c 1 0 0 2 0 2 (by omega) (by omega)
  have p04 := c 1 0 0 0 2 2 (by omega) (by omega)
  have p12 := c 0 1 2 0 0 2 (by omega) (by omega)
  have p13 := c 0 1 0 2 0 2 (by omega) (by omega)
  have p14 := c 0 1 0 0 2 2 (by omega) (by omega)
  have p23 := c 0 0 1 2 0 2 (by omega) (by omega)
  have p24 := c 0 0 1 0 2 2 (by omega) (by omega)
  have p34 := c 0 0 0 1 2 2 (by omega) (by omega)
  have q012 := c 1 2 4 0 0 4 (by omega) (by omega)
  have q013 := c 1 2 0 4 0 4 (by omega) (by omega)
  have q014 := c 1 2 0 0 4 4 (by omega) (by omega)
  have q023 := c 1 0 2 4 0 4 (by omega) (by omega)
  have q024 := c 1 0 2 0 4 4 (by omega) (by omega)
  have q034 := c 1 0 0 2 4 4 (by omega) (by omega)
  have q123 := c 0 1 2 4 0 4 (by omega) (by omega)
  have q124 := c 0 1 2 0 4 4 (by omega) (by omega)
  have q134 := c 0 1 0 2 4 4 (by omega) (by omega)
  have q234 := c 0 0 1 2 4 4 (by omega) (by omega)
  have f0 := c 0 1 2 4 8 8 (by omega) (by omega)
  have f1 := c 1 0 2 4 8 8 (by omega) (by omega)
  have f2 := c 1 2 0 4 8 8 (by omega) (by omega)
  have f3 := c 1 2 4 0 8 8 (by omega) (by omega)
  have f4 := c 1 2 4 8 0 8 (by omega) (by omega)
  have g := c 1 2 4 8 16 16 (by omega) (by omega)
  clear c
  refine ⟨fun hr => ?_, fun hr => ?_, fun hr => ?_⟩ <;> subst hr
  · clear h0 h1 h2 h3 h4 hN hN'
    have : t0 ≤ 7 := by omega
    interval_cases t0 <;> omega
  · by_contra hc
    have e : t0 = 8 ∧ t1 = 5 ∧ t2 = 5 ∧ t3 = 5 ∧ t4 = 5 := by
      clear h0 h1 h2 h3 h4 hN hN'
      have : t0 ≤ 8 := by omega
      interval_cases t0 <;> omega
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := e
    omega
  · clear h0 h1 h2 h3 h4 hN hN'
    have : t0 ≤ 9 := by omega
    interval_cases t0 <;> omega

theorem fixedCount_small (r N : ℕ) (e : Fin 5 → ℕ) (hN : 2 * totalSum e + 2 ≤ N) (hN' : N ≤ 201) :
    (r = 7 → 12 ≤ fixedCount r N e) ∧ (r = 8 → 13 ≤ fixedCount r N e) ∧ (r = 9 → 15 ≤ fixedCount r N e) := by
  by_cases hr : 0 < r
  swap
  · omega
  have hk : totalSum e = e 0 + e 1 + e 2 + e 3 + e 4 := by simp [totalSum, Fin.sum_univ_five]
  have d0 : partialSum e 0 = e 0 := by simp [partialSum, Fin.sum_univ_five]
  have d1 : partialSum e 1 = e 0 + e 1 := by simp [partialSum, Fin.sum_univ_five]
  have d2 : partialSum e 2 = e 0 + e 1 + e 2 := by simp [partialSum, Fin.sum_univ_five]
  have d3 : partialSum e 3 = e 0 + e 1 + e 2 + e 3 := by simp [partialSum, Fin.sum_univ_five]
  have d4 : partialSum e 4 = e 0 + e 1 + e 2 + e 3 + e 4 := by simp [partialSum, Fin.sum_univ_five]
  have b : ∀ j, needed r N e j * N < r * (partialSum e j + e j + 1) + N := fun j => needed_lt r N _ (by omega) hr (by omega)
  have l : ∀ j, needed r N e j ≤ r := fun j => min_le_left _ _
  have t := t_sum r N (e 0) (e 1) (e 2) (e 3) (e 4) _ _ _ _ _ (hk ▸ hN) hN' (d0 ▸ b 0) (d1 ▸ b 1) (d2 ▸ b 2)
    (d3 ▸ b 3) (d4 ▸ b 4)
  have := l 0; have := l 1; have := l 2; have := l 3; have := l 4
  simp only [fixedCount, Fin.sum_univ_five]
  omega

theorem codim_low (r n f g : ℕ) (hn : 3 * f + 1 ≤ n) (hg : g ≤ f) (hn' : n ≤ 200) (hr : r ≤ n - g + 1) :
    (r = 7 → 12 ≤ codim 5 r n g (n - f - g)) ∧ (r = 8 → 13 ≤ codim 5 r n g (n - f - g)) ∧
      (r = 9 → 15 ≤ codim 5 r n g (n - f - g)) ∧ 2 * r - 4 ≤ codim 5 r n g (n - f - g) := by
  have ex : ∃ (N : ℕ) (e : Fin 5 → ℕ), Admissible r n g (n - f - g) N e :=
    ⟨n - g + 1, fun _ => 0, hr, le_rfl, by omega, by simp only [totalSum, Finset.sum_const_zero]; omega⟩
  have cl := codim_closed_form 5 r n f g (by norm_num) hn hg ex
  obtain ⟨N, e, ⟨_, h2, _, h4⟩, hc⟩ := codim_attained ex
  have := fixedCount_small r N e (by omega) (by omega)
  rw [← hc] at this
  refine ⟨this.1, this.2.1, this.2.2, ?_⟩
  push_cast at cl; omega

end QuorumLock
