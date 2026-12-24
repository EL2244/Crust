import Pingo.Squares.Statement.Scan

/-! # The walk, the scan and the rest -/
namespace Pingo.Squares
open Finset Function

theorem isqrt_nonneg (x : ℤ) : 0 ≤ isqrt x := Int.sqrt_nonneg x

theorem isqrt_natCast (n : ℕ) : isqrt n = Nat.sqrt n := by simp [isqrt, Int.sqrt]

theorem isqrt_sq_le {x : ℤ} (h : 0 ≤ x) : isqrt x ^ 2 ≤ x := by
  lift x to ℕ using h
  rw [isqrt_natCast]; exact_mod_cast Nat.sqrt_le' x

theorem lt_isqrt_succ_sq {x : ℤ} (h : 0 ≤ x) : x < (isqrt x + 1) ^ 2 := by
  lift x to ℕ using h
  rw [isqrt_natCast]; exact_mod_cast Nat.lt_succ_sqrt' x

theorem sub_isqrt_le {x : ℤ} (h : 0 ≤ x) : x - isqrt x ^ 2 ≤ 2 * isqrt x := by
  have := lt_isqrt_succ_sq h
  nlinarith

theorem le_isqrt {a x : ℤ} (h : a ^ 2 ≤ x) : a ≤ isqrt x := by
  have h1 := lt_isqrt_succ_sq ((sq_nonneg a).trans h)
  have h2 := isqrt_nonneg x
  by_contra h3
  nlinarith [not_le.1 h3]

theorem isqrt_lt {a x : ℤ} (hx : 0 ≤ x) (ha : 0 ≤ a) (h : x < a ^ 2) : isqrt x < a := by
  have h1 := isqrt_sq_le hx
  have h2 := isqrt_nonneg x
  by_contra h3
  nlinarith [not_lt.1 h3]

theorem isqrt_mono {x z : ℤ} (hx : 0 ≤ x) (h : x ≤ z) : isqrt x ≤ isqrt z := le_isqrt ((isqrt_sq_le hx).trans h)

variable {y m : ℤ}

theorem steps_keep (k : ℕ) : ∀ w : Walker, w.state.found = true ∨ (¬∃ u v : ℤ, m = u ^ 2 + v ^ 2) →
    ((Walker.step y m)^[k] w).state.found = w.state.found ∧ ((Walker.step y m)^[k] w).state.out = w.state.out := by
  induction k with
  | zero => intro w _; exact ⟨rfl, rfl⟩
  | succ k ih =>
    intro w h
    have miss : ¬(w.u ^ 2 + w.v ^ 2 - m = 0 ∧ w.state.found = false) := by
      rintro ⟨h1, h2⟩
      rcases h with h | h
      · rw [h] at h2; exact absurd h2 (by simp)
      · exact h ⟨w.u, w.v, by linarith⟩
    have e1 : (w.step y m).state.found = w.state.found := if_neg miss
    have e2 : (w.step y m).state.out = w.state.out := if_neg miss
    rw [iterate_succ_apply, ← e1, ← e2]
    exact ih _ (by rw [e1]; exact h)

theorem steps_find {a b : ℤ} (hm : m = a ^ 2 + b ^ 2) (hb : 0 ≤ b) (k : ℕ) : ∀ w : Walker, w.state.found = false →
    0 ≤ w.u → w.u ≤ a → b ≤ w.v → a - w.u + (w.v - b) < k →
    ((Walker.step y m)^[k] w).state.found = true ∧
      ∃ u v : ℤ, 0 ≤ u ∧ 0 ≤ v ∧ m = u ^ 2 + v ^ 2 ∧ ((Walker.step y m)^[k] w).state.out = ![y, u, v] := by
  induction k with
  | zero => intro w _ _ h1 h2 h3; simp only [Nat.cast_zero] at h3; omega
  | succ k ih =>
    intro w h0 hu h1 h2 h3
    rw [iterate_succ_apply]
    push_cast at h3
    rcases lt_trichotomy (w.u ^ 2 + w.v ^ 2 - m) 0 with he | he | he
    · have miss : ¬(w.u ^ 2 + w.v ^ 2 - m = 0 ∧ w.state.found = false) := fun h => he.ne h.1
      have eu : (w.step y m).u = w.u + 1 := if_pos he.le
      have ev : (w.step y m).v = w.v := if_pos he.le
      have lt : w.u < a := by
        by_contra h4
        nlinarith [not_lt.1 h4]
      exact ih _ ((if_neg miss).trans h0) (by omega) (by omega) (by omega) (by omega)
    · have e1 : (w.step y m).state.found = true := if_pos ⟨he, h0⟩
      have e2 : (w.step y m).state.out = ![y, w.u, w.v] := if_pos ⟨he, h0⟩
      obtain ⟨h4, h5⟩ := steps_keep (y := y) (m := m) k _ (Or.inl e1)
      exact ⟨h4.trans e1, w.u, w.v, hu, hb.trans h2, by linarith, h5.trans e2⟩
    · have miss : ¬(w.u ^ 2 + w.v ^ 2 - m = 0 ∧ w.state.found = false) := fun h => he.ne' h.1
      have eu : (w.step y m).u = w.u := if_neg he.not_ge
      have ev : (w.step y m).v = w.v - 1 := if_neg he.not_ge
      have lt : b < w.v := by
        by_contra h4
        nlinarith [not_lt.1 h4]
      exact ih _ ((if_neg miss).trans h0) (by omega) (by omega) (by omega) (by omega)

theorem finds_proof : Finds := by
  intro y m k s
  refine ⟨fun h0 ⟨u, v, hm⟩ hk => ?_, fun h => steps_keep k _ h⟩
  have key : ∀ a b : ℤ, m = a ^ 2 + b ^ 2 → 0 ≤ a → a ≤ b → (walk y m k s).found = true ∧
      ∃ u v : ℤ, 0 ≤ u ∧ 0 ≤ v ∧ m = u ^ 2 + v ^ 2 ∧ (walk y m k s).out = ![y, u, v] := by
    intro a b hm ha hab
    have : b ≤ isqrt m := le_isqrt (by nlinarith)
    exact steps_find hm (ha.trans hab) k _ h0 le_rfl ha this (by dsimp only; omega)
  rcases le_total |u| |v| with h | h
  · exact key _ _ (by rw [sq_abs, sq_abs, hm]) (abs_nonneg u) h
  · exact key _ _ (by rw [sq_abs, sq_abs, hm, add_comm]) (abs_nonneg v) h

theorem run_succ (n : ℤ) (b J : ℕ) :
    run n b (J + 1) = walk (first n J) (n - first n J ^ 2) (length b J) (run n b J) := by
  simp [run, List.range_succ]

theorem first_nonneg (n : ℤ) (j : ℕ) : 0 ≤ first n j := le_max_right _ _

theorem left_nonneg {n : ℤ} (hn : 0 ≤ n) (j : ℕ) : 0 ≤ n - first n j ^ 2 := by
  have h1 := isqrt_sq_le hn
  have h2 := isqrt_nonneg n
  have h3 := first_nonneg n j
  have h4 : first n j ≤ isqrt n := max_le (by omega) h2
  nlinarith

theorem left_lt {n : ℤ} {b : ℕ} (hb : Even b) (hn : 0 ≤ n) (h : n < 2 ^ b) (j : ℕ) :
    n - first n j ^ 2 < 2 * (j + 1) * 2 ^ (b / 2) := by
  obtain ⟨c, rfl⟩ := hb
  have h1 : isqrt n < 2 ^ c := isqrt_lt hn (by positivity) (by rwa [← pow_mul, mul_two])
  have h2 := sub_isqrt_le hn
  have h3 := isqrt_nonneg n
  have h4 : (0 : ℤ) ≤ j := Int.natCast_nonneg j
  have h5 : n - first n j ^ 2 ≤ 2 * (j + 1) * isqrt n := by
    unfold first
    rcases le_total (isqrt n - j) 0 with h | h
    · rw [max_eq_right h]; nlinarith
    · rw [max_eq_left h]; nlinarith
  rw [show (c + c) / 2 = c by omega]; nlinarith

theorem long_enough {n : ℤ} {b : ℕ} (hb : Even b) (hn : 0 ≤ n) (h : n < 2 ^ b) (j : ℕ) :
    isqrt (n - first n j ^ 2) < length b j := by
  have h6 : n - first n j ^ 2 ≤ ((2 * (j + 1) * 2 ^ (b / 2) : ℕ) : ℤ) := by push_cast; exact (left_lt hb hn h j).le
  have h7 := isqrt_mono (left_nonneg hn j) h6
  rw [isqrt_natCast] at h7
  unfold length; push_cast; omega

theorem run_spec {n : ℤ} {b : ℕ} (hb : Even b) (hn : 0 ≤ n) (h : n < 2 ^ b) (J : ℕ) :
    (Reaches n J → (run n b J).found = true ∧ Roots (run n b J).out n) ∧
    (¬Reaches n J → (run n b J).found = false ∧ (run n b J).out = 0) := by
  induction J with
  | zero => exact ⟨fun ⟨j, hj, _⟩ => absurd hj (by omega), fun _ => ⟨rfl, rfl⟩⟩
  | succ J ih =>
    rw [run_succ]
    obtain ⟨f1, f2⟩ := finds_proof (first n J) (n - first n J ^ 2) (length b J) (run n b J)
    by_cases h1 : Reaches n J
    · obtain ⟨h2, h3⟩ := ih.1 h1
      obtain ⟨h4, h5⟩ := f2 (Or.inl h2)
      refine ⟨fun _ => ⟨h4.trans h2, h5 ▸ h3⟩, fun h6 => absurd ?_ h6⟩
      obtain ⟨j, hj, h7⟩ := h1
      exact ⟨j, by omega, h7⟩
    · obtain ⟨h2, h3⟩ := ih.2 h1
      by_cases h4 : ∃ u v : ℤ, n - first n J ^ 2 = u ^ 2 + v ^ 2
      · obtain ⟨h5, u, v, hu, hv, h6, h7⟩ := f1 h2 h4 (long_enough hb hn h J)
        refine ⟨fun _ => ⟨h5, ?_⟩, fun h8 => absurd ⟨J, by omega, h4⟩ h8⟩
        rw [h7]
        refine ⟨by simp [Fin.sum_univ_three]; linarith, fun i => ?_⟩
        fin_cases i
        exacts [first_nonneg n J, hu, hv]
      · obtain ⟨h5, h6⟩ := f2 (Or.inr h4)
        refine ⟨fun ⟨j, hj, h7⟩ => ?_, fun _ => ⟨h5.trans h2, h6.trans h3⟩⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
        · exact absurd ⟨j, hj, h7⟩ h1
        · exact absurd h7 h4

theorem returns_proof : Returns := fun _ _ J hb hn h =>
  ⟨fun hr => ((run_spec hb hn h J).1 hr).2, fun hr => ((run_spec hb hn h J).2 hr).2⟩

theorem restSmall_proof : RestSmall := by
  intro x hx
  have h1 := isqrt_sq_le hx
  have h2 : 0 ≤ x - isqrt x ^ 2 := by linarith
  have h3 := isqrt_sq_le h2
  refine ⟨by simp only [rest]; ring, isqrt_nonneg _, isqrt_nonneg _, h3.trans (sub_isqrt_le hx), ?_, sub_isqrt_le h2⟩
  simp only [rest]; linarith

/-- Four squares from one even root and a scan that serves the range below `2³⁴`. -/
theorem four_of_long (hl : Long) : FourSquares := by
  intro n hn h h4
  have h1 := isqrt_sq_le hn
  have h2 := lt_isqrt_succ_sq hn
  have h3 := isqrt_nonneg n
  have h5 : isqrt n < 2 ^ 32 := isqrt_lt hn (by positivity) (by norm_num at h ⊢; exact h)
  obtain ⟨a, ha, h6, h7⟩ : ∃ a : ℤ, evenRoot n = 2 * a ∧ 2 * a ≤ isqrt n ∧ isqrt n ≤ 2 * a + 1 :=
    ⟨isqrt n / 2, by unfold evenRoot; omega, by omega, by omega⟩
  have ha0 : 0 ≤ a := by omega
  have h8 : 0 ≤ n - (2 * a) ^ 2 := by nlinarith
  have h9 : n - (2 * a) ^ 2 < 4 * (2 * a) + 4 := by nlinarith
  obtain ⟨r1, r2⟩ := hl (n - (2 * a) ^ 2) h8 (by omega) (by rw [show (2 * a) ^ 2 = 4 * a ^ 2 by ring]; omega)
  have e : ∀ i : Fin 3, four n i.succ = scan (n - (2 * a) ^ 2) 34 98 i := fun i => by rw [four, Fin.cons_succ, ha]
  refine ⟨⟨?_, fun i => ?_⟩, ?_⟩
  · rw [Fin.sum_univ_succ]; simp only [e, r1]; rw [four, Fin.cons_zero, ha]; ring
  · refine Fin.cases ?_ (fun i => ?_) i
    · rw [four, Fin.cons_zero, ha]; omega
    · rw [e]; exact r2 i
  · simp only [e, r1]
    have h10 : ((2 * a : ℤ) : ℝ) ≤ √n := Real.le_sqrt_of_sq_le (by exact_mod_cast (by linarith : (2 * a) ^ 2 ≤ n))
    have h11 : ((n - (2 * a) ^ 2 : ℤ) : ℝ) < ((4 * (2 * a) + 4 : ℤ) : ℝ) := by exact_mod_cast h9
    push_cast at h10 h11 ⊢
    linarith

end Pingo.Squares
