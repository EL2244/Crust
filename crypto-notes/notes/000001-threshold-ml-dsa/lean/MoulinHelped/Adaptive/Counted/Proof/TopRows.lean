import MoulinHelped.Adaptive.Counted.Numbers
import MoulinHelped.Adaptive.Proof.TopAll
/-! # The rows of the table of numbers -/
set_option exponentiation.threshold 30000
set_option maxRecDepth 8000
namespace MoulinHelped.Adaptive.Counted.Numbers
open MoulinHelped.Counted (Caps Prices Forgery.steps Forgery.units Forgery.upkeep room)

theorem bill_le {x : Caps} {y : Prices} (h : Priced x y) (c : ℕ → ℕ) (i : ℕ) :
    bill x y c i ≤ c i + c (i + 1) * (2 ^ 25 + 2 ^ 20) + 2 ^ 18 * (c (i + 2) + c (i + 3) * 15421) := by
  obtain ⟨a, b, d, e⟩ := h
  exact add_le_add (add_le_add le_rfl (Nat.mul_le_mul_left _ (by omega))) (Nat.mul_le_mul e (add_le_add le_rfl (Nat.mul_le_mul_left _ (by omega))))
theorem root_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : a ^ (511 / 512 : ℝ) ≤ b ↔ a ^ 511 ≤ b ^ 512 := by
  rw [← pow_le_pow_iff_left₀ (by positivity) hb (show 512 ≠ 0 by norm_num), ← Real.rpow_natCast, ← Real.rpow_mul ha]
  norm_num
theorem plateau_le {T p b : ℝ} (a : ℝ) (h0 : 0 ≤ T / p) (ha : 0 ≤ a) (h : (T / p) ^ 511 ≤ a ^ 512) (e : 1.07 * a + 1 / 2 ^ 133 ≤ b) :
    plateau T p ≤ b := by have := (root_le h0 ha).2 h; unfold plateau; linarith
theorem plateau_mul {T p b k : ℝ} (hk : 1 ≤ k) (a : ℝ) (h0 : 0 ≤ T / p) (ha : 0 ≤ a) (h : (T / p) ^ 511 ≤ a ^ 512) (e : 1.07 * a + 1 / 2 ^ 133 ≤ b) :
    plateau (k * T) p ≤ k * b := by
  have u := mul_le_mul (Real.rpow_le_self_of_one_le hk (show (511 / 512 : ℝ) ≤ 1 by norm_num)) ((root_le h0 ha).2 h) (by positivity) (by positivity)
  have v := mul_le_mul_of_nonneg_left e (zero_le_one.trans hk)
  unfold plateau; rw [mul_div_assoc, Real.mul_rpow (by positivity) h0]; linarith
theorem void {T p : ℝ} (h0 : 0 ≤ T / p) (h : (1 / 2 ^ 23) ^ 512 < (T / p) ^ 511) : 1 < 2 ^ 23 * plateau T p := by
  have := (root_le (b := 1 / 2 ^ 23) h0 (by positivity)).not.2 h.not_ge
  unfold plateau; linarith [not_le.1 this, show (0 : ℝ) < 1 / 2 ^ 133 by positivity]
theorem plateau_mono {T T' p : ℝ} (h0 : 0 ≤ T) (h : T ≤ T') (hp : 0 < p) : plateau T p ≤ plateau T' p := by
  unfold plateau; gcongr
theorem passes {T p K : ℝ} (hK : 0 < K) (h0 : 0 ≤ T / p) (h : (1 / (1.07 * K)) ^ 512 < (T / p) ^ 511) : 1 < K * plateau T p := by
  have := not_le.1 ((root_le (b := 1 / (1.07 * K)) h0 (by positivity)).not.2 h.not_ge)
  rw [div_lt_iff₀ (by positivity)] at this
  have : 0 < K * (1 / 2 ^ 133) := by positivity
  unfold plateau; linarith
theorem stays {T p K s : ℝ} (a : ℝ) (hK : 0 < K) (h0 : 0 ≤ T / p) (ha : 0 ≤ a) (h : (T / p) ^ 511 ≤ a ^ 512) (e : K * (1.07 * a + 1 / 2 ^ 133) ≤ s) :
    K * plateau T p ≤ s := (mul_le_mul_of_nonneg_left (plateau_le a h0 ha h le_rfl) hK.le).trans e
theorem queries {q q' a b d e : ℕ} {s : ℝ} (hq : q = q') (r : ℝ) (h : (From q' (61 * 2 ^ 128) a ∧ From q' (87 * 2 ^ 141) b) ∧
    (From q' (115 * 2 ^ 151) d ∧ From q' (29 * 2 ^ 153) d) ∧ From q' (71 * 2 ^ 135) e ∧ From q' (9 * 2 ^ 138) e) (hr : 0 ≤ r)
    (h' : ((61 * 2 ^ 128 + 2 ^ 128 * (q' : ℝ)) / 2 ^ 181) ^ 511 ≤ r ^ 512) (hs : 2 ^ 23 * (1.07 * r + 1 / 2 ^ 133) ≤ s) : Queries q a b d e s :=
  hq ▸ ⟨h.1, h.2.1, h.2.2, stays r (by positivity) (by positivity) hr h' hs⟩
theorem le_spent {G : Setup} {x : Caps} {y : Prices} (c : ℕ → ℕ) (m r r' : ℕ) (hm : m ≤ x.M) (hr : r ≤ min (x.M / 2) G.maxRuns)
    (hr' : r' ≤ min (x.M / 16) G.maxRuns) :
    m * (c 16 + c 17 * y.γ) + r * (c 24 + c 25 * y.γ) + r' * (c 40 + c 41 * y.γ) ≤ spent x y c G := by
  have b (j) : c j + c (j + 1) * y.γ ≤ bill x y c j := le_add_right (by gcongr; omega)
  have := Nat.mul_le_mul (hm.trans (x.M.le_add_right 1)) (b 16); have := Nat.mul_le_mul hr (b 24); have := Nat.mul_le_mul hr' (b 40)
  simp only [Nat.reduceAdd] at *; unfold spent; omega
theorem voids : Voids := by
  refine ⟨fun W h => ⟨fun w => ?_, fun w => ?_, fun w => ?_, fun w => ?_⟩, fun y hy i => ?_, fun a ha => ?_, fun G x y i hi => ?_,
    passes ?_ ?_ ?_, (stays (s := 0.95) (0.88 / 2 ^ 10) ?_ ?_ ?_ ?_ ?_).trans_lt ?_, passes ?_ ?_ ?_, passes ?_ ?_ ?_⟩
  · exact (mul_le_mul_of_nonneg_left (plateau_mono h w (by positivity)) (by positivity)).trans_lt
      ((stays (s := 0.999) (0.93 / 2 ^ 23) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans_lt (by norm_num))
  · exact (passes (by norm_num) (by norm_num) (by norm_num)).trans_le (mul_le_mul_of_nonneg_left (plateau_mono (by positivity) w (by positivity)) (by positivity))
  · exact (mul_le_mul_of_nonneg_left (plateau_mono h w (by positivity)) (by positivity)).trans_lt
      ((stays (s := 0.999) (0.933 / 2 ^ 23) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans_lt (by norm_num))
  · exact (passes (by norm_num) (by norm_num) (by norm_num)).trans_le (mul_le_mul_of_nonneg_left (plateau_mono (by positivity) w (by positivity)) (by positivity))
  · refine ⟨queries (q' := 538909) ?_ (1.1 / 2 ^ 34) ?_ ?_ ?_ ?_, queries (q' := 3727127) ?_ (0.93 / 2 ^ 31) ?_ ?_ ?_ ?_,
      queries (q' := 78836581) ?_ (1.22 / 2 ^ 27) ?_ ?_ ?_ ?_⟩ <;> norm_num [From, Forgery.steps, hy, c, calls]
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · refine ⟨queries (q' := 530308) ?_ (1.065 / 2 ^ 34) ?_ ?_ ?_ ?_, queries (q' := 5400958) ?_ (1.4 / 2 ^ 31) ?_ ?_ ?_ ?_,
        queries (q' := 1320854) ?_ (1.32 / 2 ^ 33) ?_ ?_ ?_ ?_, queries (q' := 165683350) ?_ (1.3 / 2 ^ 26) ?_ ?_ ?_ ?_, ?_⟩ <;>
        norm_num [From, Forgery.units, c, calls]
    · refine ⟨queries (q' := 530308) ?_ (1.065 / 2 ^ 34) ?_ ?_ ?_ ?_, queries (q' := 5564898) ?_ (1.4 / 2 ^ 31) ?_ ?_ ?_ ?_,
        queries (q' := 1320854) ?_ (1.32 / 2 ^ 33) ?_ ?_ ?_ ?_, queries (q' := 165683350) ?_ (1.3 / 2 ^ 26) ?_ ?_ ?_ ?_, ?_⟩ <;>
        norm_num [From, Forgery.units, c, calls]
  · have e : c i 16 = 21 * 2 ^ 49 ∧ c i 17 = 89 * 2 ^ 17 ∧ c i 24 = 115 * 2 ^ 50 ∧ c i 25 = 65 * 2 ^ 19 ∧ c i 40 = 103 * 2 ^ 54 ∧ c i 41 = 5 * 2 ^ 20 := by
      revert i; decide +kernel
    have t := @le_spent G x y (c i)
    simp only [e] at t
    refine ⟨fun h => ?_, fun h => ?_, fun r => ⟨fun h => ?_, fun h => ?_⟩, fun h r => ?_⟩
    · have := t (2 ^ 88) 0 0 h (Nat.zero_le _) (Nat.zero_le _); omega
    · have := t (2 ^ 87) 0 0 h (Nat.zero_le _) (Nat.zero_le _); omega
    · have := t (2 ^ 84) (2 ^ 83) (2 ^ 80) h (by omega) (by omega); omega
    · have := t (2 ^ 83) (2 ^ 82) (2 ^ 79) h (by omega) (by omega); omega
    · have := t (2 ^ 90) (2 ^ 89) (2 ^ 86) h (by omega) (by omega); omega
  all_goals norm_num
theorem rows : Rows := by
  have e : c 0 16 = 21 * 2 ^ 49 ∧ c 0 40 = 103 * 2 ^ 54 := by decide +kernel
  refine ⟨fun G x y h => ?_, fun k hk => ⟨plateau_mul hk (131 / 2 ^ 54) ?_ ?_ ?_ ?_, plateau_mul hk (207 / 2 ^ 38) ?_ ?_ ?_ ?_,
    plateau_mul hk (183 / 2 ^ 41) ?_ ?_ ?_ ?_, plateau_mul hk (145 / 2 ^ 24) ?_ ?_ ?_ ?_⟩,
    ⟨void (by positivity) ?_, void (by positivity) ?_⟩,
    ⟨plateau_le (0.9 / 2 ^ 133) ?_ ?_ ?_ ?_, plateau_le (0.9 / 2 ^ 133) ?_ ?_ ?_ ?_⟩, fun G fit => ?_, fun x m hm h i hi => ?_, by decide +kernel, ?_⟩
  · have b (i) (hi : i < 4) : bill x y (c i) 8 ≤ 2 ^ 79 ∧ bill x y (c i) 16 ≤ 47 * 2 ^ 48 ∧ bill x y (c i) 24 ≤ 233 * 2 ^ 49 ∧
        bill x y (c i) 40 ≤ 207 * 2 ^ 53 := by
      refine ⟨?_, ?_, ?_, ?_⟩ <;> exact (bill_le h ..).trans (by revert i; decide +kernel)
    have u {m r r' T : ℕ} (hm : x.M ≤ m) (hr : min (x.M / 2) G.maxRuns ≤ r) (hr' : min (x.M / 16) G.maxRuns ≤ r')
        (e : 2 ^ 79 + (m + 1) * (47 * 2 ^ 48) + r * (233 * 2 ^ 49) + r' * (207 * 2 ^ 53) ≤ T) : Under G x y T := fun i hi =>
      have ⟨b₁, b₂, b₃, b₄⟩ := b i hi
      add_le_add (add_le_add (e.trans' (by gcongr)) le_rfl) le_rfl
    exact ⟨fun a r => u a (min_le_of_right_le r) (min_le_of_right_le r) (by norm_num),
      fun a => u (r := 2 ^ 89) (r' := 2 ^ 86) a (min_le_of_left_le (by omega)) (min_le_of_left_le (by omega)) (by norm_num), b⟩
  iterate 16 norm_num
  iterate 2 simp only [e]; norm_num
  iterate 8 norm_num
  · have := (figure_holds G fit).2; have := G.maxRuns.cast_nonneg (α := ℝ)
    exact ⟨le_add_of_nonneg_left (by positivity), by linarith⟩
  · have e : c i 4 ≤ 9 * 2 ^ 22 ∧ c i 5 ≤ 9 * 2 ^ 22 ∧ c i 6 ≤ 4 := by revert i; decide +kernel
    have := Nat.mul_le_mul_right (x.M + 1) e.2.1; have := Nat.mul_le_mul_left x.M e.2.2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    unfold Forgery.upkeep room; rcases hm with rfl | rfl <;> omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, voids⟩ <;> intro g <;> simp [Forgery.units, c, calls] <;> omega
end MoulinHelped.Adaptive.Counted.Numbers
