import Pingo.Scores.Proof.Rounding
import Pingo.Squares.Statement.Entries

/-! # The tails of the exact score near their ends, one cell of a moment, and the series for the last coin -/
noncomputable section
namespace Pingo.Scores.Fixed
open MeasureTheory Real Pingo.Coin Pingo.Scores.Proof

/-- A function that starts at zero, rises at most linearly, and scales nearly as a line. -/
structure Ramp (V : ℝ → ℝ) : Prop where
  mono : Monotone V
  nonneg : ∀ u, 0 ≤ V u
  le : ∀ u, V u ≤ 1.003 * max u 0
  scale : ∀ l, 1 ≤ l → ∀ u, V (l * u) ≤ l * exp (delta * (l - 1) * max u 0) * V u

/-- The value cut to `[0, 1]`. -/
def clamp (u : ℝ) : ℝ := max (min u 1) 0
/-- The chance that the rounding of `n + u` passes `n`. -/
def rise (u : ℝ) : ℝ := up (clamp u)
/-- The chance that the rounding of `n - u` falls below `n`. -/
def fall (u : ℝ) : ℝ := 1 - rise (1 - u)

theorem clamp_mono : Monotone clamp := fun _ _ h => max_le_max (min_le_min_right _ h) le_rfl
theorem clamp_mem (u : ℝ) : 0 ≤ clamp u ∧ clamp u ≤ 1 ∧ clamp u ≤ max u 0 :=
  ⟨le_max_right _ _, max_le (min_le_right _ _) zero_le_one, max_le_max (min_le_left _ _) le_rfl⟩
theorem clamp_scale {l : ℝ} (h : 1 ≤ l) (u : ℝ) : clamp (l * u) ≤ l * clamp u := by
  have c := clamp_mem u
  refine max_le ?_ (by nlinarith)
  rcases le_total u 1 with a | a
  · exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_left ((min_eq_left a).ge.trans (le_max_left _ _)) (by linarith))
  · exact (min_le_right _ _).trans (by rw [clamp, min_eq_right a, max_eq_left zero_le_one, mul_one]; exact h)
theorem clamp_flip (u : ℝ) : clamp (1 - u) = 1 - clamp u := by
  unfold clamp
  rcases le_total u 0 with a | a
  · rw [min_eq_right (by linarith), min_eq_left (by linarith), max_eq_left zero_le_one, max_eq_right a, sub_zero]
  · rcases le_total u 1 with b | b
    · rw [min_eq_left (by linarith), min_eq_left b, max_eq_left (by linarith), max_eq_left a]
    · rw [min_eq_left (by linarith), min_eq_right b, max_eq_right (by linarith), max_eq_left zero_le_one, sub_self]

theorem exp_delta_le : exp delta ≤ 1.003 := by
  have := delta_mem; have := add_one_le_exp (-delta)
  have e : exp delta * exp (-delta) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
  nlinarith [exp_pos delta]
theorem bernoulli {l z : ℝ} (h : 1 ≤ l) : 1 - exp (-(l * z)) ≤ l * (1 - exp (-z)) := by
  have := one_add_mul_self_le_rpow_one_add (s := exp (-z) - 1) (by linarith [exp_pos (-z)]) h
  rw [add_sub_cancel, ← exp_mul] at this
  rw [show -(l * z) = -z * l by ring]; linarith
theorem fall_eq (u : ℝ) : fall u = exp delta * (1 - exp (-(delta * clamp u))) / (exp delta - 1) := by
  rw [fall, rise, clamp_flip, up, mul_sub delta, mul_one, sub_eq_add_neg delta, exp_add, eq_div_iff expm1_pos.ne', sub_mul,
    div_mul_cancel₀ _ expm1_pos.ne']
  ring
theorem rise_eq (u : ℝ) : rise u = exp (delta * clamp u) * (1 - exp (-(delta * clamp u))) / (exp delta - 1) := by
  rw [rise, up, mul_sub, ← exp_add, add_neg_cancel, exp_zero, mul_one]
theorem slope_le {e v : ℝ} (he : 0 ≤ e) (he' : e ≤ 1.003) (hv : 0 ≤ v) : e * (1 - exp (-(delta * v))) / (exp delta - 1) ≤ 1.003 * v := by
  have a := add_one_le_exp (-(delta * v)); have b := add_one_le_exp delta; have d := delta_pos
  rw [div_le_iff₀ expm1_pos]
  calc _ ≤ e * (delta * v) := mul_le_mul_of_nonneg_left (by linarith) he
    _ ≤ 1.003 * (delta * v) := by gcongr
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left (show delta ≤ exp delta - 1 by linarith) hv]
theorem rise_mem (u : ℝ) : 0 ≤ rise u ∧ rise u ≤ 1 :=
  ⟨up_zero ▸ up_mono (clamp_mem u).1, up_one ▸ up_mono (clamp_mem u).2.1⟩
theorem rise_mono : Monotone rise := up_mono.comp clamp_mono

theorem ramp_rise : Ramp rise := by
  have d := delta_pos
  refine ⟨rise_mono, fun u => (rise_mem u).1, fun u => ?_, fun l h u => ?_⟩
  · obtain ⟨a, b, c⟩ := clamp_mem u
    rw [rise_eq]
    exact (slope_le (exp_pos _).le ((exp_le_exp.2 (by nlinarith)).trans exp_delta_le) a).trans (by gcongr)
  · obtain ⟨a, b, c⟩ := clamp_mem u
    refine (up_mono (clamp_scale h u)).trans ?_
    have k := bernoulli (z := delta * clamp u) h
    have p := exp_pos (l * (delta * clamp u))
    have e : exp (delta * (l * clamp u)) - 1 = exp (l * (delta * clamp u)) * (1 - exp (-(l * (delta * clamp u)))) := by
      rw [mul_sub, ← exp_add, add_neg_cancel, exp_zero, mul_one, mul_left_comm]
    have f : exp (l * (delta * clamp u)) ≤ exp (delta * (l - 1) * max u 0) * exp (delta * clamp u) := by
      rw [← exp_add]; exact exp_le_exp.2 (by nlinarith [mul_nonneg d.le (sub_nonneg.2 h)])
    have g : 0 ≤ 1 - exp (-(delta * clamp u)) := sub_nonneg.2 (exp_le_one_iff.2 (by nlinarith))
    rw [up, e, rise_eq, ← mul_div_assoc]
    refine div_le_div_of_nonneg_right ((mul_le_mul_of_nonneg_left k p.le).trans ?_) expm1_pos.le
    calc _ ≤ exp (delta * (l - 1) * max u 0) * exp (delta * clamp u) * (l * (1 - exp (-(delta * clamp u)))) := by gcongr
      _ = _ := by ring

theorem ramp_fall : Ramp fall := by
  have d := delta_pos
  refine ⟨fun _ _ h => sub_le_sub_left (rise_mono (by linarith)) 1, fun u => sub_nonneg.2 (rise_mem _).2, fun u => ?_, fun l h u => ?_⟩
  · rw [fall_eq]; exact (slope_le (exp_pos _).le exp_delta_le (clamp_mem u).1).trans (by gcongr; exact (clamp_mem u).2.2)
  · have k := bernoulli (z := delta * clamp u) h
    have m : exp (-(l * (delta * clamp u))) ≤ exp (-(delta * clamp (l * u))) :=
      exp_le_exp.2 (by nlinarith [mul_le_mul_of_nonneg_left (clamp_scale h u) d.le])
    have g : 0 ≤ fall u := sub_nonneg.2 (rise_mem _).2
    have o : 1 ≤ exp (delta * (l - 1) * max u 0) := one_le_exp (by have := sub_nonneg.2 h; positivity)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by linarith) o) g)
    rw [fall_eq, fall_eq, ← mul_div_assoc, mul_left_comm]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) (exp_pos _).le) expm1_pos.le

/-- The mean over a window of width `2⁻¹⁰` that ends at `s`. -/
def window (V : ℝ → ℝ) (s : ℝ) : ℝ := 2 ^ 10 * ∫ u in s - 2⁻¹ ^ 10..s, V u

section Window
variable {V : ℝ → ℝ}

theorem window_mono (h : Monotone V) : Monotone (window V) := fun s s' l => by
  have e := intervalIntegral.integral_comp_sub_right (a := s' - 2⁻¹ ^ 10) (b := s') V (s' - s)
  rw [show s' - 2⁻¹ ^ 10 - (s' - s) = s - 2⁻¹ ^ 10 by ring, sub_sub_cancel] at e
  rw [window, window, ← e]
  refine mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_on (by norm_num) ?_ h.intervalIntegrable fun u _ =>
    h (by linarith)) (by positivity)
  exact (show Monotone fun x => V (x - (s' - s)) from fun _ _ l => h (by linarith)).intervalIntegrable

theorem window_nonneg (h : ∀ u, 0 ≤ V u) (s : ℝ) : 0 ≤ window V s :=
  mul_nonneg (by positivity) (intervalIntegral.integral_nonneg (by norm_num) fun u _ => h u)

theorem window_le (h : Monotone V) (s : ℝ) : window V s ≤ V s := by
  have := intervalIntegral.integral_mono_on (μ := volume) (show s - 2⁻¹ ^ 10 ≤ s by norm_num) h.intervalIntegrable
    intervalIntegrable_const fun u hu => h hu.2
  rw [intervalIntegral.integral_const, sub_sub_cancel, smul_eq_mul] at this
  rw [window]; linarith [show (2 ^ 10 : ℝ) * (2⁻¹ ^ 10 * V s) = V s by ring]

theorem window_pow (h : Monotone V) {C : ℝ} (hC : 0 ≤ C) {j : ℕ} (le : ∀ u, V u ≤ C * max u 0 ^ (j + 1)) (s : ℝ) :
    window V s ≤ 2 ^ 10 * C / (j + 2) * max s 0 ^ (j + 2) := by
  have c : Continuous fun u : ℝ => max u 0 ^ (j + 1) := by fun_prop
  have z : ∀ r : ℝ, ∫ u in (0 : ℝ)..r, max u 0 ^ (j + 1) = max r 0 ^ (j + 2) / (j + 2) := fun r => by
    rcases le_total 0 r with a | a
    · rw [intervalIntegral.integral_congr (g := fun u => u ^ (j + 1)) fun u hu => by
        rw [Set.uIcc_of_le a] at hu; simp only [max_eq_left hu.1], integral_pow, max_eq_left a]
      push_cast; ring
    · rw [intervalIntegral.integral_congr (g := fun _ => 0) fun u hu => by
        rw [Set.uIcc_of_ge a] at hu; simp only [max_eq_right hu.2, zero_pow (Nat.succ_ne_zero _)], max_eq_right a]
      simp
  have := intervalIntegral.integral_mono_on (μ := volume) (show s - 2⁻¹ ^ 10 ≤ s by norm_num) h.intervalIntegrable
    ((c.const_mul C).intervalIntegrable _ _) fun u _ => le u
  rw [intervalIntegral.integral_const_mul, ← intervalIntegral.integral_interval_sub_left (a := 0) (c.intervalIntegrable _ _)
    (c.intervalIntegrable _ _), z, z] at this
  have p : 0 ≤ C * (max (s - 2⁻¹ ^ 10) 0 ^ (j + 2) / (j + 2)) := by positivity
  rw [window, mul_div_assoc, mul_assoc]
  refine mul_le_mul_of_nonneg_left (this.trans ?_) (by positivity)
  rw [mul_sub, div_mul_eq_mul_div, mul_div_assoc]; linarith

theorem window_scale (h : Monotone V) (h0 : ∀ u, 0 ≤ V u) {l c s : ℝ} (hl : 1 ≤ l) (hc : 0 ≤ c) (sc : ∀ u ≤ s, V (l * u) ≤ c * V u) :
    ∀ r ≤ s, window V (l * r) ≤ l * c * window V r := fun r hr => by
  have l0 : 0 < l := by linarith
  have e := intervalIntegral.mul_integral_comp_mul_left (f := V) (a := r - 2⁻¹ ^ 10 / l) (b := r) l
  rw [mul_sub, mul_div_cancel₀ _ l0.ne'] at e
  have a : r - 2⁻¹ ^ 10 ≤ r - 2⁻¹ ^ 10 / l := sub_le_sub_left (div_le_self (by positivity) hl) _
  have b : r - 2⁻¹ ^ 10 / l ≤ r := sub_le_self _ (by positivity)
  have m := intervalIntegral.integral_mono_on (μ := volume) b
    (show Monotone fun x => V (l * x) from fun _ _ k => h (by gcongr)).intervalIntegrable
    (h.intervalIntegrable.const_mul c) fun u hu => sc u (hu.2.trans hr)
  have n := intervalIntegral.integral_mono_interval (μ := volume) (f := V) a b le_rfl (.of_forall h0) h.intervalIntegrable
  rw [intervalIntegral.integral_const_mul] at m
  rw [window, window, ← e]
  nlinarith [mul_le_mul_of_nonneg_left (m.trans (mul_le_mul_of_nonneg_left n hc)) l0.le]

/-- The tail of the exact score, by the distance from its end. -/
def tailOf (V : ℝ → ℝ) : ℝ → ℝ := window (window V)

theorem Ramp.tail_mono (h : Ramp V) : Monotone (tailOf V) := window_mono (window_mono h.mono)
theorem Ramp.tail_nonneg (h : Ramp V) (s : ℝ) : 0 ≤ tailOf V s := window_nonneg (window_nonneg h.nonneg) s
theorem Ramp.tail_le (h : Ramp V) (s : ℝ) : tailOf V s ≤ 1.003 * max s 0 :=
  (window_le (window_mono h.mono) s).trans ((window_le h.mono s).trans (h.le s))
theorem Ramp.tail_cube (h : Ramp V) (s : ℝ) : tailOf V s ≤ 1.003 * 2 ^ 20 / 6 * max s 0 ^ 3 :=
  (window_pow (j := 1) (C := 2 ^ 10 * 1.003 / ((0 : ℕ) + 2)) (window_mono h.mono) (by positivity)
    (window_pow (j := 0) (C := 1.003) h.mono (by norm_num)
    fun u => by simpa using h.le u) s).trans_eq (by push_cast; ring)
theorem Ramp.tail_step (h : Ramp V) {s t : ℝ} (hs : 0 < s) (ht : 0 ≤ t) :
    tailOf V (s + t) ≤ (1 + t / s) ^ 3 * exp (delta * t) * tailOf V s := by
  have l : 1 ≤ 1 + t / s := le_add_of_nonneg_right (by positivity)
  have a : ∀ u ≤ s, V ((1 + t / s) * u) ≤ (1 + t / s) * exp (delta * t) * V u := fun u hu => by
    refine (h.scale _ l u).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) (by linarith)) (h.nonneg u))
    have : t / s * max u 0 ≤ t := (mul_le_mul_of_nonneg_left (max_le hu hs.le) (by positivity)).trans_eq (div_mul_cancel₀ _ hs.ne')
    rw [add_sub_cancel_left, mul_assoc]; exact mul_le_mul_of_nonneg_left this delta_pos.le
  have := window_scale (window_mono h.mono) (window_nonneg h.nonneg) l (by positivity)
    (window_scale h.mono h.nonneg l (by positivity) a) s le_rfl
  rw [add_mul, one_mul, div_mul_cancel₀ _ hs.ne'] at this
  exact this.trans_eq (by rw [tailOf]; ring)

/-- The error of the programs, in units. -/
def slip : ℝ := 1.001 / 2 ^ 57

theorem Ramp.tail_near (h : Ramp V) {s : ℝ} (h0 : 0.996 / 2 ^ 36 ≤ s) (h1 : s ≤ 0.51) :
    tailOf V (s + slip) - tailOf V s ≤ 3.01 * slip / s * tailOf V s ∧ tailOf V s - tailOf V (s - slip) ≤ 3.01 * slip / s * tailOf V s := by
  have s0 : 0 < s := lt_of_lt_of_le (by positivity) h0
  have p : 0 < slip := by unfold slip; positivity
  have small : slip ≤ s / 10 ^ 6 := le_trans (by unfold slip; norm_num) (div_le_div_of_nonneg_right h0 (by positivity))
  have key : ∀ r, s - slip ≤ r → (1 + slip / r) ^ 3 * exp (delta * slip) ≤ 1 + 3.01 * slip / s := fun r hr => by
    set z := slip / s with hz
    have z0 : 0 ≤ z := by positivity
    have z1 : z ≤ 1 / 10 ^ 6 := by rw [hz, div_le_iff₀ s0]; linarith
    have a : slip / r ≤ 1.00001 * z := by
      rw [hz, ← mul_div_assoc, div_le_div_iff₀ (by linarith) s0]; nlinarith
    have b : exp (delta * slip) ≤ 1 + 0.003 * z := by
      have d := delta_mem; have : slip ≤ 0.51 * z := by rw [hz, ← mul_div_assoc, le_div_iff₀ s0]; nlinarith
      have e := exp_bound' (x := delta * slip) (by nlinarith) (by nlinarith) (n := 1) one_pos
      norm_num at e
      nlinarith [mul_le_mul d.2.le this p.le (by norm_num)]
    have r0 : 0 ≤ slip / r := div_nonneg p.le (by linarith)
    calc _ ≤ (1 + 1.00001 * z) ^ 3 * (1 + 0.003 * z) := by gcongr
      _ ≤ 1 + 3.01 * z := by nlinarith [mul_nonneg z0 z0, mul_nonneg (mul_nonneg z0 z0) z0]
      _ = _ := by rw [hz, mul_div_assoc]
  have g := h.tail_nonneg s
  have a := (h.tail_step s0 p.le).trans (mul_le_mul_of_nonneg_right (key s (by linarith)) g)
  have b := (h.tail_step (s := s - slip) (by linarith) p.le).trans
    (mul_le_mul_of_nonneg_right (key _ le_rfl) (h.tail_nonneg _))
  rw [sub_add_cancel] at b
  have c := mul_le_mul_of_nonneg_left (h.tail_mono (show s - slip ≤ s by linarith)) (show 0 ≤ 3.01 * slip / s by positivity)
  constructor <;> nlinarith
end Window

/-- One cell of the moment. -/
theorem cell_ramp {A E b r : ℝ} {n : ℕ} (hE : 0 < E) (hA : 0 ≤ A) (hb : 0 ≤ b) (hr : 0 ≤ r) (hn : (n + 1) * r ≤ 0.025)
    (up : A ≤ E + r * E) (down : E - r * E - b ≤ A) :
    A ^ (n + 1) / E ^ n ≤ E + (n + 1) * (A - E) + (n + 1) * b + 0.513 * (n + 1) ^ 2 * (r ^ 2 * E) := by
  set a : ℝ := n + 1 with ha
  have a0 : 0 ≤ a := by positivity
  obtain ⟨x, rfl⟩ : ∃ x, A = x * E := ⟨A / E, (div_mul_cancel₀ _ hE.ne').symm⟩
  have x0 : 0 ≤ x := nonneg_of_mul_nonneg_left hA hE
  have pw : x ^ (n + 1) ≤ exp (a * (x - 1)) := by
    rw [ha, ← Nat.cast_succ, exp_nat_mul]; exact pow_le_pow_left₀ x0 (by linarith [add_one_le_exp (x - 1)]) _
  have goal : x ^ (n + 1) ≤ 1 + a * (x - 1) + a * (b / E) + 0.513 * a ^ 2 * r ^ 2 := by
    have bE : 0 ≤ b / E := by positivity
    rcases le_total 1 x with c | c
    · have x1 : x - 1 ≤ r := by nlinarith
      have z0 : 0 ≤ a * (x - 1) := mul_nonneg a0 (by linarith)
      have z1 : a * (x - 1) ≤ a * r := by gcongr
      have e := exp_bound' z0 (by linarith) (n := 3) (by norm_num)
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at e
      norm_num at e
      have sq : (a * (x - 1)) ^ 2 ≤ (a * r) ^ 2 := by gcongr
      nlinarith [mul_nonneg a0 bE, mul_le_mul sq (z1.trans hn) z0 (sq_nonneg _)]
    · have t : 1 - x ≤ r + b / E := by
        rw [← sub_le_iff_le_add', le_div_iff₀ hE]; nlinarith
      set m := min (1 - x) r
      have m0 : 0 ≤ m := le_min (by linarith) hr
      have m1 : 1 - x - m ≤ b / E := by
        rcases le_total (1 - x) r with k | k
        · simp only [m, min_eq_left k]; linarith
        · simp only [m, min_eq_right k]; linarith
      have z0 : 0 ≤ a * m := by positivity
      have z1 : a * m ≤ a * r := mul_le_mul_of_nonneg_left (min_le_right _ _) a0
      have e : exp (-(a * m)) ≤ 1 - a * m + (a * m) ^ 2 / 2 := by
        have q := quadratic_le_exp_of_nonneg z0
        have f : exp (-(a * m)) * exp (a * m) = 1 := by rw [← exp_add, neg_add_cancel, exp_zero]
        have p := exp_pos (-(a * m))
        by_contra k
        have k := not_le.1 k
        have pos : 0 < 1 - a * m + (a * m) ^ 2 / 2 := by nlinarith [sq_nonneg (a * m - 1)]
        nlinarith [mul_le_mul k.le q (by positivity) p.le, sq_nonneg ((a * m) ^ 2)]
      have l : exp (a * (x - 1)) ≤ exp (-(a * m)) :=
        exp_le_exp.2 (by nlinarith [mul_le_mul_of_nonneg_left (min_le_left (1 - x) r) a0])
      have sq : (a * m) ^ 2 ≤ (a * r) ^ 2 := by gcongr
      nlinarith [mul_le_mul_of_nonneg_left m1 a0, sq_nonneg (a * r)]
  calc _ = x ^ (n + 1) * E := by rw [mul_pow, pow_succ E]; field_simp
    _ ≤ (1 + a * (x - 1) + a * (b / E) + 0.513 * a ^ 2 * r ^ 2) * E := by gcongr
    _ = _ := by field_simp

/-- Horner's rule on rounded constants is low, by at most two units for each constant. -/
theorem horner_mem {x : ℤ} {F : ℕ} (h0 : 0 ≤ x) (h1 : x ≤ 2 ^ F) : ∀ C : List ℝ,
    (Squares.horner (C.map Int.floor) x F : ℝ) ≤ C.foldr (fun c e : ℝ => c + e * (x / 2 ^ F)) 0 ∧
      C.foldr (fun c e : ℝ => c + e * (x / 2 ^ F)) 0 - 2 * C.length ≤ Squares.horner (C.map Int.floor) x F
  | [] => by simp [Squares.horner]
  | c :: C => by
    obtain ⟨a, b⟩ := horner_mem h0 h1 C
    have f0 : (0 : ℝ) ≤ x / 2 ^ F := by positivity
    have f1 : (x / 2 ^ F : ℝ) ≤ 1 := by rw [div_le_one (by positivity)]; exact_mod_cast h1
    have e : Squares.horner ((c :: C).map Int.floor) x F = ⌊c⌋ + ⌊(Squares.horner (C.map Int.floor) x F : ℝ) * (x / 2 ^ F)⌋ := by
      rw [← mul_div_assoc, ← Int.cast_mul, show (2 ^ F : ℝ) = (2 ^ F : ℕ) by norm_cast, Int.floor_div_natCast, Int.floor_intCast]
      norm_cast
    rw [e, List.foldr_cons, List.length_cons]
    have := Int.floor_le c; have := Int.lt_floor_add_one c
    have := Int.floor_le ((Squares.horner (C.map Int.floor) x F : ℝ) * (x / 2 ^ F))
    have := Int.lt_floor_add_one ((Squares.horner (C.map Int.floor) x F : ℝ) * (x / 2 ^ F))
    have := mul_le_mul_of_nonneg_right a f0; have := mul_le_mul_of_nonneg_right b f0
    have : (C.length : ℝ) * (x / 2 ^ F) ≤ C.length := mul_le_of_le_one_right (Nat.cast_nonneg _) f1
    push_cast; constructor <;> nlinarith

theorem horner_ups {x : ℤ} (h0 : 0 ≤ x) (h1 : x ≤ 2 ^ 80) : (Squares.horner Squares.ups x 80 : ℝ) ≤ 2 ^ 80 * up (x / 2 ^ 80) ∧
    2 ^ 80 * up (x / 2 ^ 80) - 19 ≤ Squares.horner Squares.ups x 80 := by
  let C : List ℝ := 0 :: List.ofFn fun k : Fin 8 => 2 ^ 80 * delta ^ (k.val + 1) / ((k.val + 1).factorial * (exp delta - 1))
  have e : Squares.ups = C.map Int.floor := by simp only [Squares.ups, C, List.map_cons, Int.floor_zero, List.map_ofFn]; rfl
  obtain ⟨a, b⟩ := horner_mem h0 h1 C
  rw [← e] at a b
  set f : ℝ := x / 2 ^ 80
  have f0 : 0 ≤ f := by positivity
  have f1 : f ≤ 1 := by rw [div_le_one (by positivity)]; exact_mod_cast h1
  have d := delta_mem; have p := expm1_pos
  have z0 : 0 ≤ delta * f := mul_nonneg delta_pos.le f0
  have z1 : delta * f ≤ delta := mul_le_of_le_one_right delta_pos.le f1
  have v : C.foldr (fun c e => c + e * f) 0 =
      2 ^ 80 * ((∑ i ∈ Finset.range 9, (delta * f) ^ i / i.factorial) - 1) / (exp delta - 1) := by
    simp only [C, List.ofFn_succ, List.ofFn_zero, List.foldr_cons, List.foldr_nil, Fin.val_succ, Fin.val_zero, Finset.sum_range_succ,
      Finset.range_zero, Finset.sum_empty, Nat.factorial]
    push_cast; field_simp; ring
  have lo := sum_le_exp_of_nonneg z0 9
  have hi := exp_bound' z0 (by linarith) (n := 9) (by norm_num)
  have r : 2 ^ 80 * ((delta * f) ^ 9 * ((9 : ℕ) + 1) / ((9 : ℕ).factorial * (9 : ℕ))) ≤ exp delta - 1 := by
    have : (delta * f) ^ 9 ≤ 0.0027077 ^ 8 * delta := (pow_le_pow_left₀ z0 z1 9).trans (by
      rw [pow_succ]; exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ delta_pos.le d.2.le 8) delta_pos.le)
    have := add_one_le_exp delta
    norm_num [Nat.factorial] at *; nlinarith
  rw [v] at a b
  rw [up, ← mul_div_assoc]
  refine ⟨a.trans (by gcongr), le_trans ?_ b⟩
  have l : (C.length : ℝ) = 9 := by simp [C]
  have : 2 ^ 80 * (exp (delta * f) - 1) / (exp delta - 1) ≤
      2 ^ 80 * ((∑ i ∈ Finset.range 9, (delta * f) ^ i / i.factorial) - 1) / (exp delta - 1) + 1 := by
    rw [div_add_one p.ne']; exact div_le_div_of_nonneg_right (by linarith) p.le
  rw [l]; linarith

end Pingo.Scores.Fixed
