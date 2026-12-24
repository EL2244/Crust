import Common.Regularity.Proof.Windows
import Common.Regularity.Proof.FineEnv
import Common.Regularity.Proof.NumPower
import Common.Regularity.Proof.Few
/-! # The character sum of a window: its second and fourth moments, and its envelopes -/
noncomputable section
namespace Common.Regularity.Windows
open Classical Finset Real _root_.Common.Regularity.Num
open scoped BigOperators

/-- Parseval's identity for a family of points: the sum of squared moduli counts the pairs that meet. -/
theorem sum_norm_sq {ι : Type} (I : Finset ι) (g : ι → Fq) :
    ∑ x : Fq, ‖∑ i ∈ I, (ZMod.stdAddChar (x * g i) : ℂ)‖ ^ 2 =
      q * ∑ i ∈ I, ∑ j ∈ I, if g i = g j then (1 : ℝ) else 0 := by
  have one (x : Fq) : ((‖∑ i ∈ I, (ZMod.stdAddChar (x * g i) : ℂ)‖ ^ 2 : ℝ) : ℂ) =
      ∑ i ∈ I, ∑ j ∈ I, (ZMod.stdAddChar (x * (g i - g j)) : ℂ) := by
    rw [Complex.ofReal_pow, ← Complex.mul_conj', map_sum, sum_mul_sum]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [← AddChar.map_neg_eq_conj, ← AddChar.map_add_eq_mul, mul_sub, sub_eq_add_neg]
  refine Complex.ofReal_injective ?_
  rw [Complex.ofReal_sum, sum_congr rfl fun x _ => one x, sum_comm, Complex.ofReal_mul, Complex.ofReal_sum, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm, Complex.ofReal_sum, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar q), ZMod.card]
  by_cases h : g i = g j <;> simp [h, sub_eq_zero]

theorem hat_range {W : ℕ} (hW : W ≤ q) (x : Fq) :
    hat (span 0 W) x = ∑ j ∈ range W, (ZMod.stdAddChar (x * (j : Fq)) : ℂ) := by
  rw [hat, span, sum_image (span_injOn 0 hW)]
  simp only [zero_add, Int.cast_natCast]

theorem cast_eq_iff {a b : ℕ} (ha : a < q) (hb : b < q) : (a : Fq) = b ↔ a = b := by
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

theorem sum_hat_sq {W : ℕ} (hW : W ≤ q) : ∑ x, ‖hat (span 0 W) x‖ ^ 2 = q * W := by
  simp only [hat_range hW]
  rw [sum_norm_sq (range W) fun j : ℕ => (j : Fq), sum_congr rfl fun i hi => ?_, sum_const, card_range, nsmul_one]
  rw [sum_congr rfl fun j hj => if_congr (cast_eq_iff ((mem_range.1 hi).trans_le hW) ((mem_range.1 hj).trans_le hW))
    rfl rfl, sum_ite_eq, if_pos hi]

theorem sum_gap (W : ℕ) : 3 * ∑ a ∈ range W, ∑ c ∈ range W, |(a : ℝ) - c| = W ^ 3 - W := by
  have side (n : ℕ) (t : ℝ) : 2 * ∑ a ∈ range n, (t - a) = 2 * n * t - n * (n - 1) := by
    induction n with
    | zero => simp
    | succ n ih => rw [sum_range_succ, mul_add, ih]; push_cast; ring
  induction W with
  | zero => simp
  | succ W ih =>
    have e1 : ∑ a ∈ range W, |(a : ℝ) - W| = ∑ a ∈ range W, ((W : ℝ) - a) := sum_congr rfl fun a ha => by
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (by exact_mod_cast (mem_range.1 ha).le))]
    have e2 : ∑ a ∈ range W, |(W : ℝ) - a| = ∑ a ∈ range W, ((W : ℝ) - a) := by
      rw [← e1]; exact sum_congr rfl fun a _ => abs_sub_comm _ _
    simp only [sum_range_succ, sum_add_distrib]
    rw [e1, e2, sub_self, abs_zero]
    have := side W W
    push_cast
    linear_combination ih + 3 * this

theorem meet {W a c : ℕ} (ha : a < W) (hc : c < W) :
    (∑ b ∈ range W, ∑ d ∈ range W, if a + b = c + d then (1 : ℝ) else 0) = W - |(a : ℝ) - c| := by
  have inner (b : ℕ) : (∑ d ∈ range W, if a + b = c + d then (1 : ℝ) else 0) =
      if c ≤ a + b ∧ a + b < c + W then 1 else 0 := by
    split_ifs with h
    · rw [sum_eq_single_of_mem (a + b - c) (mem_range.2 (by omega)) fun d _ hd => if_neg (by omega), if_pos (by omega)]
    · exact sum_eq_zero fun d hd => if_neg (by have := mem_range.1 hd; omega)
  rw [sum_congr rfl fun b _ => inner b, sum_boole,
    show {b ∈ range W | c ≤ a + b ∧ a + b < c + W} = Ico (c - a) (W - (a - c)) by
      ext b; simp only [mem_filter, mem_range, mem_Ico]; omega, Nat.card_Ico]
  rcases le_total a c with h | h
  · rw [Nat.sub_eq_zero_of_le h, Nat.sub_zero, Nat.cast_sub (by omega), Nat.cast_sub h, abs_sub_comm,
      abs_of_nonneg (sub_nonneg.2 (by exact_mod_cast h))]
  · rw [Nat.sub_eq_zero_of_le h, Nat.sub_zero, Nat.cast_sub (by omega), Nat.cast_sub h,
      abs_of_nonneg (sub_nonneg.2 (by exact_mod_cast h))]

theorem sum_hat_four {W : ℕ} (hW : 2 * W ≤ q) : 3 * ∑ x, ‖hat (span 0 W) x‖ ^ 4 = q * (W * (2 * W ^ 2 + 1)) := by
  have sq (x : Fq) : ‖hat (span 0 W) x‖ ^ 4 =
      ‖∑ p ∈ range W ×ˢ range W, (ZMod.stdAddChar (x * ((p.1 + p.2 : ℕ) : Fq)) : ℂ)‖ ^ 2 := by
    rw [show 4 = 2 * 2 from rfl, pow_mul, ← norm_pow, sq (hat _ _), hat_range (by omega), sum_mul_sum, sum_product]
    simp only [Nat.cast_add, mul_add, AddChar.map_add_eq_mul]
  have count : (∑ p ∈ range W ×ˢ range W, ∑ r ∈ range W ×ˢ range W,
      if ((p.1 + p.2 : ℕ) : Fq) = ((r.1 + r.2 : ℕ) : Fq) then (1 : ℝ) else 0) =
      ∑ a ∈ range W, ∑ c ∈ range W, ((W : ℝ) - |(a : ℝ) - c|) := by
    rw [sum_product]
    refine sum_congr rfl fun a ha => ?_
    simp only [sum_product]
    rw [sum_comm]
    refine sum_congr rfl fun c hc => ?_
    rw [← meet (mem_range.1 ha) (mem_range.1 hc)]
    refine sum_congr rfl fun b hb => sum_congr rfl fun d hd => if_congr (cast_eq_iff ?_ ?_) rfl rfl
    · have := mem_range.1 ha; have := mem_range.1 hb; omega
    · have := mem_range.1 hc; have := mem_range.1 hd; omega
  rw [sum_congr rfl fun x _ => sq x, sum_norm_sq _ fun p : ℕ × ℕ => ((p.1 + p.2 : ℕ) : Fq), count]
  simp only [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul]
  linear_combination (-(q : ℝ)) * sum_gap W

theorem dir_nonneg (W : ℕ) (x : Fq) : 0 ≤ dir W x := div_nonneg (norm_nonneg _) (Nat.cast_nonneg _)

theorem shape_dir {W : ℕ} (h0 : 0 < W) (hW : W ≤ q) : Shape (dir W) := by
  have W0 : (0 : ℝ) < W := by exact_mod_cast h0
  refine ⟨?_, fun x => ⟨dir_nonneg W x, (div_le_one W0).2 ((norm_hat_le_card _ x).trans_eq (by rw [card_span 0 hW]))⟩⟩
  rw [dir, hat_range hW]
  simp [W0.ne']

theorem sin_ang_pos {x : Fq} (hx : x ≠ 0) : 0 < sin (ang x.valMinAbs.natAbs) := by
  have : (0 : ℝ) < x.valMinAbs.natAbs := by exact_mod_cast Nat.pos_of_ne_zero fun h => hx (size_eq_zero h)
  exact lt_of_lt_of_le (by positivity) (sin_ang_ge (size_le x))

/-- The modulus in terms of the angle of the frequency. -/
theorem dir_eq {W : ℕ} (hW : W ≤ q) {x : Fq} (hx : x ≠ 0) :
    dir W x = |sin (ang x.valMinAbs.natAbs * W)| / (W * sin (ang x.valMinAbs.natAbs)) := by
  rw [dir, ← norm_hat_span 0 hW x, mul_div_mul_right _ _ (sin_ang_pos hx).ne']

theorem dirichlet : Dirichlet := by
  intro W h0 hW
  have W0 : (W : ℝ) ≠ 0 := by exact_mod_cast h0.ne'
  refine ⟨shape_dir h0 (by omega), ?_, ?_, fun x hx => ?_⟩
  · simp only [power, dir, div_pow]
    rw [← sum_div, sum_hat_sq (by omega)]
    field_simp
  · simp only [power, dir, div_pow]
    rw [← sum_div, eq_div_iff (by positivity), div_mul_eq_mul_div, div_eq_iff (by positivity)]
    linear_combination (W : ℝ) ^ 3 * sum_hat_four hW
  · rw [dir_eq (by omega) hx, ang, show ((q : ℕ) : ℝ) = 8380417 by norm_num [q]]
    congr 3
    ring

/-- The modulus is at most one over W times any positive lower bound on the sine. -/
theorem dir_le_inv {W : ℕ} (h0 : 0 < W) (hW : W ≤ q) {x : Fq} {s : ℝ} (s0 : 0 < s)
    (hs : s ≤ sin (ang x.valMinAbs.natAbs)) : dir W x ≤ 1 / (W * s) := by
  have W0 : (0 : ℝ) < W := by exact_mod_cast h0
  have h := (mul_le_mul_of_nonneg_left hs (norm_nonneg _)).trans (norm_hat_span_mul_le 0 hW x)
  rw [dir, div_le_div_iff₀ W0 (by positivity)]
  nlinarith

theorem dir_le_far {W : ℕ} (h0 : 0 < W) (hW : W ≤ q) {x : Fq} (hx : 0 < x.valMinAbs.natAbs) :
    dir W x ≤ q / (2 * W * x.valMinAbs.natAbs) := by
  have n0 : (0 : ℝ) < x.valMinAbs.natAbs := by exact_mod_cast hx
  have W0 : (0 : ℝ) < W := by exact_mod_cast h0
  refine (dir_le_inv h0 hW (by positivity) (sin_ang_ge (size_le x))).trans_eq ?_
  rw [show ((q : ℕ) : ℝ) = 8380417 by norm_num [q]]
  field_simp

theorem dir_le_mid {W : ℕ} (h0 : 0 < W) (hW : W ≤ q) {x : Fq} (hx : 0 < x.valMinAbs.natAbs)
    (hn : x.valMinAbs.natAbs ≤ 16384) : dir W x ≤ q / (3.1415 * W * x.valMinAbs.natAbs) := by
  have n0 : (0 : ℝ) < x.valMinAbs.natAbs := by exact_mod_cast hx
  have W0 : (0 : ℝ) < W := by exact_mod_cast h0
  refine (dir_le_inv h0 hW (by positivity) (Fine.sin_ang_mid hn)).trans_eq ?_
  rw [show ((q : ℕ) : ℝ) = 8380417 by norm_num [q]]
  field_simp

/-- From a size r of at most 16,384 on, the modulus stays under its bound at r, since the sine rises. -/
theorem dir_le_from {W r : ℕ} (h0 : 0 < W) (hW : W ≤ q) (r0 : 0 < r) (hr : r ≤ 16384) {x : Fq}
    (hx : r ≤ x.valMinAbs.natAbs) : dir W x ≤ q / (3.1415 * W * r) := by
  have n0 : (0 : ℝ) < r := by exact_mod_cast r0
  have W0 : (0 : ℝ) < W := by exact_mod_cast h0
  have mono : ang r ≤ ang x.valMinAbs.natAbs := by
    have : (r : ℝ) ≤ x.valMinAbs.natAbs := by exact_mod_cast hx
    unfold ang; gcongr
  refine (dir_le_inv h0 hW (by positivity) ((Fine.sin_ang_mid hr).trans (sin_le_sin_of_le_of_le_pi_div_two
    (by linarith [ang_nonneg r, pi_pos]) (ang_le (size_le x)) mono))).trans_eq ?_
  rw [show ((q : ℕ) : ℝ) = 8380417 by norm_num [q]]
  field_simp

theorem inv_tail {k K : ℕ} (h : k ≤ K) : ∑ n ∈ Ioc k K, (n : ℝ)⁻¹ ≤ 1 + log K - log (k + 1) := by
  have cast (m : ℕ) : ((harmonic m : ℚ) : ℝ) = ∑ n ∈ Ioc 0 m, (n : ℝ)⁻¹ := by
    rw [harmonic_eq_sum_Icc, show Icc 1 m = Ioc 0 m by ext; simp only [mem_Icc, mem_Ioc]; omega]
    push_cast
    rfl
  have hi := harmonic_le_one_add_log K
  have lo := log_add_one_le_harmonic k
  rw [cast] at hi lo
  rw [← sum_Ioc_consecutive _ (Nat.zero_le k) h] at hi
  push_cast at lo
  linarith

/-- The sum of the moduli loses a logarithm against the sum of their squares. -/
theorem power_dir_one {W : ℕ} (h0 : 0 < W) (hW : W ≤ q) : power (dir W) 1 ≤ 1 + q / W * (2 + log W) := by
  have W0 : (0 : ℝ) < W := by exact_mod_cast h0
  have sh := shape_dir h0 hW
  set k := q / (2 * W) with hk
  let phi : ℕ → ℝ := fun n => if n ≤ k then 1 else q / (2 * W) * (n : ℝ)⁻¹
  have q0 : ((q : ℕ) : ℝ) = 8380417 := by norm_num [q]
  have kK : k ≤ 4190208 := (Nat.div_le_div_left (Nat.le_mul_of_pos_right 2 h0) two_pos).trans_eq rfl
  have k1 : (k : ℝ) ≤ q / (2 * W) := by
    rw [le_div_iff₀ (by positivity)]; exact_mod_cast Nat.div_mul_le_self q (2 * W)
  have k2 : (q : ℝ) / (2 * W) ≤ k + 1 := by
    rw [div_le_iff₀ (by positivity)]
    have := Nat.lt_div_mul_add (a := q) (b := 2 * W) (by omega)
    rw [← hk] at this
    have : (q : ℝ) < k * (2 * W) + 2 * W := by exact_mod_cast this
    linarith
  have env (x : Fq) : dir W x ^ 1 ≤ phi x.valMinAbs.natAbs := by
    rw [pow_one]
    simp only [phi]
    split_ifs with h
    · exact (sh.2 x).2
    · exact (dir_le_far h0 hW ((Nat.zero_le k).trans_lt (not_le.1 h))).trans_eq (by rw [← div_div, div_eq_mul_inv])
  refine (sum_le_sum fun x _ => env x).trans ((sum_size_le q phi fun n => ?_).trans ?_)
  · simp only [phi]; split_ifs <;> positivity
  have a : ∑ n ∈ Ioc 0 k, phi n = k := by
    rw [sum_congr rfl fun n hn => if_pos (mem_Ioc.1 hn).2, sum_const, Nat.card_Ioc, Nat.sub_zero, nsmul_one]
  have b : ∑ n ∈ Ioc k 4190208, phi n ≤ q / (2 * W) * (1 + log W) := by
    rw [sum_congr rfl fun n hn => if_neg (not_le.2 (mem_Ioc.1 hn).1), ← mul_sum]
    refine mul_le_mul_of_nonneg_left ((inv_tail kK).trans ?_) (by positivity)
    have : log ((4190208 : ℕ) : ℝ) ≤ log (W * (k + 1)) := by
      refine log_le_log (by norm_num) ?_
      rw [div_le_iff₀ (by positivity), q0] at k2
      push_cast
      nlinarith
    rw [log_mul W0.ne' (by positivity)] at this
    linarith
  rw [show q / 2 = 4190208 from rfl, ← sum_Ioc_consecutive _ (Nat.zero_le k) kK, a,
    show phi 0 = 1 from if_pos (Nat.zero_le k)]
  have e : (q : ℝ) / W = 2 * (q / (2 * W)) := by field_simp
  rw [e]
  nlinarith

theorem power_dir_wide : power (dir 32768) 1 ≤ 12.5 * (q / (32768 : ℕ)) := by
  refine (power_dir_one (by norm_num) (by norm_num [q])).trans ?_
  have : log ((32768 : ℕ) : ℝ) = 15 * log 2 := by rw [show ((32768 : ℕ) : ℝ) = 2 ^ 15 by norm_num, log_pow]; norm_num
  rw [this]
  have := log_two_lt_d9
  norm_num [q] at this ⊢
  linarith

theorem power_dir_narrow : power (dir 8192) 1 ≤ 11.1 * (q / (8192 : ℕ)) := by
  refine (power_dir_one (by norm_num) (by norm_num [q])).trans ?_
  have : log ((8192 : ℕ) : ℝ) = 13 * log 2 := by rw [show ((8192 : ℕ) : ℝ) = 2 ^ 13 by norm_num, log_pow]; norm_num
  rw [this]
  have := log_two_lt_d9
  norm_num [q] at this ⊢
  linarith

/-- Elements that live in five or six slots have four or three large coefficients. -/
theorem large_five : Large 5 8457 4 :=
  Few.large (d := 16) (n := 16) (B := 8456) rfl (by decide) (by decide) (by norm_num) (by norm_num [q, Nat.factorial])
    fun _ _ => by omega
theorem large_six : Large 6 3123 3 :=
  Few.large (d := 16) (n := 16) (B := 3122) rfl (by decide) (by decide) (by norm_num) (by norm_num [q, Nat.factorial])
    fun _ _ => by omega

end Common.Regularity.Windows
