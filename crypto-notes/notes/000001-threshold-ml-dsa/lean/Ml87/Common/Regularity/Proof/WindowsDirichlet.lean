import Ml87.Common.Regularity.Proof.Windows
import Ml87.Common.Regularity.Proof.FineEnv
import Ml87.Common.Regularity.Proof.NumPower
import Ml87.Common.Regularity.Proof.Few
-- A copy of `Common.Regularity.Proof.WindowsDirichlet` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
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

end Common.Regularity.Windows
