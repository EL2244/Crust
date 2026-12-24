import Moulin.Statement.Acceptance
/-! # The mean of the public probability

For a fixed mask, the test admits an interval of values of the noise, so the inner sum is geometric. -/
noncomputable section
namespace Moulin.Acceptance
open Common Finset Classical

/-- The scale of the noise. -/
def scale : ℝ := 6 * variance
theorem scale_eq : scale = 2834602974720 := by unfold scale variance; norm_num
theorem scale_pos : 0 < scale := by rw [scale_eq]; norm_num

theorem geometric (a b : ℕ) (h : a ≤ b) :
    scale * (Real.exp (-(a : ℝ) / scale) - Real.exp (-(b : ℝ) / scale)) ≤ ∑ n ∈ Ico a b, Real.exp (-(n : ℝ) / scale) := by
  induction b, h using Nat.le_induction with
  | base => simp
  | succ b h ih =>
    rw [sum_Ico_succ_top h]
    have e : Real.exp (-((b + 1 : ℕ) : ℝ) / scale) = Real.exp (-(b : ℝ) / scale) * Real.exp (-(1 / scale)) := by
      rw [← Real.exp_add]; congr 1; push_cast; ring
    have l : 1 - 1 / scale ≤ Real.exp (-(1 / scale)) := by linarith [Real.add_one_le_exp (-(1 / scale))]
    have p := Real.exp_pos (-(b : ℝ) / scale)
    have s := scale_pos
    have : scale * (Real.exp (-(b : ℝ) / scale) * (1 - Real.exp (-(1 / scale)))) ≤ scale * (Real.exp (-(b : ℝ) / scale) * (1 / scale)) := by
      gcongr; linarith
    rw [e]
    have c : scale * (Real.exp (-(b : ℝ) / scale) * (1 / scale)) = Real.exp (-(b : ℝ) / scale) := by field_simp
    nlinarith

/-- The distance from the mask to the end of its cell is at most this. -/
def rest (r : Fp) : ℕ := 2 ^ 37 - 1 - r.val % 2 ^ 37
theorem admits (ρ : Row) (h : ρ.hi < P) (r : Fp) {n : ℕ} (h1 : ρ.lo + rest r ≤ n) (h2 : n < ρ.hi - 2 ^ 37) : Accepts ρ (r + n) r := by
  have hr : r.val < P := ZMod.val_lt r
  have up (m : ℕ) (hm : r.val ≤ m) (hn : m - r.val ≤ n) : (r + n - m : Fp).val = n - (m - r.val) := by
    rw [show (r + n - m : Fp) = ((n - (m - r.val) : ℕ) : Fp) by
      rw [Nat.cast_sub hn, Nat.cast_sub hm, ZMod.natCast_zmod_val]; ring, ZMod.val_natCast_of_lt (by omega)]
  have down (m : ℕ) (hm : m ≤ r.val) (hn : n + (r.val - m) < P) : (r + n - m : Fp).val = n + (r.val - m) := by
    rw [show (r + n - m : Fp) = ((n + (r.val - m) : ℕ) : Fp) by
      rw [Nat.cast_add, Nat.cast_sub hm, ZMod.natCast_zmod_val]; ring, ZMod.val_natCast_of_lt hn]
  unfold rest at h1
  unfold Accepts Admitted
  dsimp only
  rw [up _ (by omega) (by omega), down _ (by omega) (by omega)]
  omega
theorem sum_cast_le {p : ℕ} [NeZero p] (s : Finset ℕ) (t : Finset (ZMod p)) (f : ℕ → ℝ) (f0 : ∀ n, 0 ≤ f n) (lt : ∀ n ∈ s, n < p)
    (h : ∀ n ∈ s, (n : ZMod p) ∈ t) : ∑ n ∈ s, f n ≤ ∑ y ∈ t, f y.val := by
  rw [← sum_congr rfl fun (n : ℕ) hn => show f (n : ZMod p).val = f n by rw [ZMod.val_natCast_of_lt (lt n hn)],
    ← sum_image (g := fun n : ℕ => (n : ZMod p)) (f := fun y => f y.val) fun a ha b hb e => by
      have := congrArg ZMod.val e
      rwa [ZMod.val_natCast_of_lt (lt a ha), ZMod.val_natCast_of_lt (lt b hb)] at this]
  refine sum_le_sum_of_subset_of_nonneg (fun y hy => ?_) fun _ _ _ => f0 _
  obtain ⟨n, hn, rfl⟩ := mem_image.1 hy
  exact h n hn
theorem inner (ρ : Row) (h : ρ.hi < P) (h' : ρ.lo + 2 ^ 37 ≤ ρ.hi - 2 ^ 37) (r : Fp) :
    scale * (Real.exp (-(ρ.lo : ℝ) / scale) * (1 - rest r / scale) - Real.exp (-((ρ.hi - 2 ^ 37 : ℕ) : ℝ) / scale)) ≤
      ∑ y : Fp with Accepts ρ (r + y) r, Real.exp (-(y.val : ℝ) / scale) := by
  have hr : rest r < 2 ^ 37 := by unfold rest; omega
  have e : Real.exp (-(ρ.lo : ℝ) / scale) * (1 - rest r / scale) ≤ Real.exp (-((ρ.lo + rest r : ℕ) : ℝ) / scale) := by
    rw [show -((ρ.lo + rest r : ℕ) : ℝ) / scale = -(ρ.lo : ℝ) / scale + -(rest r / scale) by push_cast; ring, Real.exp_add]
    exact mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (-((rest r : ℝ) / scale))]) (Real.exp_pos _).le
  refine (mul_le_mul_of_nonneg_left (sub_le_sub_right e _) scale_pos.le).trans ((geometric _ _ (by omega)).trans ?_)
  have lt {n} (hn : n ∈ Ico (ρ.lo + rest r) (ρ.hi - 2 ^ 37)) : n < P := (mem_Ico.1 hn).2.trans_le ((Nat.sub_le ..).trans h.le)
  exact sum_cast_le _ _ (fun n => Real.exp (-(n : ℝ) / scale)) (fun _ => (Real.exp_pos _).le) (fun _ => lt) fun n hn =>
    mem_filter.2 ⟨mem_univ _, admits ρ h r (mem_Ico.1 hn).1 (mem_Ico.1 hn).2⟩
theorem sum_periods (M k : ℕ) (f : ℕ → ℕ) : ∑ i ∈ range (M * k), f (i % M) = k * ∑ i ∈ range M, f i := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, sum_range_add, ih, Nat.succ_mul]
    exact congrArg _ (sum_congr rfl fun i hi => by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (mem_range.1 hi)])
theorem sum_rest_of (M p : ℕ) (h : p ≤ M * 120) : (∑ i ∈ range p, (M - 1 - i % M)) * 2 ≤ 120 * (M * M) := by
  have a : ∑ i ∈ range p, (M - 1 - i % M) ≤ 120 * ∑ i ∈ range M, (M - 1 - i) :=
    (sum_le_sum_of_subset (range_subset_range.2 h)).trans_eq (sum_periods M 120 fun i => M - 1 - i)
  rw [sum_range_reflect (fun i => i) M] at a
  have b := sum_range_id_mul_two M
  have c : M * (M - 1) ≤ M * M := Nat.mul_le_mul_left _ (Nat.sub_le ..)
  omega
theorem sum_rest : ∑ r : Fp, (rest r : ℝ) ≤ 60 * (2 ^ 37 * 2 ^ 37) := by
  have e : ∑ r : Fp, rest r = ∑ i ∈ range P, (2 ^ 37 - 1 - i % 2 ^ 37) :=
    sum_nbij' (fun r => r.val) (fun i => (i : Fp)) (fun r _ => mem_range.2 (ZMod.val_lt r)) (fun _ _ => mem_univ _)
      (fun r _ => ZMod.natCast_zmod_val r) (fun i hi => ZMod.val_natCast_of_lt (mem_range.1 hi)) fun _ _ => rfl
  have := sum_rest_of (2 ^ 37) P (by unfold P; norm_num)
  rw [← e] at this
  have h : ((∑ r : Fp, rest r : ℕ) : ℝ) * 2 ≤ 120 * (2 ^ 37 * 2 ^ 37) := by exact_mod_cast this
  push_cast at h; linarith

theorem digits (x : ℝ) (n : ℕ) : (1 - x) * ∏ i ∈ range n, (1 + x ^ 2 ^ i) = 1 - x ^ 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [prod_range_succ, ← mul_assoc, ih, pow_succ 2 n, pow_mul]; ring
theorem exp_neg_ge {y b : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ 1) (n : ℕ) (hb : 0 < b)
    (h : b * (1 + y + y ^ 2 / 2 + y ^ 3 / 6 + y ^ 4 / 24 + y ^ 5 / 120 + y ^ 6 / 720 + y ^ 7 * 8 / (5040 * 7)) ^ n ≤ 1) :
    b ≤ Real.exp (-(n * y)) := by
  have e := Real.exp_bound' h0 h1 (n := 7) (by norm_num)
  simp only [sum_range_succ, sum_range_zero, Nat.factorial] at e
  norm_num at e
  rw [Real.exp_neg, Real.exp_nat_mul, le_inv_comm₀ hb (by positivity), ← one_div, le_div_iff₀' hb]
  refine le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.exp_pos _).le ?_ n) hb.le) h
  linarith
theorem exp_neg_le {y z b : ℝ} (h0 : 0 ≤ y) (hz : y ≤ z) (h : 1 ≤ b * ∑ i ∈ range 16, y ^ i / i.factorial) (hb : 0 < b) : Real.exp (-z) ≤ b := by
  rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) hb, ← one_div, div_le_iff₀' hb]
  exact h.trans (mul_le_mul_of_nonneg_left ((Real.sum_le_exp_of_nonneg h0 16).trans (Real.exp_le_exp.2 hz)) hb.le)
theorem density_ge : 1.0091 ≤ scale * density := by
  set a : ℝ := 1 / scale * 2 ^ 31 with ha
  set x := Real.exp (-a) with hx
  have a0 : 0 < a := by have := scale_pos; positivity
  have a1 : a ≤ 0.00076 := by rw [ha, scale_eq]; norm_num
  have x0 : 0 < x := Real.exp_pos _
  have x1 : x < 1 := _root_.Real.exp_lt_one_iff.2 (by linarith)
  have pw (i : ℕ) : x ^ 2 ^ i = Real.exp (-(1 / scale * 2 ^ (31 + i))) := by
    rw [hx, ← Real.exp_nat_mul, ha]; congr 1; push_cast; ring
  have fac (i : ℕ) : 1 - 1 / (1 + Real.exp (1 / scale * 2 ^ (31 + i))) = (1 + x ^ 2 ^ i)⁻¹ := by
    rw [pw, Real.exp_neg]; have := Real.exp_pos (1 / scale * 2 ^ (31 + i)); field_simp; ring
  set top := x ^ 2 ^ 11 with ht
  have t0 : 0 < top := pow_pos x0 _
  have t1 : top < 1 := pow_lt_one₀ x0.le x1 (by norm_num)
  have t3 : 0.0095 ≤ top ^ 3 := by
    rw [ht, pw, ← Real.exp_nat_mul]
    refine (exp_neg_ge (y := 0.931) (by norm_num) (by norm_num) 5 (by norm_num) (by norm_num)).trans (Real.exp_le_exp.2 ?_)
    rw [scale_eq]; norm_num
  have prod : ∏ i : Fin 11, (1 - 1 / (1 + Real.exp (1 / scale * 2 ^ (31 + i.val)))) = (1 - x) / (1 - top) := by
    rw [Fin.prod_univ_eq_prod_range (fun i => 1 - 1 / (1 + Real.exp (1 / scale * 2 ^ (31 + i)))) 11, prod_congr rfl fun i _ => fac i,
      prod_inv_distrib, ht, ← digits x 11]
    have : ∏ i ∈ range 11, (1 + x ^ 2 ^ i) ≠ 0 := (prod_pos fun i _ => by positivity).ne'
    have : 1 - x ≠ 0 := by linarith
    field_simp
  have smooth : 1 ≤ (∑ n : Fin (2 ^ 31), Real.exp (1 / scale * n.val)) / 2 ^ 31 := by
    rw [le_div_iff₀ (by positivity), one_mul]
    have := card_nsmul_le_sum univ (fun n : Fin (2 ^ 31) => Real.exp (1 / scale * n.val)) 1 fun n _ =>
      Real.one_le_exp (by have := scale_pos; positivity)
    rw [card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at this
    exact_mod_cast this
  have low : a * (1 - a / 2) ≤ 1 - x := by
    have q := Real.quadratic_le_exp_of_nonneg a0.le
    have : x * (1 + a + a ^ 2 / 2) ≤ 1 := by
      rw [hx, Real.exp_neg]; exact (mul_le_mul_of_nonneg_left q (inv_nonneg.2 (_root_.Real.exp_pos _).le)).trans_eq (inv_mul_cancel₀ (Real.exp_pos _).ne')
    have p : 0 < 1 + a + a ^ 2 / 2 := add_pos (add_pos one_pos a0) (half_pos (pow_pos a0 2))
    refine le_of_mul_le_mul_right ?_ p
    have : a * (1 - a / 2) * (1 + a + a ^ 2 / 2) = a + a ^ 2 / 2 - a ^ 4 / 4 := by ring
    rw [this, sub_mul, one_mul]
    linarith [pow_pos a0 4]
  have e : scale * density = (1 - x) / a / (1 - top ^ 3) * ((∑ n : Fin (2 ^ 31), Real.exp (1 / scale * n.val)) / 2 ^ 31) ^ 4 := by
    have : density = (1 - x) / (1 - top) * (1 / (1 + top + top ^ 2)) *
        ((∑ n : Fin (2 ^ 31), Real.exp (1 / scale * n.val)) / 2 ^ 31) ^ 4 / 2 ^ 31 := by
      rw [← prod, ht, pw]; rfl
    rw [this, show 1 - top ^ 3 = (1 - top) * (1 + top + top ^ 2) by ring, ha]
    generalize ((∑ n : Fin (2 ^ 31), Real.exp (1 / scale * n.val)) / 2 ^ 31) ^ 4 = S
    have := scale_pos.ne'; have : 1 - top ≠ 0 := by linarith
    field_simp
  rw [e]
  refine le_trans ?_ (le_mul_of_one_le_right (by have : top ^ 3 < 1 := pow_lt_one₀ t0.le t1 (by norm_num); apply div_nonneg (div_nonneg _ a0.le) <;> linarith)
    (one_le_pow₀ smooth))
  have : top ^ 3 < 1 := pow_lt_one₀ t0.le t1 (by norm_num)
  rw [le_div_iff₀ (by linarith), le_div_iff₀ a0]
  nlinarith

theorem mean_ge (ρ : Row) (h : ρ.hi < P) (h' : ρ.lo + 2 ^ 37 ≤ ρ.hi - 2 ^ 37) {l u : ℝ} (hl : l ≤ Real.exp (-(ρ.lo : ℝ) / scale))
    (hu : Real.exp (-((ρ.hi - 2 ^ 37 : ℕ) : ℝ) / scale) ≤ u) (h0 : 0 ≤ l * 0.97573 - u) : 1.0091 * (l * 0.97573 - u) ≤ publicMean ρ := by
  have hP : (P : ℝ) = 16476570255361 := by unfold P; norm_num
  have swap : ∑ v, publicChance ρ v = density * ∑ r : Fp, ∑ y : Fp with Accepts ρ (r + y) r, Real.exp (-(y.val : ℝ) / scale) := by
    simp only [publicChance, ← mul_sum, sum_filter]
    rw [sum_comm, sum_comm (f := fun r y : Fp => if Accepts ρ (r + y) r then Real.exp (-(y.val : ℝ) / scale) else 0)]
    refine congrArg _ (sum_congr rfl fun y _ => (sum_equiv (Equiv.addRight y) (by simp) fun r _ => ?_).symm)
    simp only [Equiv.coe_addRight, add_sub_cancel_right]; rfl
  have all := sum_le_sum fun r (_ : r ∈ univ) => inner ρ h h' r
  set L := Real.exp (-(ρ.lo : ℝ) / scale); set U := Real.exp (-((ρ.hi - 2 ^ 37 : ℕ) : ℝ) / scale)
  have L0 : 0 < L := Real.exp_pos _
  have card : (Fintype.card Fp : ℝ) = P := by rw [ZMod.card]
  have e : ∑ r : Fp, scale * (L * (1 - rest r / scale) - U) = scale * (P * (L - U) - L * (∑ r : Fp, (rest r : ℝ)) / scale) := by
    simp only [← mul_sum, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, card, ← sum_div]; ring
  have r1 : (∑ r : Fp, (rest r : ℝ)) / scale ≤ P * 0.02427 := by
    rw [div_le_iff₀ scale_pos, hP, scale_eq]; exact sum_rest.trans (by norm_num)
  have d := density_ge
  have d0 : 0 < density := (mul_pos_iff_of_pos_left scale_pos).1 (lt_of_lt_of_le (by norm_num) d)
  have P0 : (0 : ℝ) < P := by rw [hP]; norm_num
  rw [publicMean, swap, le_div_iff₀ P0]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (e.symm.trans_le all) d0.le)
  have m : P * (l * 0.97573 - u) ≤ P * (L - U) - L * (∑ r : Fp, (rest r : ℝ)) / scale := by
    rw [mul_div_assoc]
    have k := mul_le_mul_of_nonneg_left r1 L0.le
    have k1 := mul_le_mul_of_nonneg_left hl P0.le; have k2 := mul_le_mul_of_nonneg_left hu P0.le
    clear swap all e d d0 card hP
    generalize (∑ r : Fp, (rest r : ℝ)) / scale = S at *; generalize (P : ℝ) = p at *
    nlinarith
  calc 1.0091 * (l * 0.97573 - u) * P = 1.0091 * (P * (l * 0.97573 - u)) := by ring
    _ ≤ scale * density * (P * (L - U) - L * (∑ r : Fp, (rest r : ℝ)) / scale) :=
      mul_le_mul d m (mul_nonneg P0.le h0) (by linarith)
    _ = _ := by ring
theorem «public» : Public := by
  constructor
  · refine le_trans (by norm_num) (mean_ge .small (by decide) (by decide) (l := 0.6228) (u := 0.02405) ?_ ?_ (by norm_num))
    · refine (exp_neg_ge (y := 0.47341) (by norm_num) (by norm_num) 1 (by norm_num) (by norm_num)).trans (Real.exp_le_exp.2 ?_)
      rw [scale_eq]; norm_num [Row.small]
    · rw [neg_div]
      refine exp_neg_le (y := 3.728) (by norm_num) ?_ (by simp only [sum_range_succ, Nat.factorial]; norm_num) (by norm_num)
      rw [scale_eq]; norm_num [Row.small]
  · refine le_trans (by norm_num) (mean_ge .large (by decide) (by decide) (l := 0.5669) (u := 0.02866) ?_ ?_ (by norm_num))
    · refine (exp_neg_ge (y := 0.56748) (by norm_num) (by norm_num) 1 (by norm_num) (by norm_num)).trans (Real.exp_le_exp.2 ?_)
      rw [scale_eq]; norm_num [Row.large]
    · rw [neg_div]
      refine exp_neg_le (y := 3.5525) (by norm_num) ?_ (by simp only [sum_range_succ, Nat.factorial]; norm_num) (by norm_num)
      rw [scale_eq]; norm_num [Row.large]
theorem chance_ge (h : OneBlock.RealTest) {ρ} (hρ : ρ ∈ [Row.small, Row.large]) {s} (hs : KeyTest s) (c j) :
    publicMean ρ - OneBlock.gap ≤ chance ρ s c j := by
  have P0 : (0 : ℝ) < P := by unfold P; norm_num
  have all := sum_le_sum fun v (_ : v ∈ univ) => show publicChance ρ v - OneBlock.gap ≤ OneBlock.mean (OneBlock.passes (Verdict.test ρ s) (v, c) j) by
    have := (abs_le.1 (h ρ hρ s hs (v, c) (v, c) j (j + 1) (by revert j; decide)).1).1
    linarith
  rw [sum_sub_distrib, sum_const, card_univ, ZMod.card, nsmul_eq_mul] at all
  rw [publicMean, chance, le_div_iff₀ P0, sub_mul, div_mul_cancel₀ _ P0.ne']
  linarith
theorem claim : Claim := ⟨«public», fun h s hs c j => by
  have g : OneBlock.gap ≤ 0.0001 := by unfold OneBlock.gap; norm_num
  have a := chance_ge h (ρ := .small) (by simp) hs c j; have b := chance_ge h (ρ := .large) (by simp) hs c j
  have := «public».1; have := «public».2
  constructor <;> linarith⟩
end Moulin.Acceptance
