import Pingo.Masks.Statement.Piece
import Common.Tools.Mean
/-! # Fair bits: counts, numbers and linear forms -/
noncomputable section
namespace Pingo.Masks.Proof
open Common Finset Function Classical
open scoped ENNReal

theorem mean_fair (n : ℕ) (g : Stream → ℝ≥0∞) : mean (fair n) g = mean (unif (Fin n → Bool)) fun b => g (fill b) :=
  mean_map' ..

theorem fill_snoc {n : ℕ} (b : Fin n → Bool) (x : Bool) : fill (Fin.snoc b x : Fin (n + 1) → Bool) = update (fill b) n x := by
  funext i
  rcases lt_trichotomy i n with h | rfl | h
  · rw [update_of_ne h.ne, fill, fill, dif_pos h, dif_pos (h.trans n.lt_succ_self)]
    exact Fin.snoc_castSucc (α := fun _ => Bool) x b ⟨i, h⟩
  · rw [update_self, fill, dif_pos i.lt_succ_self]
    exact Fin.snoc_last (α := fun _ => Bool) x b
  · rw [update_of_ne h.ne', fill, fill, dif_neg (by omega), dif_neg (by omega)]

theorem mean_fair_zero (g : Stream → ℝ≥0∞) : mean (fair 0) g = g fun _ => false := by
  rw [mean_fair]
  simp only [show ∀ b : Fin 0 → Bool, fill b = fun _ => false from fun b => funext fun i => by simp [fill], mean_const]

theorem mean_fair_succ (n : ℕ) (g : Stream → ℝ≥0∞) :
    mean (fair (n + 1)) g = mean (fair n) fun s => 2⁻¹ * (g (update s n false) + g (update s n true)) := by
  rw [mean_fair, mean_fair, ← mean_unif_congr ((Equiv.prodComm _ _).trans (Fin.snocEquiv fun _ => Bool)), mean_unif_prod]
  refine congrArg _ (funext fun b => ?_)
  rw [mean_unif, ← fill_snoc, ← fill_snoc, Fintype.sum_bool, Fintype.card_bool, add_comm, mul_comm, div_eq_mul_inv]
  rfl

/-- The first `a` bits of `s`, then `t`. -/
def join (a : ℕ) (s t : Stream) : Stream := fun i => if i < a then s i else t (i - a)

theorem mean_fair_add (a b : ℕ) (g : Stream → ℝ≥0∞) :
    mean (fair (a + b)) g = mean (fair a) fun s => mean (fair b) fun t => g (join a s t) := by
  induction b generalizing g with
  | zero =>
    simp only [mean_fair_zero, add_zero, mean_fair a]
    refine congrArg _ (funext fun b => congrArg g (funext fun i => ?_))
    by_cases h : i < a <;> simp [join, fill, h]
  | succ b ih =>
    rw [← add_assoc, mean_fair_succ, ih]
    refine congrArg _ (funext fun s => ?_)
    rw [mean_fair_succ]
    have e (t : Stream) (x : Bool) : update (join a s t) (a + b) x = join a s (update t b x) := by
      funext i
      by_cases h : i = a + b
      · subst h; simp [join]
      · rw [update_of_ne h, join, join]
        split_ifs with h'
        · rfl
        · rw [update_of_ne (by omega)]
    simp only [e]

theorem ones_update (s : Stream) (n : ℕ) (x : Bool) : ones (update s n x) 0 (n + 1) = ones s 0 n + x.toNat := by
  rw [ones, sum_range_succ, zero_add, update_self, ones]
  exact congrArg (· + _) (sum_congr rfl fun i hi => by rw [update_of_ne (by simpa using (mem_range.1 hi).ne)])
theorem number_update (s : Stream) (n : ℕ) (x : Bool) :
    number (update s n x) 0 (n + 1) = number s 0 n + x.toNat * 2 ^ n := by
  rw [number, sum_range_succ, zero_add, update_self, number]
  exact congrArg (· + _) (sum_congr rfl fun i hi => by rw [update_of_ne (by simpa using (mem_range.1 hi).ne)])

theorem mean_ones (n : ℕ) (g : ℕ → ℝ≥0∞) :
    mean (fair n) (fun s => g (ones s 0 n)) = 2⁻¹ ^ n * ∑ j ∈ range (n + 1), n.choose j * g j := by
  induction n generalizing g with
  | zero => simp [mean_fair_zero, ones]
  | succ n ih =>
    rw [mean_fair_succ]
    simp only [ones_update, Bool.toNat_false, Bool.toNat_true, add_zero, mean_mul, mean_add]
    rw [ih g, ih fun j => g (j + 1), sum_choose_succ_mul (fun i _ => g i) n, pow_succ]
    ring
theorem mean_number (n : ℕ) (g : ℕ → ℝ≥0∞) :
    mean (fair n) (fun s => g (number s 0 n)) = 2⁻¹ ^ n * ∑ j ∈ range (2 ^ n), g j := by
  induction n generalizing g with
  | zero => simp [mean_fair_zero, number]
  | succ n ih =>
    rw [mean_fair_succ]
    simp only [number_update, Bool.toNat_false, Bool.toNat_true, zero_mul, one_mul, add_zero, mean_mul, mean_add]
    rw [ih g, ih fun j => g (j + 2 ^ n), pow_succ 2, mul_two, sum_range_add, pow_succ]
    simp only [add_comm (2 ^ n)]
    ring

theorem ones_le (s : Stream) (o n : ℕ) : ones s o n ≤ n := by
  simpa [ones] using sum_le_card_nsmul (range n) (fun i => (s (o + i)).toNat) 1 fun i _ => Bool.toNat_le _
theorem number_lt (s : Stream) (o n : ℕ) : number s o n < 2 ^ n := by
  induction n with
  | zero => simp [number]
  | succ n ih =>
    have := Nat.mul_le_mul_right (2 ^ n) (Bool.toNat_le (s (o + n)))
    rw [number, sum_range_succ, pow_succ]; unfold number at ih; omega

theorem range' : Range := by
  intro k st o
  have h1 : (ones st o 32 : ℤ) ≤ 32 := by exact_mod_cast ones_le st o 32
  have h2 : (number st (o + 32) k : ℤ) < 2 ^ k := by exact_mod_cast number_lt st _ k
  have h3 : (number st (o + 32 + k) k : ℤ) < 2 ^ k := by exact_mod_cast number_lt st _ k
  have h0 : (0 : ℤ) < 2 ^ k := by positivity
  have h4 : (0 : ℤ) ≤ ones st o 32 := Int.natCast_nonneg _
  have h5 : (0 : ℤ) ≤ number st (o + 32) k := Int.natCast_nonneg _
  have h6 : (0 : ℤ) ≤ number st (o + 32 + k) k := Int.natCast_nonneg _
  rw [read, abs_lt]
  generalize (ones st o 32 : ℤ) = β at *
  constructor <;> nlinarith

theorem ones_congr {s t : Stream} {o o' n : ℕ} (h : ∀ i < n, s (o + i) = t (o' + i)) : ones s o n = ones t o' n :=
  sum_congr rfl fun i hi => by rw [h i (mem_range.1 hi)]
theorem number_congr {s t : Stream} {o o' n : ℕ} (h : ∀ i < n, s (o + i) = t (o' + i)) : number s o n = number t o' n :=
  sum_congr rfl fun i hi => by rw [h i (mem_range.1 hi)]
/-- A piece reads the bits of its width alone. -/
theorem read_congr {s t : Stream} {k o o' : ℕ} (h : ∀ i < width k, s (o + i) = t (o' + i)) : read k s o = read k t o' := by
  unfold width at h
  rw [read, read, ones_congr (t := t) (o' := o') fun i hi => h i (by omega),
    number_congr (o := o + 32) (t := t) (o' := o' + 32) fun i hi => by
      simpa only [add_assoc] using h (32 + i) (by omega),
    number_congr (o := o + 32 + k) (t := t) (o' := o' + 32 + k) fun i hi => by
      simpa only [add_assoc] using h (32 + k + i) (by omega)]

theorem read_join (k : ℕ) (s t u : Stream) : read k (join 32 s (join k t u)) 0 =
    2 ^ k * (ones s 0 32 - 17) + number t 0 k + number u 0 k + 1 := by
  have e1 : ones (join 32 s (join k t u)) 0 32 = ones s 0 32 := by
    refine ones_congr (n := 32) fun i hi => ?_
    rw [join, if_pos (by omega)]
  have e2 : number (join 32 s (join k t u)) (0 + 32) k = number t 0 k := number_congr fun i hi => by
    rw [join, if_neg (by omega), join, if_pos (by omega), show 0 + 32 + i - 32 = 0 + i by omega]
  have e3 : number (join 32 s (join k t u)) (0 + 32 + k) k = number u 0 k := number_congr fun i hi => by
    rw [join, if_neg (by omega), join, if_neg (by omega), show 0 + 32 + k + i - 32 - k = 0 + i by omega]
  rw [read, e1, e2, e3]

theorem mean_piece (k : ℕ) (g : ℤ → ℝ≥0∞) : mean (piece k) g =
    2⁻¹ ^ 32 * ∑ β ∈ range 33, (32 : ℕ).choose β * (2⁻¹ ^ k * ∑ u ∈ range (2 ^ k), 2⁻¹ ^ k * ∑ u' ∈ range (2 ^ k),
      g (2 ^ k * (β - 17) + u + u' + 1)) := by
  rw [piece, mean_map', width, two_mul, mean_fair_add]
  refine .trans (congrArg _ (funext fun s => ?_)) (mean_ones 32 fun β => 2⁻¹ ^ k * ∑ u ∈ range (2 ^ k),
    2⁻¹ ^ k * ∑ u' ∈ range (2 ^ k), g (2 ^ k * (β - 17) + u + u' + 1))
  rw [mean_fair_add]
  refine .trans (congrArg _ (funext fun t => ?_)) (mean_number k fun u =>
    2⁻¹ ^ k * ∑ u' ∈ range (2 ^ k), g (2 ^ k * (ones s 0 32 - 17) + u + u' + 1))
  refine .trans (congrArg _ (funext fun u => ?_)) (mean_number k fun u' =>
    g (2 ^ k * (ones s 0 32 - 17) + number t 0 k + u' + 1))
  rw [read_join]

/-! ## Linear forms -/

/-- The form `∑ c_i (b_i - 1/2)` on the first `n` bits. -/
def lin (c : ℕ → ℝ) (n : ℕ) (s : Stream) : ℝ := ∑ i ∈ range n, c i * ((s i).toNat - 1 / 2)

theorem lin_update (c : ℕ → ℝ) (n : ℕ) (s : Stream) (x : Bool) :
    lin c (n + 1) (update s n x) = lin c n s + c n * (x.toNat - 1 / 2) := by
  rw [lin, sum_range_succ, update_self, lin]
  exact congrArg (· + _) (sum_congr rfl fun i hi => by rw [update_of_ne (mem_range.1 hi).ne])

theorem half_ofReal {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    2⁻¹ * (ENNReal.ofReal x + ENNReal.ofReal y) = .ofReal ((x + y) / 2) := by
  rw [← ENNReal.ofReal_add hx hy, ENNReal.ofReal_div_of_pos two_pos, ENNReal.ofReal_ofNat, mul_comm, div_eq_mul_inv]

theorem lin_mgf (c : ℕ → ℝ) (t : ℝ) (n : ℕ) : mean (fair n) (fun s => .ofReal (Real.exp (t * lin c n s))) ≤
    .ofReal (Real.exp (t ^ 2 * (∑ i ∈ range n, c i ^ 2) / 8)) := by
  induction n with
  | zero => simp [lin]
  | succ n ih =>
    rw [mean_fair_succ]
    calc _ ≤ mean (fair n) fun s => .ofReal (Real.exp (t * lin c n s)) * .ofReal (Real.exp (t ^ 2 * c n ^ 2 / 8)) := by
          refine mean_mono _ fun s _ => ?_
          rw [half_ofReal (Real.exp_pos _).le (Real.exp_pos _).le, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
          refine ENNReal.ofReal_le_ofReal ?_
          have h := Real.cosh_le_exp_half_sq (t * c n / 2)
          rw [Real.cosh_eq, show (t * c n / 2) ^ 2 / 2 = t ^ 2 * c n ^ 2 / 8 by ring] at h
          simp only [lin_update, Bool.toNat_false, Bool.toNat_true, mul_add, Real.exp_add]
          rw [show t * (c n * (((0 : ℕ) : ℝ) - 1 / 2)) = -(t * c n / 2) by push_cast; ring,
            show t * (c n * (((1 : ℕ) : ℝ) - 1 / 2)) = t * c n / 2 by push_cast; ring]
          nlinarith [Real.exp_pos (t * lin c n s)]
      _ ≤ _ := by
          rw [mean_mul_const, sum_range_succ, mul_add, add_div, Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le]
          gcongr

theorem lin_square (c : ℕ → ℝ) (n : ℕ) :
    mean (fair n) (fun s => .ofReal (lin c n s ^ 2)) = .ofReal ((∑ i ∈ range n, c i ^ 2) / 4) := by
  induction n with
  | zero => simp [lin]
  | succ n ih =>
    rw [mean_fair_succ, sum_range_succ, add_div, ENNReal.ofReal_add (by positivity) (by positivity), ← ih, ← mean_add_const]
    refine congrArg _ (funext fun s => ?_)
    rw [half_ofReal (sq_nonneg _) (sq_nonneg _), ← ENNReal.ofReal_add (sq_nonneg _) (by positivity)]
    simp only [lin_update, Bool.toNat_false, Bool.toNat_true]
    congr 1; push_cast; ring

/-- The weight of each bit of a piece. -/
def coef (k i : ℕ) : ℝ := if i < 32 then 2 ^ k else if i < 32 + k then 2 ^ (i - 32) else 2 ^ (i - 32 - k)

theorem sum_width (k : ℕ) (F : ℝ → ℕ → ℝ) : ∑ i ∈ range (width k), F (coef k i) i =
    ∑ i ∈ range 32, F (2 ^ k) i + ∑ i ∈ range k, F (2 ^ i) (32 + i) + ∑ i ∈ range k, F (2 ^ i) (32 + k + i) := by
  rw [width, two_mul, ← add_assoc, sum_range_add, sum_range_add]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (sum_congr rfl fun i hi => ?_) (sum_congr rfl fun i hi => ?_))
    (sum_congr rfl fun i _ => ?_)
  · rw [coef, if_pos (mem_range.1 hi)]
  · have := mem_range.1 hi
    rw [coef, if_neg (show ¬ 32 + i < 32 by omega), if_pos (show 32 + i < 32 + k by omega), Nat.add_sub_cancel_left]
  · rw [coef, if_neg (show ¬ 32 + k + i < 32 by omega), if_neg (show ¬ 32 + k + i < 32 + k by omega),
      show 32 + k + i - 32 - k = i by omega]

theorem geom_two (k : ℕ) : ∑ i ∈ range k, (2 : ℝ) ^ i = 2 ^ k - 1 := by
  induction k with
  | zero => simp
  | succ k ih => rw [sum_range_succ, ih]; ring
theorem geom_four (k : ℕ) : ∑ i ∈ range k, ((2 : ℝ) ^ i) ^ 2 = (4 ^ k - 1) / 3 := by
  induction k with
  | zero => simp
  | succ k ih => rw [sum_range_succ, ih, ← pow_mul, mul_comm k, pow_mul]; ring

theorem read_lin (k : ℕ) (s : Stream) : (read k s 0 : ℝ) = lin (coef k) (width k) s := by
  rw [lin, sum_width k fun c i => c * ((s i).toNat - 1 / 2)]
  simp only [mul_sub, sum_sub_distrib, ← sum_mul, geom_two, read, ones, number, zero_add, sum_const, card_range]
  push_cast
  rw [mul_sum]
  simp only [mul_comm ((2 : ℝ) ^ _), nsmul_eq_mul]
  push_cast
  ring

theorem sum_coef (k : ℕ) : ∑ i ∈ range (width k), coef k i ^ 2 = (98 * 4 ^ k - 2) / 3 := by
  rw [sum_width k fun c _ => c ^ 2, geom_four, sum_const, card_range, ← pow_mul, mul_comm k, pow_mul]
  simp; ring

theorem piece_neg (k : ℕ) (s : ℤ) : piece k (-s) = piece k s := by
  let e : (Fin (width k) → Bool) ≃ (Fin (width k) → Bool) := Involutive.toPerm (fun b i => !b i) fun b => by simp
  rw [← mean_ind_eq, ← mean_ind_eq, piece, mean_map', mean_map', mean_fair, mean_fair, ← mean_unif_equiv e]
  refine congrArg _ (funext fun b => ind_congr ?_)
  have : (read k (fill (e b)) 0 : ℝ) = -read k (fill b) 0 := by
    rw [read_lin, read_lin, lin, lin, ← sum_neg_distrib]
    refine sum_congr rfl fun i hi => ?_
    simp only [fill, dif_pos (mem_range.1 hi), show ∀ j, e b j = !b j from fun _ => rfl]
    cases b ⟨i, _⟩ <;> simp only [Bool.not_false, Bool.not_true, Bool.toNat_true, Bool.toNat_false] <;> push_cast <;> ring
  rw [show read k (fill (e b)) 0 = -read k (fill b) 0 by exact_mod_cast this, neg_inj]

theorem piece_mgf (k : ℕ) (t : ℝ) : mean (piece k) (fun s => .ofReal (Real.exp (t * s))) ≤
    .ofReal (Real.exp (t ^ 2 * (49 * 4 ^ k / 6) / 2)) := by
  rw [piece, mean_map']
  simp only [read_lin]
  refine (lin_mgf ..).trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_))
  rw [sum_coef]; nlinarith [sq_nonneg t]

theorem deviation : Deviation := fun k => ⟨piece_neg k, by
  rw [piece, mean_map']
  simp only [read_lin]
  rw [lin_square, sum_coef]; congr 1; ring, piece_mgf k⟩

end Pingo.Masks.Proof
