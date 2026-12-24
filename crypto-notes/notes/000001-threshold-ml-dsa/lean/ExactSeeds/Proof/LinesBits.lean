import ExactSeeds.Statement.Lines
/-! # Digits of numbers, and ripples of adders -/
noncomputable section
namespace ExactSeeds.Proof
open Classical Finset Common ExactSeeds.Lines

theorem bit_cases (a : Bit) : a = 0 ∨ a = 1 := by revert a; decide
theorem val_le_one (a : Bit) : a.val ≤ 1 := by revert a; decide
theorem val_one_add (a : Bit) : (1 + a).val = 1 - a.val := by revert a; decide
theorem bit_add_self (a : Bit) : a + a = 0 := by revert a; decide
theorem bit_mul_self (a : Bit) : a * a = a := by revert a; decide
theorem bit_mul_eq_one (a b : Bit) : a * b = 1 ↔ a = 1 ∧ b = 1 := by revert a b; decide
theorem bit_ext {a b : Bit} (h : a = 1 ↔ b = 1) : a = b := by revert a b; decide
theorem val_eq_one (a : Bit) : a.val = 1 ↔ a = 1 := by revert a; decide
theorem val_eq_zero (a : Bit) : a.val = 0 ↔ a = 0 := by revert a; decide
theorem cast_val (a : Bit) : ((a.val : ℕ) : Bit) = a := ZMod.natCast_zmod_val a
theorem val_bit (x i : ℕ) : (bit x i).val = x / 2 ^ i % 2 := by unfold bit; rw [ZMod.val_natCast]
theorem bit_eq_iff {x i y j : ℕ} : bit x i = bit y j ↔ x / 2 ^ i % 2 = y / 2 ^ j % 2 := by
  rw [← val_bit, ← val_bit]; exact (ZMod.val_injective 2).eq_iff.symm
theorem bit_eq_one {x i : ℕ} : bit x i = 1 ↔ x / 2 ^ i % 2 = 1 := by rw [← val_bit, val_eq_one]
theorem bit_eq_zero {x i : ℕ} : bit x i = 0 ↔ x / 2 ^ i % 2 = 0 := by rw [← val_bit, val_eq_zero]
theorem bit_of_lt {x i : ℕ} (h : x < 2 ^ i) : bit x i = 0 := by rw [bit_eq_zero, Nat.div_eq_of_lt h]
theorem bit_of_lt' {x n i : ℕ} (h : x < 2 ^ n) (hi : n ≤ i) : bit x i = 0 :=
  bit_of_lt (h.trans_le (Nat.pow_le_pow_right two_pos hi))
@[simp] theorem bit_zero : bit 0 = 0 := by funext i; simp [bit]
theorem bit_div (x k i : ℕ) : bit (x / 2 ^ k) i = bit x (k + i) := by
  unfold bit; rw [Nat.div_div_eq_div_mul, ← pow_add]
theorem bit_eq_testBit (x i : ℕ) : bit x i = if x.testBit i then 1 else 0 := by
  apply bit_ext
  rw [bit_eq_one, Nat.testBit_eq_decide_div_mod_eq]
  by_cases h : x / 2 ^ i % 2 = 1 <;> simp [h]
theorem bit_mod (x n : ℕ) : bit (x % 2 ^ n) = below n (bit x) := by
  funext i
  unfold below
  simp only [bit_eq_testBit, Nat.testBit_mod_two_pow]
  by_cases h : i < n <;> simp [h]
theorem bit_mod_of_lt (x : ℕ) {n i : ℕ} (h : i < n) : bit (x % 2 ^ n) i = bit x i := by rw [bit_mod, below, if_pos h]
theorem bit_two_mul (x i : ℕ) : bit (2 * x) i = if i = 0 then 0 else bit x (i - 1) := by
  cases i with
  | zero => simp [bit_eq_zero]
  | succ i =>
    rw [if_neg (by omega), bit_eq_iff, pow_succ', ← Nat.div_div_eq_div_mul, Nat.mul_div_cancel_left _ two_pos]; rfl
theorem bit_xor (x y i : ℕ) : bit (x ^^^ y) i = bit x i + bit y i := by
  simp only [bit_eq_testBit, Nat.testBit_xor]
  cases x.testBit i <;> cases y.testBit i <;> decide

theorem num_succ (n : ℕ) (x : ℕ → Bit) : num (n + 1) x = num n x + (x n).val * 2 ^ n := sum_range_succ _ _
@[simp] theorem num_zero (x : ℕ → Bit) : num 0 x = 0 := rfl
theorem num_congr {n : ℕ} {x y : ℕ → Bit} (h : ∀ i < n, x i = y i) : num n x = num n y :=
  sum_congr rfl fun i hi => by rw [h i (mem_range.1 hi)]
theorem num_lt (n : ℕ) (x : ℕ → Bit) : num n x < 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have := Nat.mul_le_mul_right (2 ^ n) (val_le_one (x n))
    rw [num_succ, pow_succ]; omega
theorem num_bit (n x : ℕ) : num n (bit x) = x % 2 ^ n := by
  induction n with
  | zero => simp [Nat.mod_one]
  | succ n ih => rw [num_succ, ih, val_bit, Nat.mod_pow_succ, mul_comm]
theorem num_add (a b : ℕ) (x : ℕ → Bit) : num (a + b) x = num a x + 2 ^ a * num b fun i => x (a + i) := by
  unfold num
  rw [sum_range_add, mul_sum]
  congr 1
  exact sum_congr rfl fun i _ => by rw [pow_add]; ring
theorem bit_num (n : ℕ) (x : ℕ → Bit) : bit (num n x) = below n x := by
  funext i
  unfold below
  split_ifs with h
  · obtain ⟨k, rfl⟩ : ∃ k, n = i + (1 + k) := ⟨n - i - 1, by omega⟩
    apply ZMod.val_injective 2
    have h1 := val_le_one (x i)
    rw [val_bit, num_add, num_add 1, Nat.add_mul_div_left _ _ (Nat.two_pow_pos i), Nat.div_eq_of_lt (num_lt i x)]
    simp only [num_succ, num_zero, add_zero, pow_zero, pow_one]
    omega
  · exact bit_of_lt' (num_lt n x) (by omega)
theorem num_below (n : ℕ) (x : ℕ → Bit) : num n (below n x) = num n x := num_congr fun _ hi => if_pos hi
/-- The complement of `n` digits. -/
theorem num_compl (n : ℕ) (x : ℕ → Bit) : num n (fun i => 1 + x i) + num n x + 1 = 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [num_succ, num_succ, val_one_add, pow_succ]
    rcases bit_cases (x n) with h | h <;> rw [h] <;> simp [ZMod.val_one] <;> omega

theorem fullAdder : FullAdder := by unfold FullAdder; decide
theorem carry_congr {x y x' y' : ℕ → Bit} (c : Bit) {n : ℕ} (hx : ∀ i < n, x i = x' i) (hy : ∀ i < n, y i = y' i) :
    carry x y c n = carry x' y' c n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [carry, carry, hx n (by omega), hy n (by omega), ih (fun i hi => hx i (by omega)) fun i hi => hy i (by omega)]
theorem add_congr {x y x' y' : ℕ → Bit} (c : Bit) {n : ℕ} (hx : ∀ i < n, x i = x' i) (hy : ∀ i < n, y i = y' i)
    {i : ℕ} (hi : i < n) : add x y c i = add x' y' c i := by
  unfold add
  rw [hx i hi, hy i hi, carry_congr c (fun j hj => hx j (by omega)) fun j hj => hy j (by omega)]
theorem num_ripple (n : ℕ) (x y : ℕ → Bit) (c : Bit) :
    num n x + num n y + c.val = num n (add x y c) + 2 ^ n * (carry x y c n).val := by
  induction n with
  | zero => simp [carry]
  | succ n ih =>
    have h := fullAdder (x n) (y n) (carry x y c n)
    rw [num_succ, num_succ, num_succ, carry, add, pow_succ]
    zify at ih h ⊢
    linear_combination ih + 2 ^ n * h
/-- The digits of a ripple, as a number. -/
theorem num_add_eq (n : ℕ) (x y : ℕ → Bit) (c : Bit) : num n (add x y c) = (num n x + num n y + c.val) % 2 ^ n := by
  rw [num_ripple, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (num_lt _ _)]
/-- The carry of a ripple, as a number. -/
theorem val_carry (n : ℕ) (x y : ℕ → Bit) (c : Bit) : (carry x y c n).val = (num n x + num n y + c.val) / 2 ^ n := by
  rw [num_ripple, Nat.add_mul_div_left _ _ (Nat.two_pow_pos n), Nat.div_eq_of_lt (num_lt _ _), zero_add]
theorem add_eq_bit (x y : ℕ → Bit) (c : Bit) {n i : ℕ} (hi : i < n) :
    add x y c i = bit (num n x + num n y + c.val) i := by
  rw [← bit_mod_of_lt _ hi, ← num_add_eq, bit_num, below, if_pos hi]
theorem add_bit (x y : ℕ) (c : Bit) : add (bit x) (bit y) c = bit (x + y + c.val) := by
  funext i
  rw [add_eq_bit _ _ _ (Nat.lt_succ_self i), num_bit, num_bit, ← bit_mod_of_lt _ (Nat.lt_succ_self i),
    ← bit_mod_of_lt (x + y + c.val) (Nat.lt_succ_self i)]
  congr 1
  simp [Nat.add_mod]
theorem ripple : Ripple := ⟨add_bit, num_ripple⟩

theorem prod_eq_one {ι : Type} (s : Finset ι) (f : ι → Bit) : ∏ i ∈ s, f i = 1 ↔ ∀ i ∈ s, f i = 1 := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [prod_insert ha, bit_mul_eq_one, ih]; simp
theorem same_eq_one (a b : Bit) : 1 + a + b = 1 ↔ a = b := by revert a b; decide
theorem agree_eq_one (x : ℕ → Bit) (a b : ℕ) : agree x a b = 1 ↔ ∀ i, a ≤ i → i < b → x i = x (i + 1) := by
  simp only [agree, prod_eq_one, same_eq_one, mem_Ico, and_imp]
theorem agree_congr {x y : ℕ → Bit} {a b : ℕ} (h : ∀ i, a ≤ i → i ≤ b → x i = y i) : agree x a b = agree y a b :=
  prod_congr rfl fun i hi => by rw [mem_Ico] at hi; rw [h i hi.1 hi.2.le, h (i + 1) (by omega) hi.2]
/-- Digits `a` to `a + n` agree exactly if they form the number 0 or the number with all ones. -/
theorem agree_bit (x a n : ℕ) : agree (bit x) a (a + n) = 1 ↔
    x / 2 ^ a % 2 ^ (n + 1) = 0 ∨ x / 2 ^ a % 2 ^ (n + 1) + 1 = 2 ^ (n + 1) := by
  induction n with
  | zero => simp [agree]; omega
  | succ n ih =>
    have e : agree (bit x) a (a + (n + 1)) = agree (bit x) a (a + n) * (1 + bit x (a + n) + bit x (a + n + 1)) :=
      prod_Ico_succ_top (Nat.le_add_right a n) _
    rw [e, bit_mul_eq_one, ih, same_eq_one, add_assoc a n 1, ← bit_div, ← bit_div, bit_eq_iff]
    generalize x / 2 ^ a = y
    have h1 := Nat.mod_pow_succ (x := y) (b := 2) (k := n + 1)
    have h0 := Nat.mod_pow_succ (x := y) (b := 2) (k := n)
    have l0 := Nat.mod_lt y (Nat.two_pow_pos n)
    rw [h1, h0, pow_succ 2 (n + 1), pow_succ 2 n]
    have p0 := Nat.two_pow_pos n
    generalize 2 ^ n = P at *
    rcases Nat.mod_two_eq_zero_or_one (y / P) with a0 | a0 <;>
      rcases Nat.mod_two_eq_zero_or_one (y / (P * 2)) with a1 | a1 <;> rw [a0, a1] <;> omega
end ExactSeeds.Proof
