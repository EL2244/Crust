import Refine.SeedEngine.Proof.Digits
/-! # Products of polynomials over GF(2) from integer products with gaps -/
noncomputable section
namespace Refine.SeedEngine.Proof.Gaps
open Finset

/-- The bits 0, 4, ..., 4 (L - 1). -/
def ones : ℕ → ℕ
  | 0 => 0
  | L + 1 => 1 + 16 * ones L

theorem and_ones_succ (n L : ℕ) : n &&& ones (L + 1) = n % 2 + 2 ^ 4 * (n / 16 &&& ones L) := by
  apply Nat.eq_of_testBit_eq
  intro p
  have h1 : ones (L + 1) = 2 ^ 4 * ones L + 1 := by rw [ones]; omega
  have h2 : n % 2 + 2 ^ 4 * (n / 16 &&& ones L) = 2 ^ 4 * (n / 2 ^ 4 &&& ones L) + n % 2 ^ 1 := by
    norm_num; omega
  rw [h1, h2, Nat.testBit_and, Nat.testBit_two_pow_mul_add _ (by norm_num), Nat.testBit_two_pow_mul_add _ (by omega)]
  split_ifs with h
  · rw [Nat.testBit_mod_two_pow]
    interval_cases p <;> simp [Nat.testBit]
  · rw [Nat.testBit_and, Nat.testBit_div_two_pow, show p - 4 + 4 = p by omega]

theorem and_shift (a c k : ℕ) : a &&& c <<< k = (a >>> k &&& c) <<< k := by
  apply Nat.eq_of_testBit_eq
  intro p
  simp only [Nat.testBit_and, Nat.testBit_shiftLeft, Nat.testBit_shiftRight]
  by_cases h : p ≥ k
  · simp [h, show k + (p - k) = p by omega]
  · simp [h]

theorem or_eq_xor {a b : ℕ} (h : a &&& b = 0) : a ||| b = a ^^^ b := by
  apply Nat.eq_of_testBit_eq
  intro p
  have := congrArg (·.testBit p) h
  simp only [Nat.testBit_and, Nat.zero_testBit] at this
  rw [Nat.testBit_or, Nat.testBit_xor]
  revert this
  cases a.testBit p <;> cases b.testBit p <;> simp

variable {R : Type} [CommRing R]

theorem digits_shl (x : R) (a k : ℕ) : digits x (a <<< k) = x ^ k * digits x a := by
  rw [Nat.shiftLeft_eq, digits_shift, mul_comm]
theorem digits_split (x : R) (n k : ℕ) : digits x n = digits x (n % 2 ^ k) + x ^ k * digits x (n >>> k) := by
  rw [← digits_add x (Nat.mod_lt _ (Nat.two_pow_pos k)), Nat.shiftRight_eq_div_pow, Nat.mod_add_div]
theorem digits_mod_two [CharP R 2] (x : R) (d : ℕ) : digits x (d % 2) = d := by
  rw [← CharP.cast_eq_mod R 2 d |>.symm]
  rcases Nat.mod_two_eq_zero_or_one d with h | h <;> simp [h]
theorem digits_bit16 [CharP R 2] (x : R) (d n : ℕ) : digits x (d % 2 + 2 ^ 4 * n) = (d : R) + x ^ 4 * digits x n := by
  rw [digits_add x (by omega), digits_mod_two]

/-- n is a sum of digits up to t in base 16, and v is the same sum with x^4 for 16. -/
inductive Rep (x : R) : ℕ → ℕ → R → Prop
  | zero (t : ℕ) : Rep x t 0 0
  | cons {t d n : ℕ} {v : R} : d ≤ t → Rep x t n v → Rep x t (d + 16 * n) ((d : R) + x ^ 4 * v)

theorem Rep.mono {x : R} {s t n : ℕ} {v : R} (h : Rep x s n v) (hst : s ≤ t) : Rep x t n v := by
  induction h with
  | zero => exact .zero t
  | cons hd _ ih => exact .cons (hd.trans hst) ih
theorem Rep.cast {x : R} {t n n' : ℕ} {v v' : R} (h : Rep x t n v) (hn : n = n') (hv : v = v') : Rep x t n' v' := hn ▸ hv ▸ h
theorem Rep.add {x : R} {s a : ℕ} {u : R} (h : Rep x s a u) :
    ∀ {t b : ℕ} {v : R}, Rep x t b v → Rep x (s + t) (a + b) (u + v) := by
  induction h with
  | zero => intro t b v hb; exact (hb.mono (by omega)).cast (by omega) (by ring)
  | cons hd ha ih =>
    intro t b v hb
    cases hb with
    | zero => exact ((Rep.cons hd ha).mono (by omega)).cast (by omega) (by ring)
    | cons he hb => exact (Rep.cons (Nat.add_le_add hd he) (ih hb)).cast (by omega) (by push_cast; ring)
theorem Rep.shift {x : R} {t n : ℕ} {v : R} (h : Rep x t n v) : Rep x t (16 * n) (x ^ 4 * v) :=
  (Rep.cons (Nat.zero_le t) h).cast (by omega) (by simp)

variable [CharP R 2]

theorem rep_and_ones (x : R) : ∀ L b : ℕ, Rep x 1 (b &&& ones L) (digits x (b &&& ones L))
  | 0, b => by simpa [ones] using Rep.zero 1
  | L + 1, b => by
    rw [and_ones_succ]
    refine (Rep.cons (d := b % 2) (by omega) (rep_and_ones x L (b / 16))).cast rfl ?_
    rw [← digits_bit16, Nat.mod_mod]
theorem rep_mul (x : R) {b : ℕ} {v : R} (hb : Rep x 1 b v) :
    ∀ L a : ℕ, Rep x L ((a &&& ones L) * b) (digits x (a &&& ones L) * v)
  | 0, a => by simpa [ones] using Rep.zero 0
  | L + 1, a => by
    have ih := (rep_mul x hb L (a / 16)).shift
    rw [and_ones_succ, digits_bit16, CharP.cast_eq_mod R 2 a]
    rcases Nat.mod_two_eq_zero_or_one a with h | h <;> rw [h]
    · exact (ih.mono (by omega)).cast (by ring) (by push_cast; ring)
    · exact (ih.add hb).cast (by ring) (by push_cast; ring)
theorem Rep.digits_and {x : R} {t n : ℕ} {v : R} (h : Rep x t n v) (ht : t < 16) :
    ∀ L, n < 16 ^ L → digits x (n &&& ones L) = v := by
  induction h with
  | zero => intro L _; simp
  | @cons d n v hd _ ih =>
    intro L hL
    cases L with
    | zero =>
      have hd0 : d = 0 := by omega
      have hv := ih 0 (by omega)
      simp only [ones, Nat.and_zero, digits_zero] at hv ⊢
      rw [← hv, hd0]; simp
    | succ L =>
      rw [pow_succ] at hL
      rw [and_ones_succ, show (d + 16 * n) % 2 = d % 2 by omega, show (d + 16 * n) / 16 = n by omega, digits_bit16, ih L (by omega)]

/-- With at most fifteen terms in a column, no carry reaches the next place of the same class. -/
theorem digits_kept (x : R) (a b i j s q : ℕ) (hq : q ≤ 2) (h : 4 + i + j = s + 4 * q) :
    digits x ((a &&& ones 15 <<< (4 + i)) * (b &&& ones 16 <<< j) &&& ones 32 <<< s) =
      digits x (a &&& ones 15 <<< (4 + i)) * digits x (b &&& ones 16 <<< j) := by
  rw [and_shift a, and_shift b]
  have hr := rep_mul x (rep_and_ones x 16 (b >>> j)) 15 (a >>> (4 + i))
  have hA : a >>> (4 + i) &&& ones 15 ≤ ones 15 := Nat.and_le_right
  have hB : b >>> j &&& ones 16 ≤ ones 16 := Nat.and_le_right
  generalize a >>> (4 + i) &&& ones 15 = A at hr hA ⊢
  generalize b >>> j &&& ones 16 = B at hr hB ⊢
  have hAB : A * B < 16 ^ 30 := (Nat.mul_le_mul hA hB).trans_lt (by decide)
  have hs : ∀ q, Rep x 15 (16 ^ q * (A * B)) (x ^ (4 * q) * (digits x A * digits x B)) := by
    intro q
    induction q with
    | zero => exact hr.cast (by ring) (by ring)
    | succ q ih => exact ih.shift.cast (by ring) (by ring)
  have hN : 16 ^ q * (A * B) < 16 ^ 32 := by
    have : 16 ^ q ≤ 16 ^ 2 := Nat.pow_le_pow_right (by norm_num) hq
    calc 16 ^ q * (A * B) ≤ 16 ^ 2 * (A * B) := Nat.mul_le_mul_right _ this
      _ < 16 ^ 32 := by omega
  have e : A <<< (4 + i) * B <<< j = (16 ^ q * (A * B)) <<< s := by
    simp only [Nat.shiftLeft_eq]
    have : 2 ^ (4 + i) * 2 ^ j = 2 ^ s * 16 ^ q := by
      rw [← pow_add, h, pow_add, pow_mul]; norm_num
    calc A * 2 ^ (4 + i) * (B * 2 ^ j) = A * B * (2 ^ (4 + i) * 2 ^ j) := by ring
      _ = _ := by rw [this]; ring
  rw [e, ← Nat.shiftLeft_and_distrib, digits_shl, (hs q).digits_and (by norm_num) 32 hN, digits_shl, digits_shl]
  have : x ^ (4 + i) * x ^ j = x ^ s * x ^ (4 * q) := by rw [← pow_add, h, pow_add]
  linear_combination (digits x A * digits x B) * (-this)

omit [CharP R 2] in
/-- Four bits times a word with gaps of three bits has one term in a column. -/
theorem digits_low (x : R) {c : ℕ} (hc : c < 16) : ∀ L b : ℕ, digits x (c * (b &&& ones L)) = digits x c * digits x (b &&& ones L)
  | 0, b => by simp [ones]
  | L + 1, b => by
    have h2 := Nat.mod_two_eq_zero_or_one b
    rw [and_ones_succ, mul_add, mul_left_comm, digits_add x (by rcases h2 with h | h <;> rw [h] <;> omega), digits_low x hc L,
      digits_add x (by omega)]
    rcases h2 with h | h <;> rw [h] <;> simp <;> ring

/-- The mask of class i in a word, and the parts of the two factors. -/
def mask (i : ℕ) : ℕ := 0x1111111111111111 <<< i % 2 ^ 64
def partX (a i : ℕ) : ℕ := a &&& mask i &&& 0xfffffffffffffff0
def partY (b j : ℕ) : ℕ := b &&& mask j

theorem partX_eq (a : ℕ) {i : ℕ} (hi : i < 4) : partX a i = a &&& ones 15 <<< (4 + i) := by
  rw [partX, Nat.and_assoc]; congr 1; interval_cases i <;> decide
theorem partY_eq (b : ℕ) {j : ℕ} (hj : j < 4) : partY b j = b &&& ones 16 <<< j := by
  rw [partY]; congr 1; interval_cases j <;> decide
theorem mask_lt (i : ℕ) : mask i < 2 ^ 64 := Nat.mod_lt _ (by norm_num)
theorem partX_lt (a i : ℕ) : partX a i < 2 ^ 64 := Nat.and_le_right.trans_lt (by norm_num)
theorem partY_lt (b j : ℕ) : partY b j < 2 ^ 64 := Nat.and_le_right.trans_lt (mask_lt j)
theorem mask_apart {r s : ℕ} (h : r < s) (hs : s < 4) : mask r &&& mask s = 0 := by
  interval_cases s <;> interval_cases r <;> decide

theorem kept (x : R) (a b : ℕ) {r i : ℕ} (hr : r < 4) (hi : i < 4) :
    digits x (partX a i * partY b ((r + 4 - i) % 4) &&& ones 32 <<< r) = digits x (partX a i) * digits x (partY b ((r + 4 - i) % 4)) := by
  rw [partX_eq a hi, partY_eq b (Nat.mod_lt _ (by norm_num))]
  exact digits_kept x a b i _ r ((4 + i + (r + 4 - i) % 4 - r) / 4) (by omega) (by omega)
omit [CharP R 2] in
theorem low (x : R) (a b : ℕ) {j : ℕ} (hj : j < 4) :
    digits x ((a &&& 15) * partY b j) = digits x (a &&& 15) * digits x (partY b j) := by
  rw [partY_eq b hj, and_shift, Nat.shiftLeft_eq, ← mul_assoc, digits_shift, digits_shift,
    digits_low x (Nat.and_le_right.trans_lt (by norm_num)), mul_assoc]
omit [CharP R 2] in
/-- The class r of a sum, in two words. -/
theorem halves (x : R) (n : ℕ) {r : ℕ} (hr : r < 4) :
    digits x (n % 2 ^ 64 &&& mask r) + x ^ 64 * digits x (n >>> 64 % 2 ^ 64 &&& mask r) = digits x (n &&& ones 32 <<< r) := by
  have e1 : ones 32 <<< r % 2 ^ 64 = mask r := by interval_cases r <;> decide
  have e2 : ones 32 <<< r >>> 64 = mask r := by interval_cases r <;> decide
  rw [digits_split x (n &&& ones 32 <<< r) 64, Nat.and_mod_two_pow, Nat.shiftRight_and_distrib, e1, e2]
  congr 3
  conv_lhs => rw [← Nat.mod_eq_of_lt (mask_lt r), ← Nat.and_mod_two_pow]
  exact Nat.mod_eq_of_lt (Nat.and_le_right.trans_lt (mask_lt r))
theorem all_parts (x : R) {a b : ℕ} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    ∑ r ∈ range 4, ∑ i ∈ range 4, digits x (partX a i) * digits x (partY b ((r + 4 - i) % 4)) +
      ∑ j ∈ range 4, digits x (a &&& 15) * digits x (partY b j) = digits x a * digits x b := by
  have sa : a = partX a 0 ^^^ partX a 1 ^^^ partX a 2 ^^^ partX a 3 ^^^ (a &&& 15) := by
    simp only [partX, Nat.and_assoc, ← Nat.and_xor_distrib_left]
    conv_lhs => rw [← Nat.mod_eq_of_lt ha, ← Nat.and_two_pow_sub_one_eq_mod]
    congr 1
  have sb : b = partY b 0 ^^^ partY b 1 ^^^ partY b 2 ^^^ partY b 3 := by
    simp only [partY, ← Nat.and_xor_distrib_left]
    conv_lhs => rw [← Nat.mod_eq_of_lt hb, ← Nat.and_two_pow_sub_one_eq_mod]
    congr 1
  have ea := congrArg (digits x) sa
  have eb := congrArg (digits x) sb
  simp only [digits_xor] at ea eb
  simp only [sum_range_succ, sum_range_zero, Nat.reduceAdd, Nat.reduceSub, Nat.reduceMod]
  rw [ea, eb]
  ring

omit [CharP R 2] in
/-- A shift of a word and the bits that it pushes out. -/
theorem shl_shr (x : R) (w : ℕ) {k : ℕ} (hk : k ≤ 64) :
    digits x (w <<< k % 2 ^ 64) + x ^ 64 * digits x (w >>> (64 - k)) = x ^ k * digits x w := by
  rw [← digits_shl x w k, digits_split x (w <<< k) 64]
  congr 3
  conv_rhs => rw [show 64 = k + (64 - k) by omega, Nat.shiftRight_add, Nat.shiftLeft_shiftRight]

/-- After the step with shift k, blocks of k bits of the input alternate with k zeros. -/
def Spread (k : ℕ) (f : ℕ → Bool) (y : ℕ) : Prop :=
  ∀ p < 64, y.testBit p = (decide (p % (2 * k) < k) && f (p / (2 * k) * k + p % (2 * k)))
theorem Spread.step {k : ℕ} (hk : k = 16 ∨ k = 8 ∨ k = 4 ∨ k = 2 ∨ k = 1) {f : ℕ → Bool} {y m : ℕ} (hy : Spread (2 * k) f y)
    (hm : ∀ p < 64, m.testBit p = decide (p % (2 * k) < k)) : Spread k f ((y ||| y <<< k % 2 ^ 64) &&& m) := by
  intro p hp
  rw [Nat.testBit_and, Nat.testBit_or, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft, hm p hp, hy p hp, hy (p - k) (by omega)]
  by_cases h1 : p % (2 * k) < k
  · by_cases h2 : p % (2 * (2 * k)) < 2 * k
    · have e : p / (2 * (2 * k)) * (2 * k) + p % (2 * (2 * k)) = p / (2 * k) * k + p % (2 * k) := by
        rcases hk with rfl | rfl | rfl | rfl | rfl <;> omega
      have n : ¬ (k ≤ p ∧ (p - k) % (2 * (2 * k)) < 2 * k) := by
        rcases hk with rfl | rfl | rfl | rfl | rfl <;> omega
      by_cases h3 : k ≤ p
      · simp [h1, h2, e, show ¬ (p - k) % (2 * (2 * k)) < 2 * k from fun h => n ⟨h3, h⟩]
      · simp [h1, h2, e, h3]
    · have e : (p - k) / (2 * (2 * k)) * (2 * k) + (p - k) % (2 * (2 * k)) = p / (2 * k) * k + p % (2 * k) ∧
          k ≤ p ∧ (p - k) % (2 * (2 * k)) < 2 * k := by
        rcases hk with rfl | rfl | rfl | rfl | rfl <;> omega
      simp [h1, h2, e, hp]
  · simp [h1]
theorem Spread.start (n : ℕ) : Spread (2 * 16) n.testBit (n &&& 4294967295) := by
  intro p hp
  rw [show 4294967295 = 2 ^ 32 - 1 by norm_num, Nat.and_two_pow_sub_one_eq_mod, Nat.testBit_mod_two_pow,
    Nat.mod_eq_of_lt (show p < 2 * (2 * 16) by omega), Nat.div_eq_of_lt (show p < 2 * (2 * 16) by omega)]
  simp
theorem Spread.square (x : R) {n y : ℕ} (hy : y < 2 ^ 64) (h : Spread 1 n.testBit y) : digits x y = digits x (n % 2 ^ 32) ^ 2 := by
  rw [digits_eq x hy, digits_eq x (Nat.mod_lt n (Nat.two_pow_pos 32))]
  have key : ∀ k ≤ 32, ∑ p ∈ range (2 * k), ((y.testBit p).toNat : R) * x ^ p =
      (∑ j ∈ range k, (((n % 2 ^ 32).testBit j).toNat : R) * x ^ j) ^ 2 := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      rw [mul_add, mul_one, sum_range_succ, sum_range_succ, sum_range_succ, ih (by omega), CharTwo.add_sq, h _ (by omega), h _ (by omega),
        Nat.testBit_mod_two_pow, show 2 * k / (2 * 1) * 1 + 2 * k % (2 * 1) = k by omega]
      have e1 : 2 * k % (2 * 1) < 1 := by omega
      have e2 : ¬ (2 * k + 1) % (2 * 1) < 1 := by omega
      have e3 : k < 32 := by omega
      simp only [e1, e2, e3, decide_true, decide_false, Bool.true_and, Bool.false_and]
      cases n.testBit k <;> simp; ring
  exact key 32 le_rfl

end Refine.SeedEngine.Proof.Gaps
