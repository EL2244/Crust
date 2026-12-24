import Aggregate.Outer.Proof.Fields.Irreducible

namespace Refine.Aggregate.Math.Field

open Aggregate.Circuit (ev ev_zero ev_one ev_xor ev_shiftLeft ev_two_mul ev_two_mul_add_one)

def softM : ℕ := 0x1111111111111111

def negW (t : ℕ) : ℕ := (2 ^ 64 - t) % 2 ^ 64

def softW : ℕ := 0x11111111111111111111111111111111

def partN (w k : ℕ) : ℕ := w &&& softM <<< (k % 4)

def highN (a : ℕ) : ℕ := a &&& 0xfffffffffffffff0

def quarterN (a b r : ℕ) : ℕ :=
  ((partN (highN a) 0 * partN b r ^^^ partN (highN a) 2 * partN b (r + 2)) ^^^
    (partN (highN a) 1 * partN b (r + 3) ^^^ partN (highN a) 3 * partN b (r + 1))) &&& softW <<< r ^^^
  (a &&& 15) * partN b r

def softN (a b : ℕ) : ℕ := quarterN a b 0 ^^^ quarterN a b 1 ^^^ quarterN a b 2 ^^^ quarterN a b 3

def ones : ℕ → ℕ
  | 0 => 0
  | L + 1 => 1 + 16 * ones L

theorem and_ones_succ (n L : ℕ) : n &&& ones (L + 1) = n % 2 + 16 * (n / 16 &&& ones L) := by
  apply Nat.eq_of_testBit_eq
  intro p
  have h1 : ones (L + 1) = 2 ^ 4 * ones L + 1 := by rw [ones]; omega
  have h2 : n % 2 + 16 * (n / 16 &&& ones L) = 2 ^ 4 * (n / 2 ^ 4 &&& ones L) + n % 2 ^ 1 := by
    norm_num; omega
  rw [h1, h2, Nat.testBit_and, Nat.testBit_two_pow_mul_add _ (by norm_num),
    Nat.testBit_two_pow_mul_add _ (by omega)]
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

section Ring

variable {R : Type*} [CommRing R] [CharP R 2]

theorem ev_bit16 (x : R) (d n : ℕ) : ev x (d % 2 + 16 * n) = (d : R) + x ^ 4 * ev x n := by
  have h2 : (2 : R) = 0 := CharTwo.two_eq_zero
  have h8 : ev x (8 * n) = x ^ 3 * ev x n := by
    rw [← ev_shiftLeft, Nat.shiftLeft_eq]; congr 1; omega
  have hd : (d : R) = ((d % 2 : ℕ) : R) := by
    conv_lhs => rw [← Nat.mod_add_div d 2]
    push_cast
    rw [h2]; ring
  rw [hd]
  rcases Nat.mod_two_eq_zero_or_one d with h | h <;> rw [h]
  · rw [show 0 + 16 * n = 2 * (8 * n) by omega, ev_two_mul, h8]; push_cast; ring
  · rw [show 1 + 16 * n = 2 * (8 * n) + 1 by omega, ev_two_mul_add_one, h8]; push_cast; ring

inductive Rep (x : R) : ℕ → ℕ → R → Prop
  | zero (t : ℕ) : Rep x t 0 0
  | cons {t d n : ℕ} {v : R} : d ≤ t → Rep x t n v → Rep x t (d + 16 * n) ((d : R) + x ^ 4 * v)

omit [CharP R 2] in
theorem Rep.mono {x : R} {s t n : ℕ} {v : R} (h : Rep x s n v) (hst : s ≤ t) : Rep x t n v := by
  induction h with
  | zero => exact .zero t
  | cons hd _ ih => exact .cons (hd.trans hst) ih

omit [CharP R 2] in
theorem Rep.cast {x : R} {t n n' : ℕ} {v v' : R} (h : Rep x t n v) (hn : n = n') (hv : v = v') :
    Rep x t n' v' := hn ▸ hv ▸ h

omit [CharP R 2] in
theorem Rep.add {x : R} {s a : ℕ} {u : R} (h : Rep x s a u) :
    ∀ {t b : ℕ} {v : R}, Rep x t b v → Rep x (s + t) (a + b) (u + v) := by
  induction h with
  | zero => intro t b v hb; exact (hb.mono (by omega)).cast (by omega) (by ring)
  | cons hd ha ih =>
    intro t b v hb
    cases hb with
    | zero => exact ((Rep.cons hd ha).mono (by omega)).cast (by omega) (by ring)
    | cons he hb =>
      exact (Rep.cons (Nat.add_le_add hd he) (ih hb)).cast (by omega) (by push_cast; ring)

omit [CharP R 2] in
theorem Rep.shift {x : R} {t n : ℕ} {v : R} (h : Rep x t n v) : Rep x t (16 * n) (x ^ 4 * v) :=
  (Rep.cons (Nat.zero_le t) h).cast (by omega) (by simp)

theorem rep_and_ones (x : R) : ∀ L b : ℕ, Rep x 1 (b &&& ones L) (ev x (b &&& ones L))
  | 0, b => by simpa [ones] using Rep.zero 1
  | L + 1, b => by
    rw [and_ones_succ]
    refine (Rep.cons (d := b % 2) (by omega) (rep_and_ones x L (b / 16))).cast rfl ?_
    rw [← ev_bit16, Nat.mod_mod]

theorem rep_mul (x : R) {b : ℕ} {v : R} (hb : Rep x 1 b v) :
    ∀ L a : ℕ, Rep x L ((a &&& ones L) * b) (ev x (a &&& ones L) * v)
  | 0, a => by simpa [ones] using Rep.zero 0
  | L + 1, a => by
    have ih := (rep_mul x hb L (a / 16)).shift
    rw [and_ones_succ, ev_bit16]
    have h2 : (2 : R) = 0 := CharTwo.two_eq_zero
    have hd : (a : R) = ((a % 2 : ℕ) : R) := by
      conv_lhs => rw [← Nat.mod_add_div a 2]
      push_cast
      rw [h2]; ring
    rw [hd]
    rcases Nat.mod_two_eq_zero_or_one a with h | h <;> rw [h]
    · exact (ih.mono (by omega)).cast (by ring) (by push_cast; ring)
    · exact (ih.add hb).cast (by ring) (by push_cast; ring)

theorem Rep.ev_and {x : R} {t n : ℕ} {v : R} (h : Rep x t n v) (ht : t < 16) :
    ∀ L, n < 16 ^ L → ev x (n &&& ones L) = v := by
  induction h with
  | zero => intro L _; simp
  | @cons d n v hd _ ih =>
    intro L hL
    cases L with
    | zero =>
      have hd0 : d = 0 := by omega
      have hv := ih 0 (by omega)
      simp only [ones, Nat.and_zero, ev_zero] at hv ⊢
      rw [← hv, hd0]; simp
    | succ L =>
      rw [pow_succ] at hL
      rw [and_ones_succ, show (d + 16 * n) % 2 = d % 2 by omega,
        show (d + 16 * n) / 16 = n by omega, ev_bit16, ih L (by omega)]

theorem ev_kept (x : R) (a b i j s q : ℕ) (hq : q ≤ 2) (h : 4 + i + j = s + 4 * q) :
    ev x ((a &&& ones 15 <<< (4 + i)) * (b &&& ones 16 <<< j) &&& ones 32 <<< s) =
      ev x (a &&& ones 15 <<< (4 + i)) * ev x (b &&& ones 16 <<< j) := by
  rw [and_shift a, and_shift b]
  have hr := rep_mul x (rep_and_ones x 16 (b >>> j)) 15 (a >>> (4 + i))
  have hA : a >>> (4 + i) &&& ones 15 ≤ ones 15 := Nat.and_le_right
  have hB : b >>> j &&& ones 16 ≤ ones 16 := Nat.and_le_right
  generalize a >>> (4 + i) &&& ones 15 = A at hr hA ⊢
  generalize b >>> j &&& ones 16 = B at hr hB ⊢
  have hAB : A * B < 16 ^ 30 := (Nat.mul_le_mul hA hB).trans_lt (by decide)
  have hs : ∀ q, Rep x 15 (16 ^ q * (A * B)) (x ^ (4 * q) * (ev x A * ev x B)) := by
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
  rw [e, ← Nat.shiftLeft_and_distrib, ev_shiftLeft, (hs q).ev_and (by norm_num) 32 hN,
    ev_shiftLeft, ev_shiftLeft]
  have : x ^ (4 + i) * x ^ j = x ^ s * x ^ (4 * q) := by rw [← pow_add, h, pow_add]
  linear_combination (ev x A * ev x B) * (-this)

omit [CharP R 2] in
theorem ev_negW (x : R) {b : ℕ} (hb : b < 2 ^ 64) (a : ℕ) :
    ev x (negW (a &&& 1) &&& b) = ev x (a &&& 1) * ev x b := by
  rw [Nat.and_one_is_mod]
  rcases Nat.mod_two_eq_zero_or_one a with h | h <;> rw [h]
  · simp [negW]
  · rw [show negW 1 = 2 ^ 64 - 1 by decide, Nat.and_comm, Nat.and_two_pow_sub_one_eq_mod,
      Nat.mod_eq_of_lt hb]; simp

theorem ev_digit (x : R) {c : ℕ} (hc : c < 2 ^ 4) (n : ℕ) :
    ev x (c + 16 * n) = ev x c + x ^ 4 * ev x n := by
  have h : c + 16 * n = c ^^^ n <<< 4 := by
    apply Nat.eq_of_testBit_eq
    intro p
    rw [show c + 16 * n = 2 ^ 4 * n + c by omega, Nat.testBit_two_pow_mul_add _ hc, Nat.testBit_xor,
      Nat.testBit_shiftLeft]
    split_ifs with h
    · simp [show ¬ 4 ≤ p by omega]
    · have h0 : c.testBit p = false :=
        Nat.testBit_lt_two_pow (hc.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega)))
      simp [h0, show 4 ≤ p by omega]
  rw [h, ev_xor, ev_shiftLeft]

theorem ev_low (x : R) {c : ℕ} (hc : c < 2 ^ 4) :
    ∀ L b : ℕ, ev x (c * (b &&& ones L)) = ev x c * ev x (b &&& ones L)
  | 0, b => by simp [ones]
  | L + 1, b => by
    have ih := ev_low x hc L (b / 16)
    rw [and_ones_succ, mul_add, mul_left_comm]
    rcases Nat.mod_two_eq_zero_or_one b with h | h <;> rw [h]
    · rw [mul_zero, ev_digit x (by norm_num), ev_digit x (by norm_num), ih, ev_zero]; ring
    · rw [mul_one, ev_digit x hc, ev_digit x (by norm_num), ih, ev_one]; ring

theorem partN_eq (b k : ℕ) : partN b k = b &&& ones 16 <<< (k % 4) := rfl

theorem partN_highN (a : ℕ) {i : ℕ} (hi : i < 4) : partN (highN a) i = a &&& ones 15 <<< (4 + i) := by
  rw [partN, highN, Nat.and_assoc]; congr 1; interval_cases i <;> decide

theorem ev_part_part (x : R) (a b : ℕ) {i k r : ℕ} (hi : i < 4) (h : (i + k) % 4 = r) :
    ev x (partN (highN a) i * partN b k &&& softW <<< r) = ev x (partN (highN a) i) * ev x (partN b k) := by
  rw [partN_highN a hi, partN_eq]
  exact ev_kept x a b i (k % 4) r ((4 + i + k % 4 - r) / 4) (by omega) (by omega)

theorem ev_low_part (x : R) (a b k : ℕ) :
    ev x ((a &&& 15) * partN b k) = ev x (a &&& 15) * ev x (partN b k) := by
  have hc : a &&& 15 < 2 ^ 4 := Nat.and_le_right.trans_lt (by norm_num)
  have e : ∀ c n j : ℕ, c * n <<< j = (c * n) <<< j := fun c n j => by simp only [Nat.shiftLeft_eq, mul_assoc]
  rw [partN_eq, and_shift, e, ev_shiftLeft, ev_shiftLeft, ev_low x hc]
  ring

theorem ev_quarterN (x : R) (a b : ℕ) {r : ℕ} (hr : r < 4) :
    ev x (quarterN a b r) =
      ev x (partN (highN a) 0) * ev x (partN b r) + ev x (partN (highN a) 2) * ev x (partN b (r + 2)) +
      ev x (partN (highN a) 1) * ev x (partN b (r + 3)) + ev x (partN (highN a) 3) * ev x (partN b (r + 1)) +
      ev x (a &&& 15) * ev x (partN b r) := by
  simp only [quarterN, Nat.and_xor_distrib_right, ev_xor]
  rw [ev_part_part x a b (by omega) (by omega), ev_part_part x a b (by omega) (by omega),
    ev_part_part x a b (by omega) (by omega), ev_part_part x a b (by omega) (by omega), ev_low_part]
  ring

end Ring

theorem partN_le (w k : ℕ) : partN w k ≤ softM <<< 3 := by
  have hk : k % 4 < 4 := Nat.mod_lt _ (by norm_num)
  refine Nat.and_le_right.trans ?_
  generalize k % 4 = j at hk
  interval_cases j <;> decide

theorem part_part_lt (a i b k : ℕ) : partN a i * partN b k < 2 ^ 127 :=
  (Nat.mul_le_mul (partN_le a i) (partN_le b k)).trans_lt (by decide)

theorem low_part_lt (a b k : ℕ) : (a &&& 15) * partN b k < 2 ^ 127 :=
  (Nat.mul_le_mul Nat.and_le_right (partN_le b k)).trans_lt (by decide)

theorem part_part_mod (a i b k : ℕ) : partN a i * partN b k % 2 ^ 128 = partN a i * partN b k :=
  Nat.mod_eq_of_lt ((part_part_lt a i b k).trans (by norm_num))

theorem low_part_mod (a b k : ℕ) : (a &&& 15) * partN b k % 2 ^ 128 = (a &&& 15) * partN b k :=
  Nat.mod_eq_of_lt ((low_part_lt a b k).trans (by norm_num))

theorem softM_shl {j : ℕ} (hj : j < 4) : softM <<< j % 2 ^ 64 = softM <<< j := by
  interval_cases j <;> decide

theorem softW_shl {j : ℕ} (hj : j < 4) : softW <<< j % 2 ^ 128 = softW <<< j := by
  interval_cases j <;> decide

theorem quarterN_lt (a b r : ℕ) : quarterN a b r < 2 ^ 127 :=
  Nat.xor_lt_two_pow (Nat.and_le_left.trans_lt (Nat.xor_lt_two_pow
    (Nat.xor_lt_two_pow (part_part_lt ..) (part_part_lt ..))
    (Nat.xor_lt_two_pow (part_part_lt ..) (part_part_lt ..)))) (low_part_lt ..)

theorem ev_softN {R : Type*} [CommRing R] [CharP R 2] (x : R) {a b : ℕ} (ha : a < 2 ^ 64)
    (hb : b < 2 ^ 64) : ev x (softN a b) = ev x a * ev x b := by
  have sa : a = partN (highN a) 0 ^^^ partN (highN a) 1 ^^^ partN (highN a) 2 ^^^ partN (highN a) 3 ^^^
      (a &&& 15) := by
    simp only [partN, highN, Nat.and_assoc, ← Nat.and_xor_distrib_left]
    conv_lhs => rw [← Nat.mod_eq_of_lt ha, ← Nat.and_two_pow_sub_one_eq_mod]
    congr 1
  have sb : b = partN b 0 ^^^ partN b 1 ^^^ partN b 2 ^^^ partN b 3 := by
    simp only [partN, ← Nat.and_xor_distrib_left]
    conv_lhs => rw [← Nat.mod_eq_of_lt hb, ← Nat.and_two_pow_sub_one_eq_mod]
    congr 1
  have ea := congrArg (ev x) sa
  have eb := congrArg (ev x) sb
  simp only [ev_xor] at ea eb
  have round : ∀ k, partN b (k + 4) = partN b k := fun k => by rw [partN, partN, Nat.add_mod_right]
  simp only [softN, ev_xor]
  rw [ev_quarterN x a b (by norm_num), ev_quarterN x a b (by norm_num), ev_quarterN x a b (by norm_num),
    ev_quarterN x a b (by norm_num), ea, eb]
  simp only [Nat.reduceAdd, show partN b 4 = _ from round 0, show partN b 5 = _ from round 1,
    show partN b 6 = _ from round 2]
  ring

theorem softN_lt (a : ℕ) {b : ℕ} (_hb : b < 2 ^ 64) : softN a b < 2 ^ 127 :=
  Nat.xor_lt_two_pow (Nat.xor_lt_two_pow (Nat.xor_lt_two_pow (quarterN_lt ..) (quarterN_lt ..))
    (quarterN_lt ..)) (quarterN_lt ..)

end Refine.Aggregate.Math.Field
