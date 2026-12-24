import Aggregate.Registered.Statement.Rounds
/-! # The values of a polynomial on a coset of 8,192 points, by a fold and 13 layers -/
namespace Refine.Flat203.Coset
open Finset
open Aggregate.Registered (turned)
variable {R : Type} [CommRing R] {pt a V col : ℕ → R} {b : ℕ}

/-- In each block of 2^(b+1) points, the powers 2^b are those of the first point, with a minus sign in the upper half. -/
def Splits (pt : ℕ → R) : Prop := ∀ b < 13, ∀ y < 8192,
  pt y ^ 2 ^ b = (if y % 2 ^ (b + 1) < 2 ^ b then 1 else -1) * pt (y / 2 ^ (b + 1) * 2 ^ (b + 1)) ^ 2 ^ b
/-- One layer, with the factor s j in block j. -/
def layer (b : ℕ) (s a : ℕ → R) (i : ℕ) : R :=
  if i % 2 ^ (b + 1) < 2 ^ b then a i + a (i + 2 ^ b) * s (i / 2 ^ (b + 1)) else a (i - 2 ^ b) - a i * s (i / 2 ^ (b + 1))
/-- Each block of 2^c entries holds a polynomial that takes the values V at the points of the block. -/
def Evals (pt : ℕ → R) (c : ℕ) (a V : ℕ → R) : Prop :=
  ∀ y < 8192, ∑ r ∈ range (2 ^ c), a (y / 2 ^ c * 2 ^ c + r) * pt y ^ r = V y

theorem places (hb : b < 13) (y r : ℕ) (hr : r < 2 ^ b) :
    ((y / 2 ^ b * 2 ^ b + r) % 2 ^ (b + 1) < 2 ^ b ↔ y % 2 ^ (b + 1) < 2 ^ b) ∧
      (y / 2 ^ b * 2 ^ b + r) / 2 ^ (b + 1) = y / 2 ^ (b + 1) ∧
      y / 2 ^ b * 2 ^ b = y / 2 ^ (b + 1) * 2 ^ (b + 1) + if y % 2 ^ (b + 1) < 2 ^ b then 0 else 2 ^ b := by
  interval_cases b <;> norm_num at hr ⊢ <;> refine ⟨by omega, by omega, ?_⟩ <;> split <;> omega

theorem Evals.layer (h : Splits pt) (hb : b < 13) (e : Evals pt (b + 1) a V) :
    Evals pt b (layer b (fun j => pt (j * 2 ^ (b + 1)) ^ 2 ^ b) a) V := fun y hy => by
  rw [← e y hy, show 2 ^ (b + 1) = 2 ^ b + 2 ^ b by ring, sum_range_add, ← sum_add_distrib, ← show 2 ^ (b + 1) = 2 ^ b + 2 ^ b by ring]
  refine sum_congr rfl fun r hr => ?_
  obtain ⟨p1, p2, p3⟩ := places hb y r (mem_range.1 hr)
  have s := h b hb y hy
  rw [Coset.layer, p2, pow_add (pt y), s]
  by_cases c : y % 2 ^ (b + 1) < 2 ^ b
  · rw [if_pos (p1.2 c), if_pos c, p3, if_pos c, add_zero, add_assoc _ r, add_comm r]
    ring
  · rw [if_neg fun x => c (p1.1 x), if_neg c, p3, if_neg c, add_right_comm, Nat.add_sub_cancel, add_assoc _ r, add_comm r]
    ring
/-- One block of a layer: the entries from f on, m with m more. -/
def block (f m k : ℕ) (z : R) (a : ℕ → R) (i : ℕ) : R :=
  if f ≤ i ∧ i < k then a i + a (i + m) * z else if f + m ≤ i ∧ i < k + m then a (i - m) - a i * z else a i
theorem layer_step (s : ℕ → R) (j i : ℕ) :
    block (j * 2 ^ (b + 1)) (2 ^ b) (j * 2 ^ (b + 1) + 2 ^ b) (s j) (fun i => if i < j * 2 ^ (b + 1) then layer b s a i else a i) i =
      if i < (j + 1) * 2 ^ (b + 1) then layer b s a i else a i := by
  have e : 2 ^ (b + 1) = 2 ^ b + 2 ^ b := by ring
  have at' (h : j * 2 ^ (b + 1) ≤ i) (h' : i < (j + 1) * 2 ^ (b + 1)) :
      i / 2 ^ (b + 1) = j ∧ i % 2 ^ (b + 1) = i - j * 2 ^ (b + 1) :=
    have := Nat.div_eq_of_lt_le h h'
    ⟨this, by rw [Nat.mod_def, this, mul_comm]⟩
  have l (h : j * 2 ^ (b + 1) ≤ i) (h' : i < (j + 1) * 2 ^ (b + 1)) : layer b s a i =
      if i - j * 2 ^ (b + 1) < 2 ^ b then a i + a (i + 2 ^ b) * s j else a (i - 2 ^ b) - a i * s j := by
    rw [layer, (at' h h').1, (at' h h').2]
  rw [add_one_mul] at l ⊢
  simp only [block]
  rw [e] at l ⊢
  generalize j * (2 ^ b + 2 ^ b) = f at l ⊢
  generalize layer b s a = L at l ⊢
  generalize 2 ^ b = m at l ⊢
  clear at' e
  by_cases c : f ≤ i ∧ i < f + (m + m)
  · rw [l c.1 c.2]
    split_ifs <;> first | rfl | omega
  · split_ifs <;> first | rfl | omega
theorem Evals.zero (e : Evals pt 0 a V) {y : ℕ} (hy : y < 8192) : a y = V y := by simpa using e y hy
theorem Evals.congr {c : ℕ} {a' : ℕ → R} (hc : c ≤ 13) (e : Evals pt c a V) (h : ∀ i < 8192, a' i = a i) : Evals pt c a' V :=
  fun y hy => (sum_congr rfl fun r hr => by
    rw [h]
    have := mem_range.1 hr
    interval_cases c <;> norm_num at this ⊢ <;> omega).trans (e y hy)

/-- The sum of the last j runs of 8,192 coefficients, out of n, by powers of x. -/
def folded (col : ℕ → R) (x : R) (n j r : ℕ) : R := ∑ i ∈ range j, col (8192 * (n - j + i) + r) * x ^ i
theorem folded_succ (x : R) {n j : ℕ} (h : j < n) (r : ℕ) :
    folded col x n (j + 1) r = folded col x n j r * x + col (8192 * (n - 1 - j) + r) := by
  rw [folded, sum_range_succ', folded, sum_mul, pow_zero, mul_one, show n - (j + 1) + 0 = n - 1 - j by omega]
  refine congrArg (· + _) (sum_congr rfl fun i _ => ?_)
  rw [show n - (j + 1) + (i + 1) = n - j + i by omega, pow_succ, mul_assoc]
theorem sum_runs (x : R) (n : ℕ) : ∑ r ∈ range 8192, (∑ i ∈ range n, col (8192 * i + r) * (x ^ 8192) ^ i) * x ^ r =
    ∑ z ∈ range (8192 * n), col z * x ^ z := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ, sum_range_add, ← ih, ← sum_add_distrib]
    refine sum_congr rfl fun r _ => ?_
    rw [sum_range_succ, add_mul, pow_add, pow_mul, mul_assoc]
theorem evals_folded {x : R} {len n : ℕ} (hx : ∀ y < 8192, pt y ^ 8192 = x) (hn : len ≤ 8192 * n) :
    Evals pt 13 (folded (fun z => if z < len then col z else 0) x n n) fun y => ∑ z ∈ range len, col z * pt y ^ z := fun y hy => by
  have e : y / 2 ^ 13 * 2 ^ 13 = 0 := by omega
  simp only [e, zero_add, folded, Nat.sub_self, ← hx y hy]
  rw [show 2 ^ 13 = 8192 from rfl, sum_runs (col := fun z => if z < len then col z else 0)]
  refine (sum_subset (range_mono hn) fun z _ hz => ?_).symm.trans (sum_congr rfl fun z hz => ?_)
  · rw [if_neg (by simpa using hz), zero_mul]
  · rw [if_pos (mem_range.1 hz)]

/-- The point of position x, for a base g and the step n to the root of unity. -/
def point (g : R) (n x : ℕ) : R := g ^ (x / 8192 + turned x * n)
theorem turned_add (k y : ℕ) : turned (8192 * k + y) = turned y :=
  sum_congr rfl fun i hi => by
    have (x : ℕ) : x.testBit i = (x % 2 ^ 13).testBit i := by rw [Nat.testBit_mod_two_pow]; simp [mem_range.1 hi]
    rw [this, this y, show 2 ^ 13 = 8192 from rfl, Nat.mul_add_mod]
theorem point_pow (g : R) (n k e : ℕ) {y : ℕ} (hy : y < 8192) :
    point g n (8192 * k + y) ^ e = g ^ (k * e) * (g ^ n) ^ (turned y * e) := by
  rw [point, turned_add, show (8192 * k + y) / 8192 = k by omega, ← pow_mul, ← pow_mul, ← pow_add]
  congr 1
  ring
theorem root_split {w : R} (h : w ^ 4096 = -1) (hb : b < 13) (y : ℕ) : w ^ (turned y * 2 ^ b) =
    (if y % 2 ^ (b + 1) < 2 ^ b then 1 else -1) * w ^ (turned (y / 2 ^ (b + 1) * 2 ^ (b + 1)) * 2 ^ b) := by
  have bit : y % 2 ^ (b + 1) < 2 ^ b ↔ y.testBit b = false := by
    rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_false_iff_not]
    interval_cases b <;> norm_num <;> omega
  have one : (if y % 2 ^ (b + 1) < 2 ^ b then (1 : R) else -1) =
      ∏ i ∈ range 13, if i = b then (if y % 2 ^ (b + 1) < 2 ^ b then (1 : R) else -1) else 1 := by
    rw [prod_ite_eq', if_pos (mem_range.2 hb)]
  rw [one, turned, turned, sum_mul, sum_mul, ← prod_pow_eq_pow_sum, ← prod_pow_eq_pow_sum, ← prod_mul_distrib]
  refine prod_congr rfl fun i hi => ?_
  have hi := mem_range.1 hi
  rw [Nat.testBit_mul_two_pow, Nat.testBit_div_two_pow]
  rcases lt_trichotomy i b with c | rfl | c
  · have : w ^ (2 ^ (12 - i) * 2 ^ b) = 1 := by
      rw [← pow_add, show 12 - i + b = 12 + 1 + (b - i - 1) by omega, pow_add, pow_add, pow_mul, pow_mul,
        show 2 ^ 12 = 4096 from rfl, h]
      simp
    rw [if_neg c.ne, decide_eq_false (by omega : ¬ b + 1 ≤ i)]
    split <;> simp [this]
  · have : w ^ (2 ^ (12 - i) * 2 ^ i) = -1 := by rw [← pow_add, show 12 - i + i = 12 by omega]; exact h
    rw [if_pos rfl, decide_eq_false (by omega : ¬ i + 1 ≤ i)]
    cases e : y.testBit i <;> simp [bit, e, this]
  · rw [if_neg c.ne', decide_eq_true (by omega : b + 1 ≤ i), show i - (b + 1) + (b + 1) = i by omega]
    simp
theorem splits {g : R} {n : ℕ} (h : (g ^ n) ^ 4096 = -1) (k : ℕ) : Splits fun y => point g n (8192 * k + y) := fun b hb y hy => by
  rw [point_pow g n k _ hy, point_pow g n k _ ((Nat.div_mul_le_self _ _).trans_lt hy), root_split h hb]
  ring
theorem point_full {g : R} {n : ℕ} (h : (g ^ n) ^ 4096 = -1) (k : ℕ) {y : ℕ} (hy : y < 8192) :
    point g n (8192 * k + y) ^ 8192 = point g n (8192 * k + 0) ^ 8192 := by
  have (t : ℕ) : (g ^ n) ^ (t * 8192) = 1 := by rw [mul_comm, pow_mul, show 8192 = 4096 * 2 from rfl, pow_mul, h]; simp
  rw [point_pow g n k _ hy, point_pow g n k _ (by omega), this, this]

theorem root_q : ((10 : ZMod 8380417) ^ 1023) ^ 4096 = -1 := by
  rw [← pow_mul]; reduce_mod_char
theorem root_p : ((3 : ZMod 2199021936641) ^ 268435295) ^ 4096 = -1 := by
  rw [← pow_mul]; reduce_mod_char

end Refine.Flat203.Coset
