import Graupel.Proof.Delivery.HintSmoothOrder
/-! # Graupel: how a convex bound, after 49 steps, is placed below a parabola

The sum of the slopes near the edge of a bucket is a sum of hinges, which is convex. Its 49 steps are computed on the
points 512 k, as digits of one number, since the weights 1, 2, ..., 2, 1 are the coefficients of
(1 + X) ^ 2 (1 + X ^ 2) (1 + X ^ 4) (1 + X ^ 8). Between these points convexity gives the parabola, and far out a line
or another parabola. -/
set_option exponentiation.threshold 500
noncomputable section
namespace Graupel.Luck.Hint.Order
open Classical Finset Function Common
variable {f : ℝ → ℝ}

/-! ## Hinges -/
/-- The sum of l d times the part of w above a + 511 d. -/
def hinge : List ℕ → ℝ → ℝ → ℝ
  | [], _, _ => 0
  | δ :: l, a, w => δ * max 0 (w - a) + hinge l (a + 511) w
def hingeN : List ℕ → ℕ → ℕ → ℕ
  | [], _, _ => 0
  | δ :: l, a, n => δ * (n - a) + hingeN l (a + 511) n
theorem hinge_cast (l : List ℕ) (a n : ℕ) : hinge l a n = hingeN l a n := by
  induction l generalizing a with
  | nil => simp [hinge, hingeN]
  | cons δ l ih =>
    have := ih (a + 511)
    rw [hinge, hingeN, Nat.cast_add, Nat.cast_mul, ← this]
    congr 2
    · rcases le_total a n with h | h
      · rw [Nat.cast_sub h, max_eq_right (sub_nonneg.2 (Nat.cast_le.2 h))]
      · rw [Nat.sub_eq_zero_of_le h, max_eq_left (sub_nonpos.2 (Nat.cast_le.2 h)), Nat.cast_zero]
    · push_cast; rfl
theorem hinge_mono (l : List ℕ) (a : ℝ) {w w' : ℝ} (h : w ≤ w') : hinge l a w ≤ hinge l a w' := by
  induction l generalizing a with
  | nil => exact le_rfl
  | cons δ l ih => exact add_le_add (by gcongr) (ih _)
theorem hinge_cvx (l : List ℕ) (a : ℝ) : Cvx (hinge l a) := by
  induction l generalizing a with
  | nil => intro x y t _ _; simp [hinge]
  | cons δ l ih =>
    intro x y t h0 h1
    have one : max 0 ((1 - t) * x + t * y - a) ≤ (1 - t) * max 0 (x - a) + t * max 0 (y - a) := by
      have p := le_max_left 0 (x - a); have p' := le_max_right 0 (x - a)
      have r := le_max_left 0 (y - a); have r' := le_max_right 0 (y - a)
      refine max_le (by positivity) ?_
      nlinarith [mul_le_mul_of_nonneg_left p' (sub_nonneg.2 h1), mul_le_mul_of_nonneg_left r' h0]
    have := mul_le_mul_of_nonneg_left one (Nat.cast_nonneg (α := ℝ) δ)
    have := ih (a + 511) x y t h0 h1
    simp only [hinge]
    linarith
theorem hinge_line (l : List ℕ) {a w : ℝ} (ha : 0 ≤ a) (hw : 0 ≤ w) : hinge l a w ≤ l.sum * w := by
  induction l generalizing a with
  | nil => simp [hinge]
  | cons δ l ih =>
    have := ih (a := a + 511) (by positivity)
    have : δ * max 0 (w - a) ≤ δ * w := by gcongr; exact max_le hw (by linarith)
    rw [hinge, List.sum_cons, Nat.cast_add]
    linarith
theorem hingeN_succ (l : List ℕ) (a n : ℕ) :
    hingeN l a (n + 1) = hingeN l a n + if a ≤ n then (l.take ((n - a) / 511 + 1)).sum else 0 := by
  induction l generalizing a with
  | nil => simp [hingeN]
  | cons δ l ih =>
    rw [hingeN, hingeN, ih, List.take_succ_cons, List.sum_cons]
    by_cases h : a ≤ n
    · rw [if_pos h, Nat.succ_sub h, Nat.mul_succ]
      by_cases h' : a + 511 ≤ n
      · rw [if_pos h', show (n - (a + 511)) / 511 + 1 = (n - a) / 511 by omega]; ring
      · rw [if_neg h', show (n - a) / 511 = 0 by omega, List.take_zero, List.sum_nil]; ring
    · rw [if_neg h, if_neg (by omega), show n + 1 - a = n - a by omega]; ring
theorem hinge_nonneg (l : List ℕ) (a w : ℝ) : 0 ≤ hinge l a w := by
  induction l generalizing a with
  | nil => exact le_rfl
  | cons δ l ih => exact add_nonneg (mul_nonneg (Nat.cast_nonneg _) (le_max_left ..)) (ih _)
theorem hinge_le (l : List ℕ) (a w : ℝ) : hinge l a w ≤ l.sum * max 0 (w - a) := by
  induction l generalizing a with
  | nil => simp [hinge]
  | cons δ l ih =>
    have : (l.sum : ℝ) * max 0 (w - (a + 511)) ≤ l.sum * max 0 (w - a) := by gcongr; linarith
    have := ih (a + 511)
    rw [hinge, List.sum_cons, Nat.cast_add]
    linarith
theorem climb_le_of {ψ : ℕ → ℝ} {l : List ℕ} (h : ∀ d, ψ d ≤ (l.take (d + 1)).sum / 10 ^ 12) {u : ℝ} (hu : 0 ≤ u) :
    climb ψ u ≤ hinge l 0 (u + 1) / 10 ^ 12 := by
  have sum (n : ℕ) : ∑ x ∈ range n, ψ (x / 511) ≤ hingeN l 0 n / 10 ^ 12 := by
    induction n with
    | zero => rw [sum_range_zero]; positivity
    | succ n ih =>
      rw [sum_range_succ, hingeN_succ, if_pos (Nat.zero_le n), Nat.sub_zero, Nat.cast_add, add_div]
      exact add_le_add ih (h _)
  refine (sum _).trans (div_le_div_of_nonneg_right ?_ (by positivity))
  rw [← hinge_cast, Nat.cast_zero]
  exact hinge_mono _ _ (Nat.ceil_lt_add_one hu).le
/-- The convex bound on one coefficient for the differences l, with room for 49 halves. -/
def boundOf (l : List ℕ) (u : ℝ) : ℝ := hinge l 0 (|u| + 286)
theorem boundOf_cvx (l : List ℕ) : Cvx (boundOf l) := fun x y t h0 h1 => by
  refine le_trans (hinge_mono _ _ ?_) (hinge_cvx l 0 (|x| + 286) (|y| + 286) t h0 h1)
  have := abs_add_le ((1 - t) * x) (t * y)
  rw [abs_mul, abs_mul, abs_of_nonneg h0, abs_of_nonneg (sub_nonneg.2 h1)] at this
  linarith
theorem climb_near {ψ : ℕ → ℝ} {l : List ℕ} (h : ∀ d, ψ d ≤ (l.take (d + 1)).sum / 10 ^ 12) {u w : ℝ}
    (near : |w - u| ≤ 49 / 2) : 10 ^ 12 * climb ψ (|w| + 260) ≤ boundOf l u := by
  have := climb_le_of h (u := |w| + 260) (by positivity)
  have far : |w| + 260 + 1 ≤ |u| + 286 := by have := abs_sub_abs_le_abs_sub w u; linarith
  have := hinge_mono l 0 far
  rw [boundOf]
  linarith
theorem Cvx.sq (h : Cvx f) (pos : ∀ x, 0 ≤ f x) : Cvx fun x => f x ^ 2 := fun x y l h0 h1 => by
  refine (pow_le_pow_left₀ (pos _) (h x y l h0 h1) 2).trans ?_
  nlinarith [mul_nonneg (mul_nonneg h0 (sub_nonneg.2 h1)) (sq_nonneg (f x - f y))]
/-- A bound by a parabola rises by the variance of the 17 points at each step. -/
theorem spread_square {p c : ℝ} (h : ∀ x, f x ≤ p * x ^ 2 + c) (n : ℕ) (x : ℝ) :
    spread^[n] f x ≤ p * (x ^ 2 + 5636096 * n) + c := by
  induction n generalizing x with
  | zero => simpa using h x
  | succ n ih =>
    rw [iterate_succ_apply', spread, div_le_iff₀ (by norm_num)]
    refine (sum_le_sum fun j _ => add_le_add (ih _) (ih _)).trans (le_of_eq ?_)
    simp only [sum_range_succ, sum_range_zero]
    push_cast; ring

theorem boundOf_cast (l : List ℕ) (u : ℝ) (n : ℕ) (h : |u| + 286 = n) : boundOf l u = hingeN l 0 n := by
  rw [boundOf, h, ← hinge_cast, Nat.cast_zero]
/-- A bound by a line in the size moves by 4,096 times its slope at each step. -/
theorem spread_line {f : ℝ → ℝ} {s a : ℝ} (hs : 0 ≤ s) (h : ∀ x, f x ≤ s * (|x| + a)) (n : ℕ) (x : ℝ) :
    spread^[n] f x ≤ s * (|x| + a + 4096 * n) := by
  induction n generalizing x with
  | zero => simpa using h x
  | succ n ih =>
    have near (y : ℝ) (hy : |y| ≤ 4096) : spread^[n] f (x + y) ≤ s * (|x| + a + 4096 * (n + 1 : ℕ)) :=
      (ih _).trans (mul_le_mul_of_nonneg_left (by have := abs_add_le x y; push_cast; linarith) hs)
    rw [iterate_succ_apply', spread, div_le_iff₀ (by norm_num)]
    refine (sum_le_sum (g := fun _ => 2 * (s * (|x| + a + 4096 * (n + 1 : ℕ)))) fun j hj => ?_).trans (le_of_eq ?_)
    · have lt : (j : ℝ) ≤ 15 := by exact_mod_cast Nat.lt_succ_iff.1 (mem_range.1 hj)
      have pos : (0 : ℝ) ≤ j := Nat.cast_nonneg j
      have a := near (512 * (j - 8)) (abs_le.2 ⟨by linarith, by linarith⟩)
      have b := near (512 * (j - 7)) (abs_le.2 ⟨by linarith, by linarith⟩)
      linarith
    · rw [sum_const, card_range, nsmul_eq_mul]; push_cast; ring

/-! ## Values packed into one number -/
/-- Digit i of N in the base 2 ^ 400. -/
def digit (N i : ℕ) : ℕ := N / (2 ^ 400) ^ i % 2 ^ 400
theorem digit_div (N s i : ℕ) : digit (N / (2 ^ 400) ^ s) i = digit N (i + s) := by
  rw [digit, digit, Nat.div_div_eq_div_mul, ← pow_add, add_comm]
theorem digit_succ (N i : ℕ) : digit N (i + 1) = digit (N / 2 ^ 400) i := by rw [← digit_div, pow_one]
theorem digit_zero (N : ℕ) : digit N 0 = N % 2 ^ 400 := by rw [digit, pow_zero, Nat.div_one]
theorem digit_add {N M : ℕ} (h : ∀ i, digit N i + digit M i < 2 ^ 400) (i : ℕ) : digit (N + M) i = digit N i + digit M i := by
  induction i generalizing N M with
  | zero => have := h 0; rw [digit_zero, digit_zero] at this ⊢; rw [digit_zero, Nat.add_mod_of_add_mod_lt this]
  | succ i ih =>
    have := h 0
    rw [digit_zero, digit_zero] at this
    rw [digit_succ, digit_succ, digit_succ, Nat.add_div_eq_of_add_mod_lt this]
    exact ih fun i => by rw [← digit_succ, ← digit_succ]; exact h _
/-- The first n digits of N bound the values of u, and all digits are at most 2 ^ m. -/
def Bounds (u : ℕ → ℝ) (n m N : ℕ) : Prop := (∀ i < n, u i ≤ digit N i) ∧ ∀ i, digit N i ≤ 2 ^ m
def pair (s N : ℕ) : ℕ := N + N / (2 ^ 400) ^ s
theorem Bounds.pair {u : ℕ → ℝ} {n m N : ℕ} (h : Bounds u n m N) (hm : m < 398) (s : ℕ) :
    Bounds (fun i => u i + u (i + s)) (n - s) (m + 1) (Order.pair s N) := by
  have two (i : ℕ) : digit N i + digit (N / (2 ^ 400) ^ s) i ≤ 2 ^ (m + 1) := by
    rw [digit_div, pow_succ, mul_two]; exact add_le_add (h.2 _) (h.2 _)
  have e := digit_add fun i => (two i).trans_lt (Nat.pow_lt_pow_right one_lt_two (show m + 1 < 400 by omega))
  refine ⟨fun i hi => ?_, fun i => (e i).trans_le (two i)⟩
  rw [Order.pair, e, digit_div, Nat.cast_add]
  exact add_le_add (h.1 i (by omega)) (h.1 _ (by omega))
def step (N : ℕ) : ℕ := pair 1 (pair 1 (pair 2 (pair 4 (pair 8 N))))
theorem Bounds.step {a c : ℝ} {n m N : ℕ} (h : Bounds (fun i => c * f (a + 512 * i)) n m N) (hm : m < 394) :
    Bounds (fun i => 32 * c * spread f (a + 4096 + 512 * i)) (n - 16) (m + 5) (Order.step N) := by
  have sums {u : ℕ → ℝ} (h : Bounds u n m N) :
      Bounds (fun i => ∑ j ∈ range 16, (u (i + j) + u (i + (j + 1)))) (n - 16) (m + 5) (Order.step N) := by
    have := ((((h.pair (by omega) 8).pair (by omega) 4).pair (by omega) 2).pair (by omega) 1).pair (by omega) 1
    refine ⟨fun i hi => le_trans (le_of_eq ?_) (this.1 i (by omega)), this.2⟩
    simp only [sum_range_succ, sum_range_zero, add_assoc, Nat.reduceAdd, add_zero, zero_add]
    ring
  refine ⟨fun i hi => le_trans (le_of_eq ?_) ((sums h).1 i hi), (sums h).2⟩
  dsimp only
  rw [spread, mul_right_comm, mul_div_cancel₀ _ (by norm_num), mul_comm, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [mul_add]
  congr 3 <;> (push_cast; ring_nf)
theorem Bounds.steps {a : ℝ} {n m N : ℕ} (h : Bounds (fun i => f (a + 512 * i)) n m N) (k : ℕ) (hm : m + 5 * k < 398) :
    Bounds (fun i => 32 ^ k * spread^[k] f (a + 4096 * k + 512 * i)) (n - 16 * k) (m + 5 * k) (Order.step^[k] N) := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    have := (ih (by omega)).step (by omega)
    rw [iterate_succ_apply', iterate_succ_apply']
    refine ⟨fun i hi => le_trans (le_of_eq ?_) (this.1 i (by omega)), this.2⟩
    rw [pow_succ']
    exact congrArg (fun y => 32 * 32 ^ k * spread (spread^[k] f) y) (by push_cast; ring)
/-- The values g i, ..., g (i + n - 1) as digits. -/
def pack (g : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n + 1, i => g i + 2 ^ 400 * pack g n (i + 1)
theorem digit_pack {g : ℕ → ℕ} (n i : ℕ) (h : ∀ k < n, g (i + k) < 2 ^ 400) (k : ℕ) :
    digit (pack g n i) k = if k < n then g (i + k) else 0 := by
  induction n generalizing i k with
  | zero => simp [pack, digit]
  | succ n ih =>
    have h0 : g i < 2 ^ 400 := h 0 (by omega)
    cases k with
    | zero => rw [digit_zero, pack, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h0, if_pos (by omega), add_zero]
    | succ k =>
      rw [digit_succ, pack, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt h0, zero_add,
        ih _ fun k hk => by rw [add_assoc, add_comm 1]; exact h _ (by omega), add_assoc, add_comm 1]
      simp only [Nat.add_lt_add_iff_right]
/-- The first n digits of N pass the test, where the first has the number i. -/
def allPass (P : ℕ → ℕ → Bool) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | n + 1, i, N => P i (N % 2 ^ 400) && allPass P n (i + 1) (N / 2 ^ 400)
theorem allPass_spec {P : ℕ → ℕ → Bool} (n i N : ℕ) (h : allPass P n i N) : ∀ k < n, P (i + k) (digit N k) := by
  induction n generalizing i N with
  | zero => exact fun k hk => absurd hk (by omega)
  | succ n ih =>
    rw [allPass, Bool.and_eq_true] at h
    intro k hk
    cases k with
    | zero => rw [digit_zero]; exact h.1
    | succ k => rw [digit_succ, ← add_assoc, add_right_comm]; exact ih _ _ h.2 k (by omega)
/-- The values of g at the points 512 k, for k from -M to M. -/
def start (g : ℕ → ℕ) (M : ℕ) : ℕ := pack (fun i => g (512 * (i - M + (M - i)) + 286)) (2 * M + 1) 0
/-- What a passed test says of the 49 steps at the point 512 (i - K). -/
theorem knot_of {g : ℕ → ℕ} {P : ℕ → ℕ → Bool} (h : ∀ (u : ℝ) (n : ℕ), |u| + 286 = n → f u ≤ g n) (K : ℕ)
    (small : ∀ n ≤ 512 * (K + 392) + 286, g n ≤ 2 ^ 100)
    (pass : allPass P (2 * K + 1) 0 (step^[49] (start g (K + 392)))) (i : ℕ) (hi : i ≤ 2 * K) :
    ∃ v : ℕ, P i v ∧ 32 ^ 49 * spread^[49] f (512 * (i - K)) ≤ v ∧ ((i - K + (K - i) : ℕ) : ℝ) ^ 2 = ((i : ℝ) - K) ^ 2 := by
  generalize hM : K + 392 = M at small pass
  have few (k : ℕ) (hk : k < 2 * M + 1) : g (512 * (0 + k - M + (M - (0 + k))) + 286) ≤ 2 ^ 100 := small _ (by omega)
  have e := digit_pack (g := fun i => g (512 * (i - M + (M - i)) + 286)) (2 * M + 1) 0 fun k hk =>
    (few k hk).trans_lt (Nat.pow_lt_pow_right one_lt_two (by omega))
  have first : Bounds (fun i => f (-(512 * M) + 512 * i)) (2 * M + 1) 100 (start g M) := by
    refine ⟨fun k hk => ?_, fun k => ?_⟩
    · rw [start, e, if_pos hk, zero_add]
      refine h _ _ ?_
      rcases le_total k M with h | h
      · have : (k : ℝ) ≤ M := by exact_mod_cast h
        rw [Nat.sub_eq_zero_of_le h, abs_of_nonpos (by linarith)]; push_cast [h]; ring
      · have : (M : ℝ) ≤ k := by exact_mod_cast h
        rw [Nat.sub_eq_zero_of_le h, abs_of_nonneg (by linarith)]; push_cast [h]; ring
    · rw [start, e]
      split_ifs with hk
      · exact few k hk
      · exact Nat.zero_le _
  have under := allPass_spec _ _ _ pass i (by omega)
  rw [zero_add] at under
  refine ⟨_, under, le_trans (le_of_eq ?_) ((first.steps 49 (by omega)).1 i (by omega)), ?_⟩
  · exact congrArg (fun y => 32 ^ 49 * spread^[49] f y) (by rw [← hM]; push_cast; ring)
  · rcases le_total i K with h | h
    · rw [Nat.sub_eq_zero_of_le h]; push_cast [h]; ring
    · rw [Nat.sub_eq_zero_of_le h]; push_cast [h]; ring
theorem hingeN_le (l : List ℕ) (n : ℕ) : hingeN l 0 n ≤ l.sum * n := by
  have := hinge_line l (a := 0) (w := n) le_rfl (Nat.cast_nonneg n)
  rw [← Nat.cast_zero, hinge_cast] at this
  exact_mod_cast this
/-- A convex function lies below a parabola if it does so far out, and at the points 512 k with room for the chord. -/
theorem parabola (h : Cvx f) {r A B : ℝ} (pos : 0 ≤ r) (hB : 0 ≤ B) (K : ℕ)
    (knot : ∀ i : ℕ, i ≤ 2 * K → r * f (512 * (i - K)) ≤ A + B * (512 * (i - K)) ^ 2 - B * 512 ^ 2 / 4)
    (far : ∀ x : ℝ, 512 * K ≤ |x| → r * f x ≤ A + B * x ^ 2) (x : ℝ) : r * f x ≤ A + B * x ^ 2 := by
  by_cases out : 512 * K ≤ |x|
  · exact far x out
  obtain ⟨lo, hi⟩ := abs_lt.1 (not_le.1 out)
  obtain ⟨i, h0, h1⟩ : ∃ i : ℕ, (i : ℝ) ≤ x / 512 + K ∧ x / 512 + K < i + 1 :=
    ⟨_, Nat.floor_le (by linarith), Nat.lt_floor_add_one _⟩
  have lt : i < 2 * K := by exact_mod_cast (show (i : ℝ) < (2 * K : ℕ) by push_cast; linarith)
  have a := knot i (by omega)
  have b := knot (i + 1) (by omega)
  set l := x / 512 + K - i with hl
  have l0 : 0 ≤ l := by linarith
  have l1 : l ≤ 1 := by linarith
  have c := mul_le_mul_of_nonneg_left (h (512 * (i - K)) (512 * ((i + 1 : ℕ) - K)) l l0 l1) pos
  have e : (1 - l) * (512 * ((i : ℝ) - K)) + l * (512 * (((i + 1 : ℕ) : ℝ) - K)) = x := by rw [hl]; push_cast; ring
  have chord : (1 - l) * (512 * ((i : ℝ) - K)) ^ 2 + l * (512 * (((i + 1 : ℕ) : ℝ) - K)) ^ 2 ≤ x ^ 2 + 512 ^ 2 / 4 := by
    rw [← e]; push_cast; nlinarith [sq_nonneg (l - 1 / 2)]
  rw [e] at c
  have a' := mul_le_mul_of_nonneg_left a (sub_nonneg.2 l1)
  have b' := mul_le_mul_of_nonneg_left b l0
  have d := mul_le_mul_of_nonneg_left chord hB
  linarith
end Graupel.Luck.Hint.Order
