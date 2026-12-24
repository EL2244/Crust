import MoulinTracked.Proof.Lines35.KernAlg

open Finset

set_option exponentiation.threshold 500

namespace MoulinTracked.Proof.Lines35.Kern

def UB (x : ℕ) (a : ℝ) : Prop := Real.exp a * 2 ^ 320 ≤ x

lemma shr_ge (n k : ℕ) : (n : ℝ) ≤ ((n >>> k + 1 : ℕ) : ℝ) * 2 ^ k := by
  have := Nat.lt_mul_div_succ n (show 0 < 2 ^ k by positivity)
  rw [Nat.shiftRight_eq_div_pow, mul_comm]
  exact_mod_cast this.le

lemma UB.mu {x y : ℕ} {a b : ℝ} (hx : UB x a) (hy : UB y b) : UB (Kern.mu x y) (a + b) := by
  have h := shr_ge (x * y) 320
  have h2 : Real.exp a * 2 ^ 320 * (Real.exp b * 2 ^ 320) ≤ (x : ℝ) * y := mul_le_mul hx hy (by positivity) (by positivity)
  refine le_of_mul_le_mul_right (a := (2 : ℝ) ^ 320) (le_trans ?_ h) (by positivity)
  rw [Real.exp_add, Nat.cast_mul]
  exact le_trans (le_of_eq (by ring)) h2

lemma UB.congr {x : ℕ} {a b : ℝ} (hx : UB x a) (h : b = a) : UB x b := h ▸ hx

lemma UB.pw {x : ℕ} {a : ℝ} (hx : UB x a) (f n : ℕ) (hn : n < 2 ^ f) : UB (Kern.pw x f n) (n * a) := by
  induction f generalizing n with
  | zero =>
    obtain rfl : n = 0 := by simpa using hn
    show Real.exp _ * _ ≤ ((2 ^ 320 : ℕ) : ℝ)
    rw [Nat.cast_zero, zero_mul, Real.exp_zero, one_mul, Nat.cast_pow, Nat.cast_ofNat]
  | succ f ih =>
    have h := ih (n / 2) (by rw [pow_succ] at hn; omega)
    have e : (n : ℝ) = 2 * (n / 2 : ℕ) + (n % 2 : ℕ) := by exact_mod_cast (Nat.div_add_mod n 2).symm
    show UB (cond (Nat.beq (n % 2) 1) (Kern.mu (Kern.mu (Kern.pw x f (n / 2)) (Kern.pw x f (n / 2))) x)
      (Kern.mu (Kern.pw x f (n / 2)) (Kern.pw x f (n / 2)))) _
    rcases Nat.mod_two_eq_zero_or_one n with h0 | h0 <;> rw [h0] at e ⊢
    · exact (h.mu h).congr (by rw [e]; push_cast; ring)
    · exact ((h.mu h).mu hx).congr (by rw [e]; push_cast; ring)

lemma UB.geo {x c : ℕ} {a b : ℝ} (hx : UB x a) (hc : UB c b) (i : ℕ) : UB (Kern.geo x c i) (a + i * b) := by
  induction i with
  | zero => exact hx.congr (by simp)
  | succ i ih => exact (ih.mu hc).congr (by push_cast; ring)

lemma UB.quad {v s c : ℕ} {a b g : ℝ} (hv : UB v a) (hs : UB s b) (hc : UB c g) (i : ℕ) :
    UB (Kern.quad v s c i) (a + i * b + i * (i - 1) / 2 * g) := by
  induction i with
  | zero => exact hv.congr (by simp)
  | succ i ih => exact (ih.mu (hs.geo hc i)).congr (by push_cast; ring)

structure LevOK (L : Lev) (α β : ℝ) : Prop where
  ua : UB L.ua α
  da : UB L.da (-α)
  ub : UB L.ub β
  db : UB L.db (-β)
  J : L.J = 31
  r0 : L.r0 = 63
  pos : 0 ≤ α
  top : α * 1083199744 ≤ 55
  fall : α * 2992 ≤ 63 * (β - α)

variable {L : Lev} {α β : ℝ}

lemma LevOK.ex (h : LevOK L α β) {m n : ℤ} (hm : m.natAbs < 2 ^ 40) (hn : n.natAbs < 2 ^ 40) :
    UB (Kern.ex L m n) (α * m - β * n) := by
  have h1 : UB (pw (cond (decide (0 ≤ m)) L.ua L.da) 40 m.natAbs) (α * m) := by
    by_cases h0 : 0 ≤ m
    · rw [decide_eq_true h0]; exact (h.ua.pw _ _ hm).congr (by rw [Nat.cast_natAbs, abs_of_nonneg h0]; ring)
    · rw [decide_eq_false h0]; exact (h.da.pw _ _ hm).congr (by rw [Nat.cast_natAbs, abs_of_neg (not_le.1 h0)]; push_cast; ring)
  have h2 : UB (pw (cond (decide (0 ≤ n)) L.db L.ub) 40 n.natAbs) (-(β * n)) := by
    by_cases h0 : 0 ≤ n
    · rw [decide_eq_true h0]; exact (h.db.pw _ _ hn).congr (by rw [Nat.cast_natAbs, abs_of_nonneg h0]; ring)
    · rw [decide_eq_false h0]; exact (h.ub.pw _ _ hn).congr (by rw [Nat.cast_natAbs, abs_of_neg (not_le.1 h0)]; push_cast; ring)
  exact (h1.mu h2).congr (by ring)

def fE (α β a b p q : ℝ) : ℝ := α * (a * p + b * q) ^ 2 - β * (a * q + b * p) ^ 2

def cM (A B e : ℤ) : ℕ → ℤ × ℤ
  | 0 => (((A + B) * e) ^ 2, ((A + B) * e) ^ 2)
  | 1 => (4 * A * ((A + B) * e) + 4 * A ^ 2, 4 * B * ((A + B) * e) + 4 * B ^ 2)
  | 2 => (8 * A ^ 2, 8 * B ^ 2)
  | 3 => (4 * B * ((A + B) * e) + 4 * B ^ 2, 4 * A * ((A + B) * e) + 4 * A ^ 2)
  | 4 => (8 * A * B, 8 * A * B)
  | 5 => (8 * B ^ 2, 8 * A ^ 2)
  | 6 => ((A * e) ^ 2, 0)
  | 7 => (4 * A * (A * e) + 4 * A ^ 2, 0)
  | _ => (8 * A ^ 2, 0)

lemma cM_small : ∀ a < 45, ∀ bb < 9, ∀ e < 2, ∀ n < 9, (cM (a : ℕ) ((bb : ℕ) - 4) (e : ℕ) n).1.natAbs < 2 ^ 40 ∧
    (cM (a : ℕ) ((bb : ℕ) - 4) (e : ℕ) n).2.natAbs < 2 ^ 40 := by decide +kernel

lemma LevOK.cst (h : LevOK L α β) {a bb e : ℕ} (ha : a < 45) (hb : bb < 9) (he : e < 2) (n : ℕ) (hn : n < 9) :
    UB (Kern.cst L a bb e n) (α * (cM a (bb - 4) e n).1 - β * (cM a (bb - 4) e n).2) := by
  have := h.ex (cM_small a ha bb hb e he n hn).1 (cM_small a ha bb hb e he n hn).2
  interval_cases n <;> exact this

lemma cond_ble {γ : Type} (x N : ℕ) (u v : γ) : cond (Nat.ble x N) u v = if x ≤ N then u else v := by
  by_cases h : x ≤ N
  · rw [Nat.ble_eq_true_of_le h, if_pos h]; rfl
  · rw [Bool.eq_false_iff.2 fun e => h (Nat.le_of_ble_eq_true e), if_neg h]; rfl

lemma cut_eq (x : ℕ) : cut x = if x ≤ 2 ^ 404 then x >>> 284 + 1 else 2 ^ 120 := cond_ble _ _ _ _

lemma cut_le (x : ℕ) : cut x ≤ 2 ^ 121 := by
  rw [cut_eq]
  split_ifs with h1
  · have h2 : x / 2 ^ 284 ≤ 2 ^ 120 := Nat.div_le_of_le_mul (h1.trans_eq (pow_add 2 284 120))
    rw [Nat.shiftRight_eq_div_pow]
    exact (Nat.add_le_add_right h2 1).trans (by norm_num)
  · norm_num

lemma cut_ge {x : ℕ} {a b : ℝ} (hx : UB x a) (hb : b ≤ a) (h55 : b ≤ 55) : Real.exp b * 2 ^ 36 ≤ cut x := by
  rw [cut_eq]
  split_ifs
  swap
  · have h1 : Real.exp b ≤ 2.7182818286 ^ 55 := by
      refine (Real.exp_le_exp.2 h55).trans ?_
      rw [show (55 : ℝ) = (55 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
      exact pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_d9.le _
    have h2 : (2.7182818286 : ℝ) ^ 55 * 2 ^ 36 ≤ 2 ^ 120 := by norm_num
    push_cast
    nlinarith
  · have h1 := shr_ge x 284
    refine le_of_mul_le_mul_right (a := (2 : ℝ) ^ 284) (le_trans ?_ (hx.trans h1)) (by positivity)
    rw [mul_assoc, ← pow_add]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 hb) (by positivity)

lemma geo_succ (x c i : ℕ) : geo (mu x c) c i = geo x c (i + 1) := by
  induction i with
  | zero => rfl
  | succ i ih => exact congrArg (mu · c) ih

lemma quad_succ (v r c i : ℕ) : quad (mu v r) (mu r c) c i = quad v r c (i + 1) := by
  induction i with
  | zero => rfl
  | succ i ih => show mu (quad _ _ c i) (geo (mu r c) c i) = mu (quad v r c (i + 1)) (geo r c (i + 1)); rw [ih, geo_succ]

lemma go_eq (c : ℕ) (fin : ℕ → ℕ) (n v r : ℕ) : go c fin n v r =
    ∑ j ∈ range (n + 1), (if j < n then cut (quad v r c j) else fin (quad v r c j)) * (2 ^ 224) ^ j := by
  induction n generalizing v r with
  | zero => simp [go, quad]
  | succ n ih =>
    have e : go c fin (n + 1) v r = cut v + go c fin n (mu v r) (mu r c) <<< 224 := rfl
    rw [e, ih, sum_range_succ' _ (n + 1), Nat.shiftLeft_eq, sum_mul, add_comm]
    generalize (2 ^ 224 : ℕ) = B
    simp only [quad_succ, Nat.add_lt_add_iff_right, pow_succ, mul_assoc, Nat.zero_lt_succ, if_true, pow_zero, mul_one]
    rfl

lemma fE_peak (h0 : 0 ≤ α) (hαβ : α ≤ β) {a b : ℝ} (hab : b ^ 2 ≤ a ^ 2) (p q : ℝ) : fE α β a b p q ≤ α * (a * p) ^ 2 := by
  have h1 : (a * p + b * q) ^ 2 ≤ (a * p) ^ 2 + (a * q + b * p) ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.2 hab) (sq_nonneg q), sq_nonneg (b * p)]
  unfold fE
  nlinarith [mul_le_mul_of_nonneg_left h1 h0, mul_le_mul_of_nonneg_right hαβ (sq_nonneg (a * q + b * p))]

lemma fE_fall (h : LevOK L α β) {a b p q q' : ℝ} (a0 : 36 ≤ a) (b0 : -4 ≤ b) (b1 : b ≤ 4) (p0 : 0 ≤ p)
    (p1 : p ≤ 748) (hq : q' ≤ q) (hr : 63 ≤ a * q' + b * p) : fE α β a b p q ≤ fE α β a b p q' := by
  have hα := h.pos
  have hb : b ^ 2 ≤ 16 := by nlinarith
  have ha : 1296 ≤ a ^ 2 := by nlinarith
  set s := (a * q + b * p) + (a * q' + b * p) with hs
  have s0 : 126 ≤ s := by nlinarith [mul_le_mul_of_nonneg_left hq (show 0 ≤ a by linarith)]
  have k1 : b * ((a ^ 2 - b ^ 2) * p) ≤ 2992 * a ^ 2 := by
    have : (a ^ 2 - b ^ 2) * p ≤ a ^ 2 * 748 := mul_le_mul (by nlinarith [sq_nonneg b]) p1 p0 (sq_nonneg a)
    nlinarith [mul_nonneg (show 0 ≤ a ^ 2 - b ^ 2 by linarith) p0]
  have k2 : a ^ 2 * (β - α) ≤ β * a ^ 2 - α * b ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_left (show b ^ 2 ≤ a ^ 2 by linarith) hα]
  have k0 : 0 ≤ a ^ 2 * (β - α) := mul_nonneg (sq_nonneg a) (by linarith [h.fall])
  have k3 : 2 * α * (b * ((a ^ 2 - b ^ 2) * p)) ≤ (β * a ^ 2 - α * b ^ 2) * s := by
    linarith [mul_le_mul_of_nonneg_left h.fall (sq_nonneg a), mul_le_mul k2 s0 (by norm_num) (k0.trans k2),
      mul_le_mul_of_nonneg_left k1 hα]
  have k4 : a * (fE α β a b p q - fE α β a b p q') =
      (q - q') * (2 * α * (b * ((a ^ 2 - b ^ 2) * p)) - (β * a ^ 2 - α * b ^ 2) * s) := by rw [hs]; unfold fE; ring
  have k5 := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 hq) (sub_nonpos.2 k3)
  by_contra hc
  nlinarith [mul_pos (show 0 < a by linarith) (sub_pos.2 (not_le.1 hc))]

end MoulinTracked.Proof.Lines35.Kern
