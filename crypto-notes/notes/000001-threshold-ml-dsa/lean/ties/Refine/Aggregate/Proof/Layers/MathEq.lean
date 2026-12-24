import Aggregate.Outer.Proof.Keccak.Steps

open Finset Aggregate.Iop

namespace Refine.Aggregate.Math.Layers

variable {E : Type} [Field E]

theorem shift_and_one_iff (w z : ℕ) : (w >>> z) &&& 1 = 1 ↔ w.testBit z = true := by
  rw [Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow, Nat.testBit_eq_decide_div_mod_eq]
  simp

theorem testBit_add_low {k x b : ℕ} (hb : b < k) : (x + 2 ^ k).testBit b = x.testBit b := by
  rw [Nat.add_comm]; exact Nat.testBit_two_pow_add_gt hb x

theorem testBit_add_top {k x : ℕ} (hx : x < 2 ^ k) : (x + 2 ^ k).testBit k = true := by
  rw [Nat.add_comm, Nat.testBit_two_pow_add_eq, Nat.testBit_eq_false_of_lt hx]; rfl

def prodW (w0 w1 : ℕ → E) (k b : ℕ) : E := ∏ i ∈ range k, if b.testBit i then w1 i else w0 i

theorem prodW_succ (w0 w1 : ℕ → E) (k b : ℕ) :
    prodW w0 w1 (k + 1) b = prodW w0 w1 k b * if b.testBit k then w1 k else w0 k :=
  prod_range_succ _ k

theorem prodW_congr {w0 w1 v0 v1 : ℕ → E} {k : ℕ} (h0 : ∀ i < k, w0 i = v0 i)
    (h1 : ∀ i < k, w1 i = v1 i) (b : ℕ) : prodW w0 w1 k b = prodW v0 v1 k b :=
  prod_congr rfl fun i hi => by rw [h0 i (mem_range.mp hi), h1 i (mem_range.mp hi)]

theorem prodW_low (w0 w1 : ℕ → E) {k x : ℕ} (hx : x < 2 ^ k) :
    prodW w0 w1 (k + 1) x = prodW w0 w1 k x * w0 k := by
  rw [prodW_succ, Nat.testBit_eq_false_of_lt hx]; rfl

theorem prodW_high (w0 w1 : ℕ → E) {k x : ℕ} (hx : x < 2 ^ k) :
    prodW w0 w1 (k + 1) (x + 2 ^ k) = prodW w0 w1 k x * w1 k := by
  rw [prodW_succ, testBit_add_top hx]
  congr 1
  exact prod_congr rfl fun i hi => by rw [testBit_add_low (mem_range.mp hi)]

theorem sum_range_two_pow_succ (g : ℕ → E) (k : ℕ) :
    ∑ x ∈ range (2 ^ (k + 1)), g x = ∑ x ∈ range (2 ^ k), g x + ∑ x ∈ range (2 ^ k), g (x + 2 ^ k) := by
  rw [pow_succ, mul_two, sum_range_add]
  congr 1
  exact sum_congr rfl fun x _ => by rw [Nat.add_comm]

theorem eqv_congr {n : ℕ} {p q : ℕ → E} (h : ∀ b < n, p b = q b) (j : ℕ) : eqv n p j = eqv n q j :=
  prodW_congr (w0 := fun i => 1 + p i) (v0 := fun i => 1 + q i) (fun i hi => by rw [h i hi]) h j

theorem eqv_succ (r : ℕ → E) (k x : ℕ) :
    eqv (k + 1) r x = eqv k r x * if x.testBit k then r k else 1 + r k :=
  prod_range_succ _ k

theorem eqv_low (r : ℕ → E) {k x : ℕ} (hx : x < 2 ^ k) : eqv (k + 1) r x = eqv k r x * (1 + r k) :=
  prodW_low (fun i => 1 + r i) r hx

theorem eqv_high (r : ℕ → E) {k x : ℕ} (hx : x < 2 ^ k) :
    eqv (k + 1) r (x + 2 ^ k) = eqv k r x * r k :=
  prodW_high (fun i => 1 + r i) r hx

def eqBits (r : ℕ → E) (x : ℕ) : ℕ → E
  | 0 => 1
  | k + 1 => eqBits r x k * if x.testBit k then r k else 1 + r k

theorem eqBits_eq (r : ℕ → E) (x k : ℕ) : eqBits r x k = eqv k r x := by
  induction k with
  | zero => rfl
  | succ k ih => rw [eqBits, ih, eqv_succ]

def eqInnerStep (k : ℕ) (r : E) (t : ℕ → E) (x : ℕ) : ℕ → E :=
  let t1 := Function.update t (x + 2 ^ k) (t x * r)
  Function.update t1 x (t1 x + t1 (x + 2 ^ k))

def eqInner (k : ℕ) (r : E) (t : ℕ → E) : ℕ → ℕ → E
  | 0 => t
  | m + 1 => eqInnerStep k r (eqInner k r t m) m

def eqStart : ℕ → E := fun x => if x = 0 then 1 else 0

def eqOuter (r : ℕ → E) : ℕ → ℕ → E
  | 0 => eqStart
  | k + 1 => eqInner k (r k) (eqOuter r k) (2 ^ k)

theorem eqInnerStep_apply (k : ℕ) (r : E) (t : ℕ → E) (x y : ℕ) :
    eqInnerStep k r t x y =
      if y = x then t x * (1 + r) else if y = x + 2 ^ k then t x * r else t y := by
  unfold eqInnerStep
  by_cases h1 : y = x
  · subst h1; simp [mul_add]
  · by_cases h2 : y = x + 2 ^ k
    · subst h2; simp
    · simp [h1, h2]

theorem eqInner_apply (k : ℕ) (r : E) (t : ℕ → E) {m : ℕ} (hm : m ≤ 2 ^ k) (y : ℕ) :
    eqInner k r t m y = if y < m then t y * (1 + r)
      else if 2 ^ k ≤ y ∧ y < 2 ^ k + m then t (y - 2 ^ k) * r else t y := by
  induction m generalizing y with
  | zero =>
    have : ¬ (2 ^ k ≤ y ∧ y < 2 ^ k + 0) := by omega
    simp only [eqInner, Nat.not_lt_zero, this, if_false]
  | succ m ih =>
    have hm' : m ≤ 2 ^ k := by omega
    have hx : eqInner k r t m m = t m := by
      rw [ih hm', if_neg (by omega), if_neg (by omega)]
    rw [eqInner, eqInnerStep_apply, hx]
    by_cases h1 : y = m
    · rw [if_pos h1, if_pos (by omega), h1]
    · rw [if_neg h1]
      by_cases h2 : y = m + 2 ^ k
      · rw [if_pos h2, if_neg (by omega), if_pos (by omega), h2, Nat.add_sub_cancel]
      · rw [if_neg h2, ih hm']
        by_cases h3 : y < m
        · rw [if_pos h3, if_pos (by omega)]
        · rw [if_neg h3, if_neg (show ¬ y < m + 1 by omega)]
          by_cases h4 : 2 ^ k ≤ y ∧ y < 2 ^ k + m
          · rw [if_pos h4, if_pos (by omega)]
          · rw [if_neg h4, if_neg (by omega)]

theorem eqOuter_apply (r : ℕ → E) (k y : ℕ) :
    eqOuter r k y = if y < 2 ^ k then eqv k r y else 0 := by
  induction k generalizing y with
  | zero =>
    by_cases h : y = 0
    · subst h; simp [eqOuter, eqStart, eqv]
    · simp [eqOuter, eqStart, h]
  | succ k ih =>
    rw [eqOuter, eqInner_apply k _ _ le_rfl]
    by_cases h1 : y < 2 ^ k
    · rw [if_pos h1, ih, if_pos h1, if_pos (by omega), eqv_low r h1]
    · rw [if_neg h1]
      by_cases h2 : y < 2 ^ (k + 1)
      · have h3 : y - 2 ^ k < 2 ^ k := by omega
        rw [if_pos (by omega), if_pos h2, ih, if_pos h3, ← eqv_high r h3,
          Nat.sub_add_cancel (by omega)]
      · rw [if_neg (by omega), if_neg h2, ih, if_neg h1]

def lamDot (lam : ℕ → E) (w : ℕ) : ℕ → E
  | 0 => 0
  | z + 1 => if w.testBit z then lamDot lam w z + lam z else lamDot lam w z

theorem lamDot_eq_sum (lam : ℕ → E) (w m : ℕ) :
    lamDot lam w m = ∑ z ∈ range m, lam z * if w.testBit z then 1 else 0 := by
  induction m with
  | zero => rfl
  | succ m ih => rw [lamDot, sum_range_succ, ih]; split <;> simp

theorem lamDot_64 (lam : ℕ → E) (w : ℕ) :
    lamDot lam w 64 = ∑ z : Fin 64, lam z * Keccak.bitOf w z := by
  rw [lamDot_eq_sum, ← Fin.sum_univ_eq_sum_range (fun z => lam z * if w.testBit z then 1 else 0) 64]
  rfl

def belowLoop (w0 w1 : ℕ → E) (n : ℕ) : ℕ → E × E
  | 0 => (0, 1)
  | k + 1 =>
    (if n.testBit k then w0 k * (belowLoop w0 w1 n k).2 + w1 k * (belowLoop w0 w1 n k).1
      else w0 k * (belowLoop w0 w1 n k).1, (belowLoop w0 w1 n k).2 * (w0 k + w1 k))

theorem belowLoop_all (w0 w1 : ℕ → E) (n k : ℕ) :
    (belowLoop w0 w1 n k).2 = ∑ b ∈ range (2 ^ k), prodW w0 w1 k b := by
  induction k with
  | zero => simp [belowLoop, prodW]
  | succ k ih =>
    rw [sum_range_two_pow_succ, belowLoop]
    dsimp only
    rw [ih, mul_add, sum_mul, sum_mul]
    congr 1
    · exact sum_congr rfl fun x hx => (prodW_low w0 w1 (mem_range.mp hx)).symm
    · exact sum_congr rfl fun x hx => (prodW_high w0 w1 (mem_range.mp hx)).symm

theorem belowLoop_part (w0 w1 : ℕ → E) (n k : ℕ) :
    (belowLoop w0 w1 n k).1 = ∑ b ∈ range (n % 2 ^ k), prodW w0 w1 k b := by
  induction k with
  | zero => simp [belowLoop, Nat.mod_one]
  | succ k ih =>
    have hlt : n % 2 ^ k < 2 ^ k := Nat.mod_lt _ (Nat.two_pow_pos k)
    have hlow : ∀ m ≤ 2 ^ k, ∑ b ∈ range m, prodW w0 w1 (k + 1) b =
        w0 k * ∑ b ∈ range m, prodW w0 w1 k b := fun m hm => by
      rw [mul_sum]
      exact sum_congr rfl fun x hx => by
        rw [prodW_low w0 w1 (lt_of_lt_of_le (mem_range.mp hx) hm), mul_comm]
    have hbit := Nat.testBit_eq_decide_div_mod_eq (x := n) (i := k)
    rw [belowLoop, Nat.mod_pow_succ]
    dsimp only
    by_cases h : n / 2 ^ k % 2 = 1
    · rw [if_pos (by simp [hbit, h]), h, mul_one, Nat.add_comm, sum_range_add, hlow _ le_rfl,
        belowLoop_all, ih, mul_sum (range (n % 2 ^ k))]
      congr 1
      exact sum_congr rfl fun x hx => by
        rw [Nat.add_comm (2 ^ k), prodW_high w0 w1 (lt_trans (mem_range.mp hx) hlt), mul_comm]
    · have h0 : n / 2 ^ k % 2 = 0 := by omega
      rw [if_neg (by simp [hbit, h]), h0, mul_zero, Nat.add_zero, hlow _ hlt.le, ih]

def below (w0 w1 : ℕ → E) (len n : ℕ) : E :=
  if n >>> len = 0 then (belowLoop w0 w1 n len).1 else (belowLoop w0 w1 n len).2

theorem below_eq (w0 w1 : ℕ → E) {len n : ℕ} (h : n ≤ 2 ^ len) :
    below w0 w1 len n = ∑ b ∈ range n, prodW w0 w1 len b := by
  have hp : 0 < 2 ^ len := Nat.two_pow_pos len
  unfold below
  rw [Nat.shiftRight_eq_div_pow]
  rcases h.lt_or_eq with h | h
  · rw [if_pos (Nat.div_eq_of_lt h), belowLoop_part, Nat.mod_eq_of_lt h]
  · rw [if_neg (by rw [h, Nat.div_self hp]; omega), belowLoop_all, h]

def bankSum (w0 w1 : ℕ → E) (len lo hi : ℕ) : E :=
  if hi ≤ lo then 0 else below w0 w1 len hi + below w0 w1 len lo

theorem bankSum_eq [CharP E 2] (w0 w1 : ℕ → E) {len lo hi : ℕ} (h : hi ≤ 2 ^ len) :
    bankSum w0 w1 len lo hi = ∑ b ∈ Ico lo hi, prodW w0 w1 len b := by
  unfold bankSum
  by_cases hle : hi ≤ lo
  · rw [if_pos hle, Ico_eq_empty_of_le hle, sum_empty]
  · have hlo : lo ≤ hi := by omega
    rw [if_neg hle, below_eq _ _ h, below_eq _ _ (hlo.trans h), ← sum_range_add_sum_Ico _ hlo,
      add_right_comm, CharTwo.add_self_eq_zero, zero_add]

theorem clog_of_loop {n k : ℕ} (hlt : ∀ j < k, 2 ^ j < n) (hge : n ≤ 2 ^ k) : k = Nat.clog 2 n := by
  refine le_antisymm ?_ (Nat.clog_le_of_le_pow hge)
  rcases k with _ | k
  · exact Nat.zero_le _
  · exact (Nat.lt_clog_iff_pow_lt (by norm_num)).mpr (hlt k (Nat.lt_succ_self k))

theorem lt_clog_of_loop {n k : ℕ} (h : 2 ^ k < n) : k < Nat.clog 2 n :=
  (Nat.lt_clog_iff_pow_lt (by norm_num)).mpr h

end Refine.Aggregate.Math.Layers
