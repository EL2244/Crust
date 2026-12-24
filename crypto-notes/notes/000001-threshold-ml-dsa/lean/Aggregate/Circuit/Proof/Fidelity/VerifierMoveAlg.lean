import Aggregate.Outer.Statement.Constraints
import Aggregate.Outer.Statement.MessageClaim
open Aggregate.Iop.ClaimFold

open Finset

namespace Aggregate.Iop.Fidelity.Move

open Aggregate.Iop.ClaimFold Aggregate.Iop.MessageClaim

variable {E : Type} [Field E]

def xt (n : ℕ) (p F : ℕ → E) : E := ∑ j ∈ range (2 ^ n), eqv n p j * F j

theorem eqv_congr' {n : ℕ} {p q : ℕ → E} (h : ∀ k < n, p k = q k) (j : ℕ) : eqv n p j = eqv n q j :=
  prod_congr rfl fun k hk => by rw [h k (mem_range.1 hk)]

theorem ex_congr {n : ℕ} {p q F G : ℕ → E} (hp : ∀ k < n, p k = q k) (h : ∀ j < 2 ^ n, F j = G j) :
    xt n p F = xt n q G :=
  sum_congr rfl fun j hj => by rw [eqv_congr' hp, h j (mem_range.1 hj)]

theorem ex_right {n : ℕ} {p F G : ℕ → E} (h : ∀ j < 2 ^ n, F j = G j) : xt n p F = xt n p G :=
  ex_congr (fun _ _ => rfl) h

theorem sum_split (A B : ℕ) (f : ℕ → E) :
    ∑ c ∈ range (A * B), f c = ∑ b ∈ range B, ∑ a ∈ range A, f (a + A * b) := by
  induction B with
  | zero => simp
  | succ B ih =>
    rw [Nat.mul_succ, sum_range_add, ih, sum_range_succ]
    simp only [add_comm]

theorem eqv_split (m n : ℕ) (p : ℕ → E) {a : ℕ} (ha : a < 2 ^ m) (b : ℕ) :
    eqv (m + n) p (a + 2 ^ m * b) = eqv m p a * eqv n (drop m p) b := by
  rw [eqv, prod_range_add, add_comm a]
  congr 1
  · exact prod_congr rfl fun k hk => by rw [Nat.testBit_two_pow_mul_add _ ha, if_pos (mem_range.1 hk)]
  · exact prod_congr rfl fun k _ => by
      rw [Nat.testBit_two_pow_mul_add _ ha, if_neg (show ¬ m + k < m by omega), Nat.add_sub_cancel_left]; rfl

theorem ex_split (m n : ℕ) (p F : ℕ → E) :
    xt (m + n) p F = xt m p fun a => xt n (drop m p) fun b => F (a + 2 ^ m * b) := by
  unfold xt
  rw [pow_add, sum_split, sum_comm]
  refine sum_congr rfl fun a ha => ?_
  dsimp only
  rw [mul_sum]
  exact sum_congr rfl fun b _ => by rw [eqv_split m n p (mem_range.1 ha), mul_assoc]

theorem ex_comm (m n : ℕ) (p q : ℕ → E) (F : ℕ → ℕ → E) :
    (xt m p fun a => xt n q fun b => F a b) = xt n q fun b => xt m p fun a => F a b := by
  simp only [xt, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun b _ => sum_congr rfl fun a _ => by ring

theorem ex_add (n : ℕ) (p F G : ℕ → E) : (xt n p fun j => F j + G j) = xt n p F + xt n p G := by
  simp only [xt, mul_add, sum_add_distrib]

theorem ex_mul (n : ℕ) (p F : ℕ → E) (c : E) : (xt n p fun j => c * F j) = c * xt n p F := by
  simp only [xt, mul_sum]; exact sum_congr rfl fun j _ => by ring

theorem ex_nil (n : ℕ) (p : ℕ → E) : (xt n p fun _ => 0) = 0 := by simp [xt]

theorem ex_ite {n a : ℕ} (ha : a < 2 ^ n) (p F : ℕ → E) :
    (xt n p fun j => if a = j then F j else 0) = eqv n p a * F a := by
  simp only [xt, mul_ite, mul_zero]
  rw [sum_ite_eq, if_pos (mem_range.2 ha)]

theorem ex_one (p F : ℕ → E) : xt 1 p F = (1 + p 0) * F 0 + p 0 * F 1 := by
  simp [xt, eqv, sum_range_succ]

variable [CharP E 2]

theorem ex_bits {n t : ℕ} (ht : t < 2 ^ n) {p : ℕ → E} (hp : ∀ k < n, p k = bits t k) (F : ℕ → E) :
    xt n p F = F t := by
  rw [xt, sum_eq_single t]
  · rw [eqv, prod_eq_one, one_mul]
    intro k hk
    rw [hp k (mem_range.1 hk), bits, ClaimFold.bit]
    cases t.testBit k <;> simp
  · intro j hj hne
    obtain ⟨k, hk⟩ : ∃ k, j.testBit k ≠ t.testBit k := by
      by_contra h
      exact hne (Nat.eq_of_testBit_eq fun k => by_contra fun h' => h ⟨k, h'⟩)
    have hkn : k < n := by
      by_contra h
      have h2 : 2 ^ n ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) (by omega)
      exact hk (by rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (mem_range.1 hj) h2),
        Nat.testBit_lt_two_pow (lt_of_lt_of_le ht h2)])
    rw [eqv, prod_eq_zero (mem_range.2 hkn), zero_mul]
    rw [hp k hkn, bits, ClaimFold.bit]
    revert hk
    cases j.testBit k <;> cases t.testBit k <;> simp [CharTwo.add_self_eq_zero]
  · exact fun h => absurd (mem_range.2 ht) h

theorem ex_zero {n : ℕ} {p : ℕ → E} (hp : ∀ k < n, p k = 0) (F : ℕ → E) : xt n p F = F 0 :=
  ex_bits (by positivity) (fun k hk => by simp [hp k hk, bits, ClaimFold.bit]) F

theorem ex_pad {n N : ℕ} (h : n ≤ N) {p : ℕ → E} (hp : ∀ k, n ≤ k → k < N → p k = 0) (F : ℕ → E) :
    xt N p F = xt n p F := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [ex_split]
  exact ex_right fun a _ => by
    rw [ex_zero (p := drop n p) fun k hk => hp (n + k) (by omega) (by omega)]; simp

theorem ex_padded {n N : ℕ} (h : n ≤ N) (p F : ℕ → E) : xt N (pad n p) F = xt n (pad n p) F :=
  ex_pad h (fun _ hk _ => if_neg (by omega)) F

theorem eqOn_point (MU M : ℕ) (col row sel ty : ℕ → E) (a : Entry E) :
    eqOn univ (point MU M col row sel ty) (fun k => ClaimFold.bit (place MU M a k)) =
      eqv 4 ty a.ty * (eqv 2 sel a.sel * (eqv M row a.x * eqv MU col a.y)) := by
  have one (x : E) (b : Bool) : 1 + x + ClaimFold.bit b = if b then x else 1 + x := by
    cases b
    · simp [ClaimFold.bit]
    · simp only [ClaimFold.bit, if_true]; linear_combination (CharTwo.add_self_eq_zero (1 : E))
  let f : ℕ → E := fun k =>
    if k < MU then (if a.y.testBit k then col k else 1 + col k)
    else if k < MU + M then (if a.x.testBit (k - MU) then row (k - MU) else 1 + row (k - MU))
    else if k < MU + M + 2 then
      (if a.sel.testBit (k - (MU + M)) then sel (k - (MU + M)) else 1 + sel (k - (MU + M)))
    else if a.ty.testBit (k - (MU + M + 2)) then ty (k - (MU + M + 2)) else 1 + ty (k - (MU + M + 2))
  have e : eqOn univ (point MU M col row sel ty) (fun k => ClaimFold.bit (place MU M a k)) =
      ∏ k ∈ range (MU + M + 2 + 4), f k := by
    rw [eqOn, ← Fin.prod_univ_eq_prod_range f (MU + M + 6)]
    refine prod_congr rfl fun k _ => ?_
    rw [one]; simp only [f, point, place]; split_ifs <;> simp_all
  rw [e, prod_range_add, prod_range_add, prod_range_add]
  have h1 : ∏ k ∈ range MU, f k = eqv MU col a.y :=
    prod_congr rfl fun k hk => by simp only [f, if_pos (mem_range.1 hk)]
  have h2 : ∏ k ∈ range M, f (MU + k) = eqv M row a.x := prod_congr rfl fun k hk => by
    have := mem_range.1 hk
    simp only [f]; rw [if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel_left]
  have h3 : ∏ k ∈ range 2, f (MU + M + k) = eqv 2 sel a.sel := prod_congr rfl fun k hk => by
    have := mem_range.1 hk
    simp only [f]; rw [if_neg (by omega), if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel_left]
  have h4 : ∏ k ∈ range 4, f (MU + M + 2 + k) = eqv 4 ty a.ty := prod_congr rfl fun k _ => by
    simp only [f]; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), Nat.add_sub_cancel_left]
  rw [h1, h2, h3, h4]; ring

theorem entrySum_point (MU M : ℕ) (col row sel ty : ℕ → E) (key : List (Entry E))
    (h : ∀ a ∈ key, a.ty < 16 ∧ a.sel < 4 ∧ a.x < 2 ^ M ∧ a.y < 2 ^ MU) :
    entrySum MU M key (point MU M col row sel ty) =
      xt 4 ty fun t => xt 2 sel fun s => xt M row fun x => xt MU col fun y =>
        ((key.filter fun a => a.ty = t ∧ a.sel = s ∧ a.x = x ∧ a.y = y).map (·.e)).sum := by
  induction key with
  | nil => simp [entrySum, ex_nil]
  | cons a key ih =>
    obtain ⟨h1, h2, h3, h4⟩ := h a (by simp)
    have step (t s x y : ℕ) : (((a :: key).filter fun a => a.ty = t ∧ a.sel = s ∧ a.x = x ∧ a.y = y).map
        (·.e)).sum = (if a.ty = t then if a.sel = s then if a.x = x then if a.y = y then a.e
          else 0 else 0 else 0 else 0) +
        ((key.filter fun a => a.ty = t ∧ a.sel = s ∧ a.x = x ∧ a.y = y).map (·.e)).sum := by
      rw [List.filter_cons]; split_ifs <;> simp_all
    have out (n : ℕ) (p : ℕ → E) (c : Prop) [Decidable c] (F : ℕ → E) :
        (xt n p fun j => if c then F j else 0) = if c then xt n p F else 0 := by
      split_ifs <;> simp [ex_nil]
    simp only [step, ex_add, out]
    rw [← ih fun b hb => h b (by simp [hb]), ex_ite (n := 4) h1, ex_ite (n := 2) h2, ex_ite h3, ex_ite h4]
    simp only [entrySum, List.map_cons, List.sum_cons, eqOn_point]; ring

theorem rows_table {M : ℕ} (hM : 18 ≤ M) (zc F : ℕ → E) :
    (xt 2 (selOf zc) fun s => xt M (pad 18 (rowOf zc)) fun x => F (x % 16 + 16 * s + 64 * (x / 16))) =
      xt 20 zc F := by
  have r : xt 20 zc F = xt 4 zc fun a => xt 2 (drop 4 zc) fun s => xt 14 (drop 2 (drop 4 zc)) fun d =>
      F (a + 2 ^ 4 * (s + 2 ^ 2 * d)) := by
    rw [show 20 = 4 + 16 from rfl, ex_split]
    exact ex_right fun a _ => ex_split 2 14 _ _
  rw [r, ex_comm 4 2]
  refine ex_congr (fun _ _ => rfl) fun s _ => ?_
  refine (ex_padded hM _ _).trans ((ex_split 4 14 _ _).trans ?_)
  refine ex_congr (fun k hk => by simp [pad, rowOf, hk, show k < 18 by omega]) fun a ha => ?_
  refine ex_congr (fun k hk => ?_) fun d _ => congrArg F (by omega)
  simp only [drop, pad, rowOf]
  rw [if_pos (by omega), if_neg (by omega)]; exact congrArg zc (by omega)

theorem rows_wire {M n : ℕ} (hM : 18 ≤ M) (hn : n ≤ 19) (R row sel F : ℕ → E)
    (hR : ∀ k, n ≤ k → R k = 0) (hs : ∀ k < 2, sel k = R (4 + k))
    (hr : ∀ k, row k = if k < 4 then R k else if k = 4 then 0 else R (k + 1)) :
    (xt 2 sel fun s => xt M (pad 18 row) fun x =>
      if x.testBit 4 then 0 else F (x % 16 + 16 * s + 64 * (x / 32))) = xt n R F := by
  have r : xt 19 R F = xt 4 R fun a => xt 2 (drop 4 R) fun s => xt 13 (drop 2 (drop 4 R)) fun d =>
      F (a + 2 ^ 4 * (s + 2 ^ 2 * d)) := by
    rw [show 19 = 4 + 15 from rfl, ex_split]
    exact ex_right fun a _ => ex_split 2 13 _ _
  rw [← ex_pad hn fun k h _ => hR k h, r, ex_comm 4 2]
  refine ex_congr hs fun s _ => ?_
  refine (ex_padded hM _ _).trans ((ex_split 4 14 _ _).trans ?_)
  refine ex_congr (fun k hk => by simp [pad, hr, hk, show k < 18 by omega]) fun a ha => ?_
  refine (ex_split 1 13 _ _).trans ((ex_zero (fun k hk => by
    obtain rfl : k = 0 := by omega
    simp [drop, pad, hr]) _).trans ?_)
  refine ex_congr (fun k hk => ?_) fun d _ => ?_
  · simp only [drop, pad, hr]
    rw [if_pos (by omega), if_neg (by omega), if_neg (by omega)]; exact congrArg R (by omega)
  · rw [if_neg (by rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq]; omega)]
    exact congrArg F (by omega)

omit [CharP E 2] in
theorem ex_swap (a b : ℕ) (p q F : ℕ → E) (h : ∀ k < a + b, q k = if k < b then p (a + k) else p (k - b)) :
    (xt (b + a) q fun r => F (r / 2 ^ b + 2 ^ a * (r % 2 ^ b))) = xt (a + b) p F := by
  rw [ex_split, ex_split, ex_comm]
  refine ex_congr (fun k hk => ?_) fun x _ => ex_congr (fun k hk => ?_) fun y hy => ?_
  · rw [drop, h _ (by omega), if_neg (by omega), Nat.add_sub_cancel_left]
  · rw [drop, h _ (by omega), if_pos hk]
  · rw [Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hy, zero_add,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hy]

omit [CharP E 2] in
theorem ex_beta (lm d : ℕ) (p q F : ℕ → E)
    (h : ∀ k < lm + 3 + d, q k = if k < 3 then p (lm + k) else if k < lm + 3 then p (k - 3) else p k) :
    (xt (lm + 3 + d) q fun y =>
      F (y / 8 % 2 ^ lm + 2 ^ lm * (y % 8) + 2 ^ (lm + 3) * (y / 2 ^ (lm + 3)))) = xt (lm + 3 + d) p F := by
  rw [ex_split, ex_split (lm + 3), ← ex_swap lm 3 p q _ fun k hk => by
    rw [h k (by omega)]; split_ifs <;> rfl, add_comm 3 lm]
  refine ex_right fun a ha => ex_congr (fun k hk => ?_) fun b _ => congrArg F ?_
  · rw [drop, drop, h _ (by omega), if_neg (by omega), if_neg (by omega)]
  · have e : 2 ^ (lm + 3) = 8 * 2 ^ lm := by ring
    have h1 : (a + 2 ^ (lm + 3) * b) / 2 ^ (lm + 3) = b := by
      rw [Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt ha, zero_add]
    have h2 : (a + 2 ^ (lm + 3) * b) % 8 = a % 8 := by rw [e, mul_assoc, Nat.add_mul_mod_self_left]
    have h3 : (a + 2 ^ (lm + 3) * b) / 8 % 2 ^ lm = a / 8 := by
      rw [e, mul_assoc, Nat.add_mul_div_left _ _ (by omega), Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt (by omega)]
    rw [h1, h2, h3]; rfl

end Aggregate.Iop.Fidelity.Move
