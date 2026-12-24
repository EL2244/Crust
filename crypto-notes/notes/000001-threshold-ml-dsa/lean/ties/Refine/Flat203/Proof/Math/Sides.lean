import Refine.Flat.Proof.Math.Leaves
import Refine.Flat203.Proof.Registered
/-! # The leaves of the registered form, side by side -/
noncomputable section
namespace Refine.Flat203.Reg
open Finset Aggregate.Iop Refine.Flat
open Aggregate.Flat (cat eqR part planeAt Ext p)
open Aggregate.Registered (Rows record Pub Out)
variable {L : Type} [Field L]

/-- A table that reads the low a bits and the top b bits of its index alone. -/
theorem ext_sides [CharP L 2] (a h b : ℕ) (H : ℕ → L) (T : ℕ → ℕ → L) (q : ℕ → L)
    (e : ∀ j < 2 ^ a, ∀ x < 2 ^ h, ∀ s < 2 ^ b, H (j + 2 ^ a * (x + 2 ^ h * s)) = T s j) :
    ext (a + (h + b)) H q = ∑ s ∈ range (2 ^ b), eqv b (drop (a + h) q) s * ext a (T s) q := by
  rw [Flat.ext, pow_add, sum_split, pow_add, sum_split]
  refine sum_congr rfl fun s hs => ?_
  have : ∀ x ∈ range (2 ^ h), ∑ j ∈ range (2 ^ a), eqv (a + (h + b)) q (j + 2 ^ a * (x + 2 ^ h * s)) * H (j + 2 ^ a * (x + 2 ^ h * s)) =
      eqv h (drop a q) x * (eqv b (drop (a + h) q) s * ext a (T s) q) := fun x hx => by
    rw [Flat.ext, mul_sum, mul_sum]
    refine sum_congr rfl fun j hj => ?_
    rw [eqv_split a _ q (mem_range.1 hj), eqv_split h b _ (mem_range.1 hx), e j (mem_range.1 hj) x (mem_range.1 hx) s (mem_range.1 hs)]
    have : drop h (drop a q) = drop (a + h) q := funext fun k => congrArg q (Nat.add_assoc ..).symm
    rw [this]; ring
  rw [sum_congr rfl this, ← sum_mul, sum_eqv, one_mul]
theorem ext_one [CharP L 2] (a : ℕ) (q : ℕ → L) : ext a (fun _ => 1) q = 1 := by simp only [Flat.ext, mul_one, sum_eqv]
theorem ext_congr {a : ℕ} {H H' : ℕ → L} (q : ℕ → L) (e : ∀ j < 2 ^ a, H j = H' j) : ext a H q = ext a H' q :=
  sum_congr rfl fun j hj => by rw [e j (mem_range.1 hj)]

/-- The leaf at bit k of a record. -/
def recordLeaf (η : ℕ → L) (k : ℕ) : L := ∏ t ∈ range 14, η t ^ record k t
/-- The records fill the first 1,024 leaves of a node of their side. -/
theorem ext_records [CharP L 2] (R q : ℕ → L) : ext 14 (fun j => if j < 1024 then R j else 1) q =
    1 + eqv 4 (drop 10 q) 0 * (1 + ext 10 R q) := by
  have two : (2 : L) = 0 := CharTwo.two_eq_zero
  have := ext_sides 10 0 4 (fun j => if j < 1024 then R j else 1) (fun s j => if s = 0 then R j else 1) q fun j hj x hx s _ => by
    obtain rfl : x = 0 := by omega
    by_cases h : s = 0
    · subst h; simp only [Nat.mul_zero, Nat.add_zero, if_true]; exact if_pos (by omega)
    · rw [if_neg h]; exact if_neg (by omega)
  rw [show (14 : ℕ) = 10 + (0 + 4) from rfl, this, ← add_sum_erase _ _ (mem_range.2 (Nat.two_pow_pos 4))]
  have h1 := sum_eqv (drop 10 q) 4
  rw [← add_sum_erase _ _ (mem_range.2 (Nat.two_pow_pos 4))] at h1
  rw [sum_congr rfl fun s hs => by rw [show (fun j => if s = 0 then R j else 1) = fun _ => (1 : L) from
    funext fun _ => if_neg (ne_of_mem_erase hs), ext_one, mul_one]]
  simp only [if_true, Nat.add_zero]
  linear_combination h1 - eqv 4 (drop 10 q) 0 * two

variable (o : Rows) (η q : ℕ → L)
theorem leaf_at {j x s : ℕ} (hj : j < 2 ^ 14) (hx : x < 2 ^ o.hx) :
    o.leaf (j + 2 ^ 14 * (x + 2 ^ o.hx * s)) = o.power s x (j / 64) (j % 64) ∧
      (j + 2 ^ 14 * (x + 2 ^ o.hx * s)) / 2 ^ (o.hx + 14) = s := by
  have h0 := Nat.two_pow_pos o.hx
  have e1 : (j + 2 ^ 14 * (x + 2 ^ o.hx * s)) / 2 ^ 14 = x + 2 ^ o.hx * s := by omega
  have e2 : (j + 2 ^ 14 * (x + 2 ^ o.hx * s)) / 2 ^ (o.hx + 14) = s := by
    rw [Nat.add_comm o.hx, pow_add, ← Nat.div_div_eq_div_mul, e1, Nat.add_mul_div_left _ _ h0, Nat.div_eq_of_lt hx, Nat.zero_add]
  refine ⟨?_, e2⟩
  rw [Rows.leaf, e1, e2, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx]
  congr 1 <;> omega
theorem below_iff {l k m : ℕ} (hm : 0 < m) : l < k * m ↔ l / m < k := (Nat.div_lt_iff_lt_mul hm).symm

theorem ext_first [CharP L 2] : ext (o.hx + 16) (o.first η) q = 1 +
    eqv 2 (drop (o.hx + 14) q) 0 * (1 + ext 14 (fun j => Rows.raise η 0 9 (o.planes j)) q) +
    eqv 2 (drop (o.hx + 14) q) 2 * (eqv 4 (drop 10 q) 0 * (1 + ext 10 (recordLeaf η) q)) := by
  have two : (2 : L) = 0 := CharTwo.two_eq_zero
  have := ext_sides 14 o.hx 2 (o.first η) (fun s j => if s = 0 then Rows.raise η 0 9 (o.planes j) else
      if s = 2 then (if j < 1024 then recordLeaf η j else 1) else 1) q fun j hj x hx s hs => by
    obtain ⟨e1, e2⟩ := leaf_at o (s := s) hj hx
    have h0 := Nat.two_pow_pos (o.hx + 14)
    have b1 := below_iff (l := j + 2 ^ 14 * (x + 2 ^ o.hx * s)) (k := 1) h0
    have b2 := below_iff (l := j + 2 ^ 14 * (x + 2 ^ o.hx * s)) (k := 2) h0
    rw [Nat.one_mul, e2] at b1
    rw [e2] at b2
    rw [Rows.first, e1]
    obtain rfl | rfl | rfl | rfl : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 := by omega
    · rw [if_pos (b1.2 (by omega)), if_pos rfl]
      exact congrArg _ (funext fun t => by rw [Rows.power, if_pos rfl, Nat.div_add_mod])
    · rw [if_neg (by omega), if_pos (b2.2 (by omega))]; rfl
    · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl]
      split
      · refine prod_congr rfl fun t _ => ?_
        rw [Nat.zero_add, Rows.power, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega), Nat.mod_add_div]
      · refine prod_eq_one fun t _ => ?_
        rw [Rows.power, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), pow_zero]
    · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
      refine prod_eq_one fun t _ => ?_
      rw [Rows.power, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), pow_zero]
  have h1 := sum_eqv (drop (o.hx + 14) q) 2
  rw [show o.hx + 16 = 14 + (o.hx + 2) by omega, this, Nat.add_comm 14 o.hx]
  simp only [show 2 ^ 2 = 4 from rfl, sum_range_succ, sum_range_zero, zero_add, if_true, reduceIte, OfNat.ofNat_ne_zero,
    one_ne_zero, Nat.reduceEqDiff, ext_one, ext_records] at h1 ⊢
  linear_combination h1 - eqv 2 (drop (o.hx + 14) q) 0 * two
theorem ext_second [CharP L 2] : ext (o.hx + 16) (o.second η) q = 1 +
    eqv 2 (drop (o.hx + 14) q) 0 * (1 + ext 14 (fun j => Rows.raise η 9 5 (o.planes j)) q) := by
  have two : (2 : L) = 0 := CharTwo.two_eq_zero
  have := ext_sides 14 o.hx 2 (o.second η) (fun s j => if s = 0 then Rows.raise η 9 5 (o.planes j) else 1) q
    fun j hj x hx s hs => by
    obtain ⟨e1, e2⟩ := leaf_at o (s := s) hj hx
    have b1 := below_iff (l := j + 2 ^ 14 * (x + 2 ^ o.hx * s)) (k := 1) (Nat.two_pow_pos (o.hx + 14))
    rw [Nat.one_mul, e2] at b1
    rw [Rows.second, e1]
    split
    · obtain rfl : s = 0 := by omega
      rw [if_pos rfl]
      exact congrArg _ (funext fun t => by rw [Rows.power, if_pos rfl, Nat.div_add_mod])
    · rw [if_neg (by omega)]
  have h1 := sum_eqv (drop (o.hx + 14) q) 2
  rw [show o.hx + 16 = 14 + (o.hx + 2) by omega, this, Nat.add_comm 14 o.hx]
  simp only [show 2 ^ 2 = 4 from rfl, sum_range_succ, sum_range_zero, zero_add, if_true, reduceIte, OfNat.ofNat_ne_zero,
    one_ne_zero, ext_one] at h1 ⊢
  linear_combination h1 - eqv 2 (drop (o.hx + 14) q) 0 * two

/-! ## The planes -/

/-- The segment and the weight of a plane over F. -/
def ringPart (π : ℕ) : Option (ℕ × ℕ) := if π < 252 then part π else some (12, 2 ^ (π - 252))
theorem listed_ring : listed part 256 ++ (List.range 4).map (fun d => (252 + d, 12, 2 ^ d)) = listed ringPart 256 := by
  decide +kernel
theorem parts_ring : ∀ x ∈ listed ringPart 256, x.1 < 2 ^ 8 ∧ x.2.1 < 13 := by decide +kernel

variable {F G : Type} [CommRing F] [CommRing G] [Algebra (ZMod 8380417) F] [Algebra (ZMod p) G] (A : Ext F) (B : Ext G)
  (P : Pub) (u : Aggregate.Registered.Mid F G)
/-- The entries in use. -/
def inUse : ℕ := 16 * ((P.slots + 2 ^ (P.n - 2) - 1) / 2 ^ (P.n - 2))
theorem inUse_le (hn : 2 ≤ P.n) (hs : P.slots ≤ 2 ^ P.n) : inUse P ≤ 2 ^ (2 + 4) := by
  have e : 2 ^ P.n = 2 ^ (P.n - 2) * 4 := by rw [show (4 : ℕ) = 2 ^ 2 from rfl, ← pow_add]; congr 1; omega
  have h0 := Nat.two_pow_pos (P.n - 2)
  have : (P.slots + 2 ^ (P.n - 2) - 1) / 2 ^ (P.n - 2) < 5 := Nat.div_lt_of_lt_mul (by omega)
  rw [inUse]
  omega
theorem raise_mul {R : Type} (A : Ext R) (c w : ℕ) (f : R) {g : ℕ → ℕ} (h : ∀ t < A.d, g (c + t) = w * A.coord f t) :
    Rows.raise η c A.d g = baseOf A η c f ^ w := by
  rw [Rows.raise, baseOf, ← prod_pow]
  exact prod_congr rfl fun t ht => by rw [h t (mem_range.1 ht), ← pow_mul, Nat.mul_comm]
theorem raise_zero (c n : ℕ) {g : ℕ → ℕ} (h : ∀ t < n, g (c + t) = 0) : Rows.raise η c n g = 1 :=
  prod_eq_one fun t ht => by rw [h t (mem_range.1 ht), pow_zero]
theorem raise_ring (hA : A.d = 9) : (fun j => Rows.raise η 0 9 (P.onSlots A B u j)) = leafTable 2 (inUse P) ringPart
    fun m x => baseOf A η 0 (u.weight m * eqR 6 (cat 4 u.xu fun k => u.xs (P.n - 2 + k)) x) := by
  funext i
  unfold leafTable
  rw [← hA]
  split
  · rename_i hx
    cases hp : ringPart (i % 4 + 4 * (i / 2 ^ (2 + 6))) with
    | none =>
      refine raise_zero η 0 _ fun t ht => ?_
      have hp' : (if i % 4 + 4 * (i / 256) < 252 then part (i % 4 + 4 * (i / 256)) else some (12, 2 ^ (i % 4 + 4 * (i / 256) - 252))) = none := hp
      simp only [Pub.onSlots, Nat.zero_add, if_pos (hA ▸ ht : t < 9), hp']
      exact if_pos hx
    | some a =>
      refine raise_mul η A 0 _ _ fun t ht => ?_
      have hp' : (if i % 4 + 4 * (i / 256) < 252 then part (i % 4 + 4 * (i / 256)) else some (12, 2 ^ (i % 4 + 4 * (i / 256) - 252))) = some a := hp
      simp only [Pub.onSlots, Nat.zero_add, if_pos (hA ▸ ht : t < 9), hp']
      exact if_pos hx
  · rename_i hx
    exact raise_zero η 0 _ fun t _ => if_neg hx
theorem raise_digest (hB : B.d = 5) : (fun j => Rows.raise η 9 5 (P.onSlots A B u j)) = leafTable 2 (inUse P) (digitPart 108 P.cut.bd)
    fun m x => baseOf B η 9 (eqR (4 + P.cut.lc) u.yg m * eqR 6 (cat 4 u.yu fun k => u.ys (P.n - 2 + k)) x) := by
  funext i
  unfold leafTable digitPart
  rw [← hB]
  split
  · rename_i hx
    cases hp : (List.range 108).find? fun j => planeAt j = i % 4 + 4 * (i / 2 ^ (2 + 6)) with
    | none =>
      have hp' : ((List.range 108).find? fun j => planeAt j = i % 4 + 4 * (i / 256)) = none := hp
      refine raise_zero η _ _ fun t _ => ?_
      simp only [Pub.onSlots, if_neg (Nat.le_add_right 9 t).not_gt, hp']
      exact if_pos hx
    | some a =>
      have hp' : ((List.range 108).find? fun j => planeAt j = i % 4 + 4 * (i / 256)) = some a := hp
      refine raise_mul η B _ _ _ fun t _ => ?_
      simp only [Pub.onSlots, if_neg (Nat.le_add_right 9 t).not_gt, hp', Nat.add_sub_cancel_left]
      exact if_pos hx
  · rename_i hx
    exact raise_zero η _ _ fun t _ => if_neg hx

/-! ## The records -/

/-- The place and the bits of the remainder and of the quotient for generator t, and its modulus. -/
def remAt (t : ℕ) : ℕ × ℕ := if t < 9 then (23 * t, 23) else (207 + 41 * (t - 9), 41)
@[inherit_doc remAt]
def quoAt (t : ℕ) : ℕ × ℕ := if t < 9 then (448 + 35 * t, 35) else (763 + 26 * (t - 9), 26)
@[inherit_doc remAt]
def modAt (t : ℕ) : ℕ := if t < 9 then 8380417 else p
theorem record_eq (k t : ℕ) : record k t = if (remAt t).1 ≤ k ∧ k < (remAt t).1 + (remAt t).2 then 2 ^ (k - (remAt t).1)
    else if (quoAt t).1 ≤ k ∧ k < (quoAt t).1 + (quoAt t).2 then modAt t * 2 ^ (k - (quoAt t).1) else 0 := by
  unfold record remAt quoAt modAt
  split <;> rfl
/-- The fields of two generators do not meet. -/
theorem record_apart {k t t' : ℕ} (ht : t < 14) (h' : t' < t) (h : (remAt t).1 ≤ k ∧ k < (remAt t).1 + (remAt t).2 ∨
    (quoAt t).1 ≤ k ∧ k < (quoAt t).1 + (quoAt t).2) : record k t' = 0 := by
  rw [record_eq, if_neg, if_neg] <;> unfold remAt quoAt at * <;> split_ifs at * <;> simp only at * <;> omega
theorem fields_fit {t : ℕ} (ht : t < 14) : (remAt t).1 + (remAt t).2 ≤ 448 ∧ 448 ≤ (quoAt t).1 ∧ (quoAt t).1 + (quoAt t).2 ≤ 1024 := by
  unfold remAt quoAt; split_ifs <;> simp only <;> omega

end Refine.Flat203.Reg
