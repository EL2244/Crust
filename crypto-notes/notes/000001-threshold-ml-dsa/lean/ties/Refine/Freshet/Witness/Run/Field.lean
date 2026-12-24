import Refine.Freshet.Witness.Run.Strings
import Refine.Freshet.Witness.Calls.Bodies
/-! # The lock's field on natural numbers

A number holds an element as its 26 bytes do, with 23 bits for each of the nine words. -/
noncomputable section
namespace Refine.Freshet.Run
open Common Rust Spec Finset
open Fips204.Twin hiding cut first
open Fips204.Pack (joined)
open Refine.RangeKeys.Spec (Vals cut lagrange points)
open Refine.QuorumLock (elem elemBytes)

def sumN (n : ℕ) (f : ℕ → ℕ) : ℕ := n.rec 0 fun i r => Nat.add r (f i)
theorem sumN_eq (n : ℕ) (f : ℕ → ℕ) : sumN n f = ∑ i ∈ range n, f i := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sum_range_succ, ← ih]; rfl
theorem joined_dig (c N m : ℕ) : joined c (dig c N) m = N % 2 ^ (c * m) := by
  induction m with
  | zero => simp [joined, Nat.mod_one]
  | succ m ih => rw [Fips204.Pack.joined_succ, ih, dig_eq, mul_add, mul_one, pow_add, Nat.mod_mul, mul_comm (2 ^ _)]
/-- The number is the one form of its element. -/
def canon (N : ℕ) : Bool := allN 9 (fun k => Nat.blt (dig 23 N k) 8380417) && Nat.blt N (Nat.pow 2 207)
def mkE (f : ℕ → ℕ) : ℕ := mk 23 (fun k => Nat.mod (f k) 8380417) 9
theorem dig_mkE (f : ℕ → ℕ) {k : ℕ} (h : k < 9) : dig 23 (mkE f) k = f k % 8380417 := by
  rw [dig_eq, mkE, mk_eq]
  exact Fips204.joined_digit (v := fun x => Nat.mod (f x) 8380417) (fun i _ => (Nat.mod_lt _ (by decide)).trans (by decide)) h
theorem canon_mkE (f : ℕ → ℕ) : canon (mkE f) = true := by
  rw [canon, Bool.and_eq_true, allN_iff, Nat.blt_eq]
  refine ⟨fun k hk => by rw [dig_mkE f hk, Nat.blt_eq]; exact Nat.mod_lt _ (by decide), ?_⟩
  rw [mkE, mk_eq]
  exact Fips204.joined_lt (v := fun x => Nat.mod (f x) 8380417) 9 fun i _ => (Nat.mod_lt _ (by decide)).trans (by decide)
def encT (N : ℕ) : Bytes := now N (le 26)
/-- The sum of the first n elements of l under the weights w. -/
def lin (n : ℕ) (l : List ℕ) (w : ℕ → ℕ) : ℕ := mkE fun k => sumN n fun b => Nat.mul (dig 23 l[b]! k) (w b)
/-- c + a b. -/
def mulAdd (c a b : ℕ) : ℕ := now a fun a => now b fun b => mkE fun k => Nat.add (dig 23 c k) (sumN 9 fun i =>
  Nat.mul (dig 23 a i) (cond (Nat.ble i k) (dig 23 b (k - i)) (Nat.mul 10 (dig 23 b (k + 9 - i)))))
/-- The weights from the points 1, 2 and 3 to x. -/
def wts (x : ℕ) : List ℕ := [(x + 8380415) * (x + 8380414) * 4190209 % 8380417, (x + 8380416) * (x + 8380414) * 8380416 % 8380417,
  (x + 8380416) * (x + 8380415) * 4190209 % 8380417]
theorem lagrange_eq (x : ℕ) : lagrange (points [1, 2, 3]) x = (wts x).map Nat.cast := by
  have i1 : ((1 - 2) * (1 - 3) : Fq)⁻¹ = 4190209 := ZMod.inv_eq_of_mul_eq_one _ _ _ (by decide +kernel)
  have i2 : ((2 - 1) * (2 - 3) : Fq)⁻¹ = 8380416 := ZMod.inv_eq_of_mul_eq_one _ _ _ (by decide +kernel)
  have i3 : ((3 - 1) * (3 - 2) : Fq)⁻¹ = 4190209 := ZMod.inv_eq_of_mul_eq_one _ _ _ (by decide +kernel)
  have z : (8380417 : Fq) = 0 := by decide +kernel
  have r0 : (range 3).erase 0 = {1, 2} := by decide
  have r1 : (range 3).erase 1 = {0, 2} := by decide
  have r2 : (range 3).erase 2 = {0, 1} := by decide
  simp only [lagrange, points, wts, List.map_cons, List.map_nil, List.length_cons, List.length_nil, List.range_succ, List.range_zero,
    List.nil_append, List.cons_append, zero_add, Nat.reduceAdd, r0, r1, r2, prod_pair (show 1 ≠ 2 by decide),
    prod_pair (show 0 ≠ 2 by decide), prod_pair (show 0 ≠ 1 by decide), List.getElem!_cons_zero, List.getElem!_cons_succ,
    Nat.cast_ofNat, Nat.cast_one, i1, i2, i3, ZMod.natCast_mod]
  push_cast
  refine congrArg₂ _ ?_ (congrArg₂ _ ?_ (congrArg₂ _ ?_ rfl))
  · linear_combination (-(2 * x + 8380412) * 4190209 : Fq) * z
  · linear_combination (-(2 * x + 8380413) * 8380416 : Fq) * z
  · linear_combination (-(2 * x + 8380414) * 4190209 : Fq) * z
def acrossT (c : List ℕ) (x : ℕ) : ℕ := force (wts x) fun w => lin 3 c (w[·]!)
def atT (p : List ℕ) (i : ℕ) : ℕ := lin 2 p (i ^ ·)
/-- The n elements from place a on. -/
def pieces (X a n : ℕ) : List ℕ := (List.range n).map fun j => piece X (a + 26 * j) 26

variable [Lock]
def el (N : ℕ) : F := ∑ k ∈ range 9, (dig 23 N k : F) * U ^ k
def els (l : List ℕ) : List F := l.map el
theorem el_mkE (f : ℕ → ℕ) : el (mkE f) = ∑ k ∈ range 9, (f k : F) * U ^ k :=
  sum_congr rfl fun k hk => by rw [dig_mkE f (mem_range.1 hk), Lock.root.cast (Nat.mod_modEq _ _)]
theorem els_get (l : List ℕ) (k : ℕ) : (els l)[k]! = el l[k]! := by
  by_cases h : k < l.length
  · simp [els, h]
  · rw [getElem!_neg (els l) k (by simpa [els] using h), getElem!_neg l k h]
    exact (sum_eq_zero fun k _ => by simp [dig_eq]).symm
theorem enc_el {N : ℕ} (h : canon N = true) : enc (el N) = encT N := by
  rw [canon, Bool.and_eq_true, allN_iff, Nat.blt_eq] at h
  let v (k : Fin 9) : Fin 8380417 := ⟨dig 23 N k, Nat.blt_eq.mp (h.1 k k.isLt)⟩
  have e (k : ℕ) (hk : k ∈ range 9) : (wordsOf v).val[k]!.val = dig 23 N k := wordsOf_val v ⟨k, mem_range.1 hk⟩
  rw [show el N = elem U (wordsOf v) from sum_congr rfl fun k hk => by rw [e k hk], enc_elem (wordsOf_reduced v), encT, now_eq,
    elemBytes, List.map_singleton, List.flatten_singleton, sum_congr rfl fun k hk => by rw [e k hk]]
  exact congrArg _ ((joined_dig 23 N 9).trans (Nat.mod_eq_of_lt h.2))
theorem encs_els {l : List ℕ} (h : l.all canon = true) : encs (els l) = l.flatMap encT := by
  rw [encs, els, List.flatMap_map]
  exact List.flatMap_congr fun N hN => enc_el (List.all_eq_true.1 h N hN)
theorem el_lin (n : ℕ) (l : List ℕ) (w : ℕ → ℕ) : el (lin n l w) = ∑ b ∈ range n, (els l)[b]! * (w b : F) := by
  rw [lin, el_mkE]
  simp only [sumN_eq, els_get, el, Nat.mul_eq, Nat.cast_sum, Nat.cast_mul, sum_mul]
  exact sum_comm.trans (sum_congr rfl fun b _ => sum_congr rfl fun k _ => by ring)
theorem el_mulAdd (c a b : ℕ) : el (mulAdd c a b) = el c + el a * el b := by
  rw [mulAdd, now_eq, now_eq, el_mkE]
  simp only [sumN_eq, el, sum_range_succ, range_zero, sum_empty, Nat.ble, cond, Nat.add_eq, Nat.mul_eq,
    Nat.reduceSub, Nat.reduceAdd]
  generalize dig 23 a = x, dig 23 b = y, dig 23 c = z
  push_cast
  have := congrArg (· * ∑ i ∈ range 9, ∑ j ∈ range 9, if 9 ≤ i + j then (x i * y j : F) * U ^ (i + j - 9) else 0) Lock.root.pow
  simp only [sum_range_succ, range_zero, sum_empty, Nat.reduceAdd, Nat.reduceLeDiff, Nat.reduceSub, if_true, if_false] at this
  linear_combination -this
theorem carry_eq (c : List ℕ) (x : ℕ) : carry (els c) (lagrange (points [1, 2, 3]) x) = el (acrossT c x) := by
  rw [lagrange_eq, acrossT, force_eq, el_lin, carry]
  refine sum_congr rfl fun b hb => ?_
  have hb : b < (wts x).length := mem_range.1 hb
  rw [getElem!_pos ((wts x).map (Nat.cast : ℕ → Fq)) b (by simpa using hb), getElem!_pos (wts x) b hb, List.getElem_map]
  exact congrArg _ (inF_cast _)
theorem valueAt_eq (p : List ℕ) (i : ℕ) (h : p.length = 2) : valueAt (els p) i = el (atT p i) := by
  rw [atT, el_lin, valueAt, els, List.length_map, h]; simp only [Nat.cast_pow]
theorem readElems_eq (x : Bytes) {a n : ℕ} (h : a + 26 * n ≤ x.length) (hc : (pieces (number x) a n).all canon = true) :
    readElems x a n = .ok (els (pieces (number x) a n)) := by
  refine readElems_ok.2 ⟨by simp [els, pieces], ?_⟩
  rw [encs_els hc, pieces, List.flatMap_map]
  clear hc
  induction n with
  | zero => simp [cut]
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, ih (by omega), List.flatMap_singleton, encT, now_eq, ← cut_le x (by omega)]
    simp only [cut, mul_add, mul_one, List.take_add, List.drop_drop]

end Refine.Freshet.Run
