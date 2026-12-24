import Aggregate.Outer.Statement.Constraints
/-! # Decision diagrams: the value at a point is the multilinear extension

A file is a list of 32-bit numbers: the count of levels, a coordinate and a count of nodes for each level, the root, and
two children for each node. -/
namespace Refine.Flat.Table
open Finset Aggregate.Iop

/-- Number i of a file, and zero past its end. -/
def integer (file : List (Fin 256)) (i : ℕ) : ℕ :=
  if i < file.length / 4 then (file.getD (4 * i) 0).val + 256 * (file.getD (4 * i + 1) 0).val +
    65536 * (file.getD (4 * i + 2) 0).val + 16777216 * (file.getD (4 * i + 3) 0).val else 0

variable {L : Type} [Field L] (w : ℕ → ℕ)

/-- The values after the first nodes of a level, whose children stand from number a on. -/
def level (a : ℕ) (x : L) (v : List L) : ℕ → List L
  | 0 => v
  | i + 1 => let u := level a x v i
    u ++ [u.getD (w (a + 2 * i)) 0 + x * (u.getD (w (a + 2 * i)) 0 + u.getD (w (a + 2 * i + 1)) 0)]
/-- The values and the place of the next children after the first levels. A level that passes the end is left out. -/
def stage (len : ℕ) (p : ℕ → L) : ℕ → List L × ℕ
  | 0 => ([0, 1], 2 * w 0 + 2)
  | l + 1 => let s := stage len p l
    if s.2 + 2 * w (2 * l + 2) ≤ len then (level w s.2 (p (w (2 * l + 1))) s.1 (w (2 * l + 2)), s.2 + 2 * w (2 * l + 2))
    else s
/-- The value of a file at a point. -/
def value (file : List (Fin 256)) (p : ℕ → L) : L :=
  (stage (integer file) (file.length / 4) p (integer file 0)).1.getD (integer file (2 * integer file 0 + 1)) 0

/-! ## Nodes by levels -/

/-- The first node of level k, the coordinate of the level, and the children of a node. -/
def start : ℕ → ℕ
  | 0 => 2
  | k + 1 => start k + w (2 * k + 2)
def coord (k : ℕ) : ℕ := w (2 * k + 1)
def low (i : ℕ) : ℕ := w (2 * w 0 + 2 + 2 * (i - 2))
def high (i : ℕ) : ℕ := w (2 * w 0 + 2 + 2 * (i - 2) + 1)
/-- The value of node i among the first k levels. -/
def node (p : ℕ → L) : ℕ → ℕ → L
  | 0, i => if i = 1 then 1 else 0
  | k + 1, i => if start w k ≤ i ∧ i < start w (k + 1) then
      node p k (low w i) + p (coord w k) * (node p k (low w i) + node p k (high w i)) else node p k i
/-- The same at the point of the bits of x. -/
def nodeBit (x : ℕ) : ℕ → ℕ → Bool
  | 0, i => i == 1
  | k + 1, i => if start w k ≤ i ∧ i < start w (k + 1) then
      (if x.testBit (coord w k) then nodeBit x k (high w i) else nodeBit x k (low w i)) else nodeBit x k i

/-- All levels lie in the file, children lie on earlier levels, and the coordinates differ and lie below n. -/
structure Good (len n : ℕ) : Prop where
  fits : 2 * w 0 + 2 + 2 * (start w (w 0) - 2) ≤ len
  early : ∀ k < w 0, ∀ i, start w k ≤ i → i < start w (k + 1) → low w i < start w k ∧ high w i < start w k
  apart : ∀ k < w 0, ∀ l < k, coord w l ≠ coord w k
  below : ∀ k < w 0, coord w k < n

variable {w}
theorem two_le_start : ∀ k, 2 ≤ start w k
  | 0 => le_rfl
  | k + 1 => (two_le_start k).trans (Nat.le_add_right _ _)
theorem start_mono {k l : ℕ} (h : k ≤ l) : start w k ≤ start w l := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (Nat.le_add_right _ _)
theorem node_past (p : ℕ → L) : ∀ k i, start w k ≤ i → node w p k i = 0
  | 0, i, h => if_neg (by have : 2 ≤ i := h; omega)
  | k + 1, i, h => by
    rw [node, if_neg (by omega)]
    exact node_past p k i ((start_mono (Nat.le_succ k)).trans h)

theorem level_length (a : ℕ) (x : L) (v : List L) : ∀ n, (level w a x v n).length = v.length + n
  | 0 => rfl
  | n + 1 => by simp [level, level_length a x v n, Nat.add_assoc]
theorem level_old (a : ℕ) (x : L) (v : List L) {i : ℕ} (h : i < v.length) : ∀ n, (level w a x v n).getD i 0 = v.getD i 0
  | 0 => rfl
  | n + 1 => by
    rw [level, List.getD_append _ _ _ _ (by rw [level_length]; omega), level_old a x v h n]
theorem level_new (a : ℕ) (x : L) (v : List L) : ∀ n, (∀ j < n, w (a + 2 * j) < v.length ∧ w (a + 2 * j + 1) < v.length) →
    ∀ j < n, (level w a x v n).getD (v.length + j) 0 =
      v.getD (w (a + 2 * j)) 0 + x * (v.getD (w (a + 2 * j)) 0 + v.getD (w (a + 2 * j + 1)) 0)
  | 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, hc, j, hj => by
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with h | rfl
    · rw [level, List.getD_append _ _ _ _ (by rw [level_length]; omega),
        level_new a x v n (fun j h => hc j (by omega)) j h]
    · rw [level, List.getD_append_right _ _ _ _ (by rw [level_length]), level_length, Nat.sub_self, List.getD_cons_zero,
        level_old _ _ _ (hc j hj).1, level_old _ _ _ (hc j hj).2]

theorem stage_eq {len n : ℕ} (h : Good w len n) (p : ℕ → L) : ∀ k ≤ w 0,
    (stage w len p k).2 = 2 * w 0 + 2 + 2 * (start w k - 2) ∧ (stage w len p k).1.length = start w k ∧
      ∀ i, (stage w len p k).1.getD i 0 = node w p k i
  | 0, _ => ⟨rfl, rfl, fun i => by
      match i with
      | 0 => rfl
      | 1 => rfl
      | i + 2 => rfl⟩
  | k + 1, hk => by
    obtain ⟨h1, h2, h3⟩ := stage_eq h p k (by omega)
    have a := two_le_start (w := w) k
    have b := start_mono (w := w) hk
    have c := h.fits
    have e : start w (k + 1) = start w k + w (2 * k + 2) := rfl
    rw [stage, if_pos (by omega)]
    refine ⟨by simp only; omega, by simp only [level_length]; omega, fun i => ?_⟩
    have lo (j) : w ((stage w len p k).2 + 2 * j) = low w (start w k + j) := by
      rw [h1, low]; congr 1; omega
    have hi (j) : w ((stage w len p k).2 + 2 * j + 1) = high w (start w k + j) := by
      rw [h1, high]; congr 1; omega
    rw [node]
    split
    · rename_i hin
      obtain ⟨j, rfl⟩ : ∃ j, i = start w k + j := ⟨i - start w k, by omega⟩
      rw [← h2, level_new _ _ _ _ (fun j hj => by
        rw [lo, hi, h2]; exact h.early k (by omega) _ (by omega) (by omega)) j (by omega), lo, hi, h3, h3, h2]
      rfl
    · by_cases hl : i < start w k
      · rw [level_old _ _ _ (by omega), h3]
      · rw [List.getD_eq_default _ _ (by rw [level_length]; omega), node_past p k i (by omega)]

/-! ## The extension -/

theorem eqv_add (a b : ℕ) (p : ℕ → L) {u : ℕ} (hu : u < 2 ^ a) (v : ℕ) :
    eqv (a + b) p (u + 2 ^ a * v) = eqv a p u * eqv b (drop a p) v := by
  rw [eqv, prod_range_add, eqv, eqv, Nat.add_comm u]
  congr 1
  · exact prod_congr rfl fun k hk => by rw [Nat.testBit_two_pow_mul_add _ hu, if_pos (mem_range.1 hk)]
  · exact prod_congr rfl fun k _ => by
      rw [Nat.testBit_two_pow_mul_add _ hu, if_neg (show ¬ a + k < a by omega), Nat.add_sub_cancel_left]; rfl
theorem sum_split {M : Type} [AddCommMonoid M] (a b : ℕ) (f : ℕ → M) :
    ∑ x ∈ range (2 ^ (a + b)), f x = ∑ u ∈ range (2 ^ a), ∑ v ∈ range (2 ^ b), f (u + 2 ^ a * v) := by
  have pos : 0 < 2 ^ a := by positivity
  rw [← sum_product']
  refine sum_nbij' (fun x => (x % 2 ^ a, x / 2 ^ a)) (fun y => y.1 + 2 ^ a * y.2) (fun x hx => ?_) (fun y hy => ?_)
    (fun x _ => Nat.mod_add_div _ _) (fun y hy => ?_) fun x _ => by rw [Nat.mod_add_div]
  · simp only [mem_product, mem_range] at hx ⊢
    exact ⟨Nat.mod_lt _ pos, (Nat.div_lt_iff_lt_mul pos).2 (by rwa [Nat.mul_comm, ← pow_add])⟩
  · simp only [mem_product, mem_range] at hy ⊢
    calc y.1 + 2 ^ a * y.2 < 2 ^ a * (y.2 + 1) := by rw [Nat.mul_succ]; omega
      _ ≤ 2 ^ a * 2 ^ b := Nat.mul_le_mul_left _ hy.2
      _ = _ := (pow_add _ _ _).symm
  · simp only [mem_product, mem_range] at hy
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hy.1, Nat.add_mul_div_left _ _ pos, Nat.div_eq_of_lt hy.1, Nat.zero_add]

/-- A function that is affine in each coordinate is the extension of its values on bits. -/
theorem eq_ext (F : (ℕ → L) → L)
    (h : ∀ k p, F p = (1 + p k) * F (Function.update p k 0) + p k * F (Function.update p k 1)) (p : ℕ → L) :
    ∀ n, F p = ∑ x ∈ range (2 ^ n), eqv n p x * F fun k => if k < n then bitsOf x k else p k
  | 0 => by simp [eqv]
  | n + 1 => by
    rw [eq_ext F h p n, sum_split n 1]
    refine sum_congr rfl fun u hu => ?_
    have hu := mem_range.1 hu
    have at_ (v : ℕ) (c : L) (hc : bitsOf v 0 = c) : (fun k => if k < n + 1 then bitsOf (u + 2 ^ n * v) k else p k) =
        Function.update (fun k => if k < n then bitsOf u k else p k) n c := funext fun k => by
      simp only [bitsOf, Nat.add_comm u, Nat.testBit_two_pow_mul_add _ hu] at hc ⊢
      by_cases e : k = n
      · subst e; rw [Function.update_self, if_pos (Nat.lt_succ_self _), if_neg (Nat.lt_irrefl _), Nat.sub_self, hc]
      · rw [Function.update_of_ne e]
        by_cases l : k < n
        · simp [l, Nat.lt_succ_of_lt l]
        · rw [if_neg (by omega), if_neg l]
    rw [h n, show 2 ^ 1 = 2 from rfl, sum_range_succ, sum_range_one, eqv_add n 1 p hu, eqv_add n 1 p hu,
      at_ 0 0 (by simp [bitsOf]), at_ 1 1 (by simp [bitsOf])]
    simp [eqv, drop]
    ring

theorem node_congr {p q : ℕ → L} : ∀ k i, (∀ l < k, p (coord w l) = q (coord w l)) → node w p k i = node w q k i
  | 0, _, _ => rfl
  | k + 1, i, h => by
    have ih i := node_congr k i fun l hl => h l (by omega)
    simp only [node, ih, h k (by omega)]

variable [CharP L 2]
theorem node_affine (j : ℕ) (p : ℕ → L) : ∀ k i, (∀ k' < k, ∀ l < k', coord w l ≠ coord w k') → node w p k i =
    (1 + p j) * node w (Function.update p j 0) k i + p j * node w (Function.update p j 1) k i
  | 0, i, _ => by
    have two : (2 : L) = 0 := CharTwo.two_eq_zero
    simp only [node]
    linear_combination (-(p j) * if i = 1 then 1 else 0) * two
  | k + 1, i, h => by
    have two : (2 : L) = 0 := CharTwo.two_eq_zero
    have ih i := node_affine j p k i fun k' hk => h k' (by omega)
    simp only [node]
    split
    · by_cases e : coord w k = j
      · have same (c : L) (i) : node w (Function.update p j c) k i = node w p k i :=
          node_congr k i fun l hl => Function.update_of_ne (e ▸ h k (by omega) l hl) _ _
        simp only [same, e, Function.update_self]
        linear_combination (-(p j) * node w p k (low w i)) * two
      · simp only [Function.update_of_ne e]
        rw [ih (low w i), ih (high w i)]
        ring
    · exact ih i
theorem node_bits (x : ℕ) : ∀ k i, node w (bitsOf x : ℕ → L) k i = if nodeBit w x k i then 1 else 0
  | 0, i => by simp [node, nodeBit]
  | k + 1, i => by
    have two : (2 : L) = 0 := CharTwo.two_eq_zero
    simp only [node, nodeBit]
    split
    · by_cases e : x.testBit (coord w k)
      · simp only [bitsOf, e, if_true, ← node_bits x k]
        linear_combination (node w (bitsOf x) k (low w i)) * two
      · simp only [bitsOf, e, if_false, ← node_bits x k, Bool.false_eq_true]
        ring
    · exact node_bits x k i

/-- The value of a good file is the extension of its table. -/
theorem value_eq {file : List (Fin 256)} {n : ℕ} (h : Good (integer file) (file.length / 4) n) (p : ℕ → L) :
    value file p = ∑ x ∈ range (2 ^ n), eqv n p x *
      if nodeBit (integer file) x (integer file 0) (integer file (2 * integer file 0 + 1)) then 1 else 0 := by
  rw [value, (stage_eq h p _ le_rfl).2.2, eq_ext (fun q => node (integer file) q _ _)
    (fun k q => node_affine k q _ _ h.apart) p n]
  refine sum_congr rfl fun x _ => ?_
  rw [← node_bits, node_congr _ _ fun l hl => if_pos (h.below l hl)]

end Refine.Flat.Table
