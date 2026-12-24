import Common.Standard.Forms
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Algebra.Field.ZMod
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring
/-! # The transform of FIPS 204 lists the values at the roots of X^256 + 1 -/
namespace Common.Standard.Transform
open Finset Function Standards Standards.Fips204 Agree.MlDsa

def brv (m : ℕ) : ℕ := ((List.range 8).map fun j => m / 2 ^ j % 2 * 2 ^ (7 - j)).sum
def root (i : ℕ) : Fq := 1753 ^ (2 * brv i + 1)
def values (w : Fin 256 → Fq) : Fin 256 → Fq := fun i => ∑ k, w k * root i ^ (k : ℕ)
def zetas (m : ℕ) : Fq := 1753 ^ brv m

theorem bitRev8_eq (m : ℕ) : BitRev8 (.ofNat 256 m) = brv m := by
  have a : ∀ m : Fin 256, BitRev8 m = brv m := by decide +kernel
  rw [a, Fin.val_ofNat]
  simp only [brv, List.range, List.range.loop, List.map, List.sum_cons, List.sum_nil]
  omega
theorem brv_eq (m : ℕ) : brv m = ∑ b ∈ range 8, if m.testBit b then 2 ^ (7 - b) else 0 := by
  have (b : ℕ) : (if m.testBit b then 2 ^ (7 - b) else 0) = m / 2 ^ b % 2 * 2 ^ (7 - b) := by
    rw [Nat.testBit_eq_decide_div_mod_eq]
    rcases Nat.mod_two_eq_zero_or_one (m / 2 ^ b) with h | h <;> simp [h]
  simp only [this]; rfl
theorem zeta_256 : (1753 : Fq) ^ 256 = -1 := by decide +kernel
theorem zeta_512 : (1753 : Fq) ^ 512 = 1 := by decide +kernel
theorem zeta_eq (m : ℕ) : zeta m = zetas m := by
  have c (x : ℤ) : x mod Fips204.q = (x : Fq) := Fin.ext (Int.natCast_inj.1 ((val_cast x).trans (ZMod.val_intCast x).symm))
  rw [zeta, Fips204.zetas, Fin.getElem_fin, Vector.getElem_ofFn, c, zetas, ← bitRev8_eq]
  push_cast; rfl
theorem order : orderOf (1753 : Fq) = 512 :=
  orderOf_eq_prime_pow (p := 2) (n := 8) (by decide +kernel) (by decide +kernel)
theorem inv256 : (8347681 : Fq) * 256 = 1 := by decide +kernel

def lens : List ℕ := [128, 64, 32, 16, 8, 4, 2, 1]
def fwd (len : ℕ) (w : ℕ → Fq) (x : ℕ) : Fq :=
  if x % (2 * len) < len then w x + zetas (128 / len + x / (2 * len)) * w (x + len)
  else w (x - len) - zetas (128 / len + x / (2 * len)) * w x
def inv (len : ℕ) (w : ℕ → Fq) (x : ℕ) : Fq :=
  if x % (2 * len) < len then w x + w (x + len)
  else -zetas (256 / len - 1 - x / (2 * len)) * (w (x - len) - w x)
def blockEval (s : ℕ) (w : ℕ → Fq) (i : ℕ) : Fq := ∑ j ∈ range s, w (s * (i / s) + j) * root i ^ j

theorem mem_lens {len : ℕ} (h : len ∈ lens) :
    len = 128 ∨ len = 64 ∨ len = 32 ∨ len = 16 ∨ len = 8 ∨ len = 4 ∨ len = 2 ∨ len = 1 := by
  simpa only [lens, List.mem_cons, List.not_mem_nil, or_false] using h
theorem brv_pair : ∀ len ∈ lens, ∀ b < 128 / len, brv (128 / len + b) + brv (256 / len - 1 - b) = 256 := by
  decide +kernel
theorem brv_root : ∀ len ∈ lens, ∀ i < 256, ((2 * brv i + 1) * len) % 512 =
    brv (128 / len + i / (2 * len)) + (if i / len % 2 = 0 then 0 else 256) := by decide +kernel
theorem idx_lo {len : ℕ} (h : len ∈ lens) (x : ℕ) : x < 256 → x % (2 * len) < len →
    x + len < 256 ∧ ¬ (x + len) % (2 * len) < len ∧ (x + len) / (2 * len) = x / (2 * len) ∧ x / (2 * len) < 128 / len := by
  rcases mem_lens h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
theorem idx_hi {len : ℕ} (h : len ∈ lens) (x : ℕ) : x < 256 → ¬ x % (2 * len) < len →
    x - len + len = x ∧ (x - len) % (2 * len) < len ∧ (x - len) / (2 * len) = x / (2 * len) ∧
    x / (2 * len) < 128 / len := by
  rcases mem_lens h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
theorem idx_even {len : ℕ} (h : len ∈ lens) (i j : ℕ) : i < 256 → j < len → i / len % 2 = 0 →
    (len * (i / len) + j) % (2 * len) < len ∧ (len * (i / len) + j) / (2 * len) = i / (2 * len) ∧
    2 * len * (i / (2 * len)) + j = len * (i / len) + j ∧
    2 * len * (i / (2 * len)) + (len + j) = len * (i / len) + j + len := by
  rcases mem_lens h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
theorem idx_odd {len : ℕ} (h : len ∈ lens) (i j : ℕ) : i < 256 → j < len → ¬ i / len % 2 = 0 →
    ¬ (len * (i / len) + j) % (2 * len) < len ∧ (len * (i / len) + j) / (2 * len) = i / (2 * len) ∧
    2 * len * (i / (2 * len)) + j = len * (i / len) + j - len ∧
    2 * len * (i / (2 * len)) + (len + j) = len * (i / len) + j := by
  rcases mem_lens h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
theorem idx_block {s : ℕ} (h : s ∈ 256 :: lens) (i j : ℕ) : i < 256 → j < s → s * (i / s) + j < 256 := by
  rcases List.mem_cons.1 h with rfl | h
  · omega
  · rcases mem_lens h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega

theorem blockEval_congr {s : ℕ} (h : s ∈ 256 :: lens) {w w' : ℕ → Fq} (e : ∀ x < 256, w x = w' x) {i : ℕ} (hi : i < 256) :
    blockEval s w i = blockEval s w' i :=
  sum_congr rfl fun j hj => by rw [e _ (idx_block h i j hi (mem_range.1 hj))]
theorem blockEval_one (w : ℕ → Fq) (i : ℕ) : blockEval 1 w i = w i := by simp [blockEval]
theorem blockEval_all (w : ℕ → Fq) (i : Fin 256) : blockEval 256 w i = values (fun k => w k) i := by
  rw [blockEval, Nat.div_eq_of_lt i.isLt, Nat.mul_zero, Finset.sum_range]
  exact sum_congr rfl fun j _ => by rw [Nat.zero_add]
theorem blockEval_fwd {len : ℕ} (h : len ∈ lens) (w : ℕ → Fq) {i : ℕ} (hi : i < 256) :
    blockEval len (fwd len w) i = blockEval (2 * len) w i := by
  have hz : root i ^ len = (if i / len % 2 = 0 then 1 else -1) * zetas (128 / len + i / (2 * len)) := by
    rw [root, ← pow_mul, pow_eq_pow_mod _ zeta_512, brv_root len h i hi, zetas, pow_add]
    split_ifs
    · ring
    · rw [zeta_256]; ring
  have hs : blockEval (2 * len) w i = ∑ j ∈ range len,
      (w (2 * len * (i / (2 * len)) + j) * root i ^ j + w (2 * len * (i / (2 * len)) + (len + j)) * root i ^ (len + j)) := by
    rw [sum_add_distrib, ← sum_range_add (fun j => w (2 * len * (i / (2 * len)) + j) * root i ^ j), ← two_mul]
    rfl
  rw [hs, blockEval]
  refine sum_congr rfl fun j hj => ?_
  rw [mem_range] at hj
  rw [pow_add, hz, fwd]
  by_cases hc : i / len % 2 = 0
  · obtain ⟨a2, a3, a4, a5⟩ := idx_even h i j hi hj hc
    rw [if_pos a2, if_pos hc, a3, a4, a5]
    ring
  · obtain ⟨a2, a3, a4, a5⟩ := idx_odd h i j hi hj hc
    rw [if_neg a2, if_neg hc, a3, a4, a5]
    ring
theorem fwd_inv {len : ℕ} (h : len ∈ lens) (w : ℕ → Fq) {x : ℕ} (hx : x < 256) : fwd len (inv len w) x = 2 * w x := by
  have hz (b : ℕ) (hb : b < 128 / len) : zetas (128 / len + b) * zetas (256 / len - 1 - b) = -1 := by
    rw [zetas, zetas, ← pow_add, brv_pair len h _ hb, zeta_256]
  rw [fwd]
  by_cases hc : x % (2 * len) < len
  · obtain ⟨_, a2, a3, a4⟩ := idx_lo h x hx hc
    rw [if_pos hc, inv, inv, if_pos hc, if_neg a2, a3, Nat.add_sub_cancel]
    linear_combination (w (x + len) - w x) * hz _ a4
  · obtain ⟨a1, a2, _, a4⟩ := idx_hi h x hx hc
    rw [if_neg hc, inv, inv, if_neg hc, if_pos a2, a1]
    linear_combination (w (x - len) - w x) * hz _ a4
theorem blockEval_inv {len : ℕ} (h : len ∈ lens) (w : ℕ → Fq) {i : ℕ} (hi : i < 256) :
    blockEval (2 * len) (inv len w) i = 2 * blockEval len w i := by
  rw [← blockEval_fwd h _ hi, blockEval_congr (List.mem_cons_of_mem _ h) (fun x hx => fwd_inv h w hx) hi]
  simp only [blockEval, mul_sum, mul_assoc]

/-- Entry `x` of a vector, in the field. -/
def at' (f : Rq) (x : ℕ) : Fq := entry f x
theorem at_get (f : Rq) (k : Fin 256) : at' f k = f.get k := entry_eq f k k.isLt
theorem forward_eq {len : ℕ} (h : len ∈ lens) (f : Rq) {i : ℕ} (hi : i < 256) :
    blockEval len (at' (forward f len)) i = blockEval (2 * len) (at' f) i := by
  rw [← blockEval_fwd h _ hi]
  refine blockEval_congr (List.mem_cons_of_mem _ h) (fun x hx => ?_) hi
  rw [at', entry_eq _ _ hx, forward, layer, Vector.getElem_ofFn, zeta_eq]; rfl
theorem backward_eq {len : ℕ} (h : len ∈ lens) (f : Rq) {i : ℕ} (hi : i < 256) :
    blockEval (2 * len) (at' (backward f len)) i = 2 * blockEval len (at' f) i := by
  rw [← blockEval_inv h _ hi]
  refine blockEval_congr (by revert len; decide) (fun x hx => ?_) hi
  rw [at', entry_eq _ _ hx, backward, layer, Vector.getElem_ofFn, zeta_eq]; rfl

theorem ntt_eq (w : Fin 256 → Fq) : ntt w = values w := by
  funext i
  have hi := i.isLt
  rw [show ntt w = (NTT (.ofFn w)).get from Seal.wrap_eq _, NTT_eq, ← at_get, ← blockEval_one (at' _)]
  simp only [List.foldl_cons, List.foldl_nil]
  rw [forward_eq (len := 1) (by decide) _ hi, forward_eq (len := 2) (by decide) _ hi, forward_eq (len := 4) (by decide) _ hi,
    forward_eq (len := 8) (by decide) _ hi, forward_eq (len := 16) (by decide) _ hi, forward_eq (len := 32) (by decide) _ hi,
    forward_eq (len := 64) (by decide) _ hi, forward_eq (len := 128) (by decide) _ hi, blockEval_all]
  exact congrFun (congrArg values (funext fun k => (at_get _ k).trans (Vector.getElem_ofFn ..))) i
theorem values_intt (w : Fin 256 → Fq) : values (intt w) = w := by
  funext i
  have hi := i.isLt
  have g (u : Rq) : values (u.map (8347681 * ·)).get i = 8347681 * blockEval 256 (at' u) i := by
    rw [blockEval_all, values, values, mul_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [← mul_assoc, at_get]; exact congrArg (· * _) (Vector.getElem_map ..)
  rw [show intt w = (NTTinv (.ofFn w)).get from Seal.wrap_eq _, NTTinv_eq]
  refine (g _).trans ?_
  simp only [List.foldl_cons, List.foldl_nil]
  rw [backward_eq (len := 128) (by decide) _ hi, backward_eq (len := 64) (by decide) _ hi, backward_eq (len := 32) (by decide) _ hi,
    backward_eq (len := 16) (by decide) _ hi, backward_eq (len := 8) (by decide) _ hi, backward_eq (len := 4) (by decide) _ hi,
    backward_eq (len := 2) (by decide) _ hi, backward_eq (len := 1) (by decide) _ hi, blockEval_one,
    show at' (Vector.ofFn w) i = w i from (at_get ..).trans (Vector.getElem_ofFn ..)]
  linear_combination w i * inv256
theorem values_injective : Injective values :=
  Finite.injective_iff_surjective.2 (RightInverse.surjective values_intt)
theorem intt_values (w : Fin 256 → Fq) : intt (values w) = w := values_injective (values_intt _)
theorem intt_eq_invFun : intt = invFun values :=
  funext fun w => values_injective ((values_intt w).trans (rightInverse_invFun (RightInverse.surjective values_intt) w).symm)

theorem sum_roots (m : ℕ) (h1 : 256 < m) (h2 : m < 768) : ∑ i : Fin 256, root i ^ m = if m = 512 then 256 else 0 := by
  have : Fact Common.q.Prime := ⟨by norm_num⟩
  have lt : ∀ i : Fin 256, brv i < 256 := by decide +kernel
  have inv : ∀ i : Fin 256, brv (brv i) = i := by decide +kernel
  have e (i : ℕ) : root i ^ m = 1753 ^ m * (1753 ^ (2 * m)) ^ brv i := by
    rw [root, ← pow_mul, ← pow_mul, ← pow_add]; congr 1; ring
  simp only [e, ← mul_sum]
  rw [show ∑ i : Fin 256, ((1753 : Fq) ^ (2 * m)) ^ brv i = ∑ t ∈ range 256, (1753 ^ (2 * m)) ^ t by
    rw [← Fin.sum_univ_eq_sum_range, ← Equiv.sum_comp (Involutive.toPerm (fun i : Fin 256 => ⟨brv i, lt i⟩)
      fun i => Fin.ext (inv i)) fun t : Fin 256 => ((1753 : Fq) ^ (2 * m)) ^ t.val]; rfl]
  split_ifs with c
  · subst c
    rw [two_mul, pow_add, zeta_512]; simp
  · rw [geom_sum_eq fun h => by have := order ▸ orderOf_dvd_of_pow_eq_one h; omega, ← pow_mul,
      show 2 * m * 256 = 512 * m by ring, pow_mul, zeta_512, one_pow, sub_self, zero_div, mul_zero]
theorem intt_eq (a : Fin 256 → Fq) : intt a = fun j => 8347681 * ∑ i, a i * root i ^ (512 - j.val) := by
  obtain ⟨w, rfl⟩ := RightInverse.surjective values_intt a
  funext j
  have s (k : Fin 256) : ∑ i : Fin 256, root i ^ (k.val + (512 - j.val)) = if k = j then 256 else 0 := by
    have hk := k.isLt; have hj := j.isLt
    rw [sum_roots _ (by omega) (by omega)]
    exact if_congr (by rw [Fin.ext_iff]; omega) rfl rfl
  simp only [intt_values, values, sum_mul, mul_assoc, ← pow_add]
  rw [sum_comm]
  simp only [← mul_sum, s, mul_ite, mul_zero, sum_ite_eq', mem_univ, if_true]
  linear_combination (-w j) * inv256

/-- The values that CoeffFromThreeBytes accepts are the 23-bit numbers below `q`. -/
theorem accepted_eq (x : Fin 1344 → Fin 256) (t : Fin 448 → ℕ) (h : ∀ j, t j = (x ⟨3 * j + 0, by omega⟩).val +
    2 ^ 8 * (x ⟨3 * j + 1, by omega⟩).val + 2 ^ 16 * ((x ⟨3 * j + 2, by omega⟩).val % 128)) (k : ℕ) :
    (accepted x)[k]?.getD 0 = (((((List.finRange 448).filter (t · < Common.q))[k]?.map t).getD 0 : ℕ) : Fq) := by
  have e (j : Fin 448) : CoeffFromThreeBytes (.ofFin (x ⟨3 * j, by omega⟩)) (.ofFin (x ⟨3 * j + 1, by omega⟩))
      (.ofFin (x ⟨3 * j + 2, by omega⟩)) = if t j < Common.q then some (t j : Fq) else none := by
    rw [h]
    have (n m : ℕ) (e : n = m) : (if h : n < Fips204.q then some ⟨n, h⟩ else none) =
        if m < Common.q then some (m : Fq) else none := by
      subst e
      by_cases l : n < Common.q
      · rw [dif_pos l, if_pos l]; exact congrArg some (Fin.ext (ZMod.val_cast_of_lt (n := Common.q) l).symm)
      · rw [dif_neg l, if_neg l]
    have lt := (x ⟨3 * j + 2, by omega⟩).isLt
    simp only [CoeffFromThreeBytes, BitVec.toNat_ofFin]
    split <;> exact this _ _ (by simp only [Nat.add_zero]; omega)
  simp only [accepted, Seal.wrap_eq, e]
  generalize List.finRange 448 = l
  induction l generalizing k with
  | nil => rfl
  | cons a l ih =>
    by_cases c : t a < Common.q
    · rw [List.filterMap_cons, if_pos c, List.filter_cons_of_pos (by simpa using c)]
      cases k with
      | zero => rfl
      | succ k => exact ih k
    · rw [List.filterMap_cons, if_neg c, List.filter_cons_of_neg (by simpa using c)]; exact ih k

end Common.Standard.Transform
