import Proof.Math.DsaLayers
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
/-! # The NTT evaluates at the roots of X²⁵⁶ + 1, and the inverse NTT undoes it -/
namespace PQ.Math.Dsa
open PQ.Spec.Dsa Finset

abbrev Z := ZMod 8380417

/-- The coefficients modulo q. -/
def cast (w : Poly) (i : Nat) : Z := (w.at i : Int)

/-- Equal at the 256 positions. -/
def Same {α : Type} (f g : Nat → α) : Prop := ∀ i, i < 256 → f i = g i

theorem cast_mod (x : Int) : ((x % (q : Nat) : Int) : Z) = x := ZMod.intCast_mod x 8380417

theorem mod_of_cast {x y : Int} (h : (x : Z) = y) : x % (q : Nat) = y % (q : Nat) := (ZMod.intCast_eq_intCast_iff' x y 8380417).1 h
theorem cast_of_mod {x y : Int} (h : x % (q : Nat) = y % (q : Nat)) : (x : Z) = y := (ZMod.intCast_eq_intCast_iff' x y 8380417).2 h

def zetaN (m : Nat) : Nat := ζ ^ bitRev8 m % q

theorem zeta_eq {m : Nat} (h : m < 256) : ((zeta m : Int) : Z) = (zetaN m : Nat) := by
  have : zeta m = (zetaN m : Nat) := by simp only [zeta, zetas, zetaN, Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, h]; rfl
  rw [this, Int.cast_natCast]

def fwdZ (f : Nat → Z) (len i : Nat) : Z :=
  let z : Z := (zetaN (128 / len + i / (2 * len)) : Nat)
  if i % (2 * len) < len then f i + z * f (i + len) else f (i - len) - z * f i

def bwdZ (f : Nat → Z) (len i : Nat) : Z :=
  let z : Z := -(zetaN (256 / len - 1 - i / (2 * len)) : Nat)
  if i % (2 * len) < len then f i + f (i + len) else z * (f (i - len) - f i)

theorem layer_places : ∀ len ∈ lens, ∀ i < 256, 128 / len + i / (2 * len) < 256 ∧ (i % (2 * len) < len → i + len < 256 ∧
    ¬ (i + len) % (2 * len) < len ∧ (i + len) / (2 * len) = i / (2 * len)) ∧
    (¬ i % (2 * len) < len → (i - len) % (2 * len) < len ∧ i - len + len = i ∧ (i - len) / (2 * len) = i / (2 * len)) := by
  decide +kernel

theorem forward_cast {w : Poly} {f : Nat → Z} (h : Same (cast w) f) {len : Nat} (hl : len ∈ lens) :
    Same (cast (forward w len)) (fwdZ f len) := fun i hi => by
  have p := layer_places len hl i hi
  simp only [cast, forward, at_poly _ hi, fwdZ]
  split
  · rename_i c; rw [← h i hi, ← h _ (p.2.1 c).1]; simp only [cast_mod, Int.cast_add, Int.cast_mul, zeta_eq p.1, cast]
  · rw [← h i hi, ← h (i - len) (by omega)]; simp only [cast_mod, Int.cast_sub, Int.cast_mul, zeta_eq p.1, cast]

theorem backward_cast {w : Poly} {f : Nat → Z} (h : Same (cast w) f) {len : Nat} (hl : len ∈ lens) :
    Same (cast (backward w len)) (bwdZ f len) := fun i hi => by
  have p := layer_places len hl i hi
  have : 256 / len - 1 - i / (2 * len) < 256 := 
    Nat.lt_of_le_of_lt (Nat.sub_le ..) (by have := Nat.div_le_self 256 len; omega)
  simp only [cast, backward, at_poly _ hi, bwdZ]
  split
  · rename_i c; rw [← h i hi, ← h _ (p.2.1 c).1]; simp only [cast_mod, Int.cast_add, cast]
  · rw [← h i hi, ← h (i - len) (by omega)]; simp only [cast_mod, Int.cast_sub, Int.cast_mul, Int.cast_neg, zeta_eq this, cast]

def nttZ (f : Nat → Z) : Nat → Z := lens.foldl fwdZ f
def nttInvZ (f : Nat → Z) (i : Nat) : Z := 8347681 * [1, 2, 4, 8, 16, 32, 64, 128].foldl bwdZ f i

theorem ntt_cast {w : Poly} {f : Nat → Z} (h : Same (cast w) f) : Same (cast (ntt w)) (nttZ f) := by
  rw [ntt_layers]
  exact forward_cast (forward_cast (forward_cast (forward_cast (forward_cast (forward_cast (forward_cast (forward_cast h
    (by decide)) (by decide)) (by decide)) (by decide)) (by decide)) (by decide)) (by decide)) (by decide)

theorem nttInv_cast {w : Poly} {f : Nat → Z} (h : Same (cast w) f) : Same (cast (nttInv w)) (nttInvZ f) := fun i hi => by
  have := backward_cast (backward_cast (backward_cast (backward_cast (backward_cast (backward_cast (backward_cast (backward_cast h
    (len := 1) (by decide)) (len := 2) (by decide)) (len := 4) (by decide)) (len := 8) (by decide)) (len := 16) (by decide))
    (len := 32) (by decide)) (len := 64) (by decide)) (len := 128) (by decide) i hi
  rw [nttInv_layers, cast, at_map _ _ hi, cast_mod, Int.cast_mul]
  exact congrArg₂ _ (by norm_num) this

theorem nttInv_range (w : Poly) {i : Nat} (hi : i < 256) : 0 ≤ (nttInv w).at i ∧ (nttInv w).at i < q := by
  rw [nttInv_layers, at_map _ _ hi]
  exact ⟨Int.emod_nonneg _ (by decide), Int.emod_lt_of_pos _ (by decide)⟩

/-! ## Linearity -/

theorem bwdZ_same {f g : Nat → Z} (h : Same f g) {len : Nat} (hl : len ∈ lens) : Same (bwdZ f len) (bwdZ g len) := fun i hi => by
  have p := layer_places len hl i hi
  simp only [bwdZ]; split
  · rename_i c; rw [h i hi, h _ (p.2.1 c).1]
  · rw [h i hi, h (i - len) (by omega)]

theorem nttInvZ_same {f g : Nat → Z} (h : Same f g) : Same (nttInvZ f) (nttInvZ g) := fun i hi =>
  congrArg (8347681 * ·) (bwdZ_same (bwdZ_same (bwdZ_same (bwdZ_same (bwdZ_same (bwdZ_same (bwdZ_same (bwdZ_same h
    (len := 1) (by decide)) (len := 2) (by decide)) (len := 4) (by decide)) (len := 8) (by decide)) (len := 16) (by decide))
    (len := 32) (by decide)) (len := 64) (by decide)) (len := 128) (by decide) i hi)

theorem bwdZ_lin (a : Z) (f g : Nat → Z) (len : Nat) :
    bwdZ (fun i => f i + a * g i) len = fun i => bwdZ f len i + a * bwdZ g len i := by
  funext i; simp only [bwdZ]; split <;> ring

theorem nttInvZ_lin (a : Z) (f g : Nat → Z) (i : Nat) :
    nttInvZ (fun i => f i + a * g i) i = nttInvZ f i + a * nttInvZ g i := by
  simp only [nttInvZ, List.foldl_cons, List.foldl_nil, bwdZ_lin]; ring

/-! ## The inverse -/

theorem roots_inverse : ∀ len ∈ lens, ∀ i < 256,
    (zetaN (128 / len + i / (2 * len)) * zetaN (256 / len - 1 - i / (2 * len)) + 1) % q = 0 := by decide +kernel

theorem natCast_zero {x : Nat} (h : x % q = 0) : (x : Z) = 0 := (ZMod.natCast_eq_zero_iff x 8380417).2 (Nat.dvd_of_mod_eq_zero h)

theorem bwd_fwd (a : Z) (f g : Nat → Z) {len : Nat} (hl : len ∈ lens) (h : Same g fun i => a * fwdZ f len i) :
    Same (bwdZ g len) fun i => 2 * a * f i := fun i hi => by
  have p := layer_places len hl i hi
  have r := natCast_zero (roots_inverse len hl i hi)
  push_cast at r
  simp only [bwdZ]; split
  · rename_i c
    obtain ⟨p1, p2, p3⟩ := p.2.1 c
    rw [h i hi, h _ p1]; simp only [fwdZ, c, p2, p3, ite_true, ite_false, Nat.add_sub_cancel]; ring
  · rename_i c
    obtain ⟨p1, p2, p3⟩ := p.2.2 c
    rw [h i hi, h (i - len) (by omega)]; simp only [fwdZ, c, p1, p2, p3, ite_true, ite_false]
    linear_combination (-2 * a * f i) * r

theorem nttInvZ_nttZ (f : Nat → Z) : Same (nttInvZ (nttZ f)) f := fun i hi => by
  have := bwd_fwd _ _ _ (len := 128) (by decide) (bwd_fwd _ _ _ (len := 64) (by decide) (bwd_fwd _ _ _ (len := 32) (by decide)
    (bwd_fwd _ _ _ (len := 16) (by decide) (bwd_fwd _ _ _ (len := 8) (by decide) (bwd_fwd _ _ _ (len := 4) (by decide)
    (bwd_fwd _ _ _ (len := 2) (by decide) (bwd_fwd 1 _ (nttZ f) (len := 1) (by decide) fun i _ => (one_mul _).symm))))))) i hi
  have k : (8347681 : Z) * 256 = 1 := by decide +kernel
  simp only [nttInvZ, List.foldl_cons, List.foldl_nil]
  rw [this]; linear_combination f i * k

/-! ## Evaluation -/

def rootN (i : Nat) : Nat := ζ ^ (2 * bitRev8 i + 1) % q
def root (i : Nat) : Z := (rootN i : Nat)
def eval (f : Nat → Z) (n : Nat) (x : Z) : Z := ∑ j ∈ range n, f j * x ^ j

theorem root_powers : ∀ len ∈ lens, ∀ i < 256,
    (if i % (2 * len) < len then rootN i ^ len % q = zetaN (128 / len + i / (2 * len)) ∧ i / len * len = i / (2 * len) * (2 * len)
    else (rootN i ^ len + zetaN (128 / len + i / (2 * len))) % q = 0 ∧ i / len * len = i / (2 * len) * (2 * len) + len) := by
  decide +kernel

theorem root_256 {i : Nat} (hi : i < 256) : root i ^ 256 = -1 := by
  have : ∀ i < 256, (rootN i ^ 256 + 1) % q = 0 := by decide +kernel
  have := natCast_zero (this i hi)
  push_cast at this; exact eq_neg_of_add_eq_zero_left this

/-- A layer preserves the value at root i of the block that contains position i. -/
theorem fwdZ_eval (f : Nat → Z) {len i : Nat} (hl : len ∈ lens) (hi : i < 256) :
    eval (fun j => fwdZ f len (i / len * len + j)) len (root i) =
      eval (fun j => f (i / (2 * len) * (2 * len) + j)) (2 * len) (root i) := by
  have h0 : 0 < 2 * len := by revert len; decide
  have r := root_powers len hl i hi
  generalize hb : i / (2 * len) = b at *
  have dv : ∀ j, j < 2 * len → (b * (2 * len) + j) / (2 * len) = b ∧ (b * (2 * len) + j) % (2 * len) = j := fun j hj => by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ h0, Nat.add_mul_mod_self_right, Nat.div_eq_of_lt hj, Nat.mod_eq_of_lt hj]; simp
  have split : eval (fun j => f (b * (2 * len) + j)) (2 * len) (root i) = ∑ j ∈ range len,
      (f (b * (2 * len) + j) + root i ^ len * f (b * (2 * len) + j + len)) * root i ^ j := by
    rw [eval, two_mul len, sum_range_add, ← sum_add_distrib]
    exact sum_congr rfl fun j _ => by rw [Nat.add_comm len j, ← Nat.add_assoc]; ring
  rw [split, eval]
  refine sum_congr rfl fun j hj => ?_
  have hj := mem_range.1 hj
  split at r
  · have e : root i ^ len = (zetaN (128 / len + b) : Nat) := by rw [← r.1, root]; exact_mod_cast (ZMod.natCast_mod _ 8380417).symm
    simp only [fwdZ, r.2, dv j (by omega), hj, ite_true, e]
  · have e := natCast_zero r.1
    push_cast at e
    have d := dv (len + j) (by omega)
    rw [← Nat.add_assoc] at d
    simp only [fwdZ, r.2, d, show ¬ len + j < len by omega, ite_false]
    rw [show b * (2 * len) + len + j - len = b * (2 * len) + j by omega, show b * (2 * len) + len + j = b * (2 * len) + j + len by omega,
      show root i ^ len = -(zetaN (128 / len + b) : Nat) from eq_neg_of_add_eq_zero_left e]
    ring

theorem nttZ_eval (f : Nat → Z) {i : Nat} (hi : i < 256) : nttZ f i = eval f 256 (root i) := by
  have s := fun f len hl => fwdZ_eval f (len := len) hl hi
  have : nttZ f i = eval (fun j => nttZ f (i / 1 * 1 + j)) 1 (root i) := by simp [eval]
  rw [this]
  simp only [nttZ, lens, List.foldl_cons, List.foldl_nil]
  rw [s _ 1 (by decide), s _ 2 (by decide), s _ 4 (by decide), s _ 8 (by decide), s _ 16 (by decide), s _ 32 (by decide),
    s _ 64 (by decide), s _ 128 (by decide)]
  simp [Nat.div_eq_of_lt hi]

/-! ## The product in the ring -/

/-- Xⁱ·s in ℤ[X]/(X²⁵⁶ + 1), for i < 256. -/
def shift {R : Type} [Neg R] (i : Nat) (s : Nat → R) (k : Nat) : R := if i ≤ k then s (k - i) else -s (k + 256 - i)

def times {R : Type} [CommRing R] (c s : Nat → R) (k : Nat) : R := ∑ i ∈ range 256, c i * shift i s k

theorem eval_shift (s : Nat → Z) {i : Nat} (hi : i < 256) {x : Z} (hx : x ^ 256 = -1) :
    eval (shift i s) 256 x = x ^ i * eval s 256 x := by
  obtain ⟨n, hn⟩ : ∃ n, 256 = i + n := ⟨256 - i, by omega⟩
  have a : eval (shift i s) 256 x = ∑ k ∈ range i, -s (n + k) * x ^ k + ∑ k ∈ range n, s k * x ^ (i + k) := by
    have e : ∀ g : Nat → Z, ∑ k ∈ range 256, g k = ∑ k ∈ range i, g k + ∑ k ∈ range n, g (i + k) := fun g => by
      rw [← sum_range_add, ← hn]
    rw [eval, e]
    refine congrArg₂ (· + ·) ?_ ?_
    · exact sum_congr rfl fun k hk => by
        have := mem_range.1 hk
        rw [shift, ite_eq_right (by omega), show k + 256 - i = n + k by omega]
    · exact sum_congr rfl fun k _ => by rw [shift, ite_eq_left (by omega), Nat.add_sub_cancel_left]
  have e : ∀ g : Nat → Z, ∑ k ∈ range 256, g k = ∑ k ∈ range n, g k + ∑ k ∈ range i, g (n + k) := fun g => by
    rw [← sum_range_add, Nat.add_comm n i, ← hn]
  rw [a, eval, e, mul_add, mul_sum, mul_sum, add_comm]
  refine congrArg₂ (· + ·) ?_ ?_
  · exact sum_congr rfl fun k _ => by ring
  · exact sum_congr rfl fun k _ => by
      rw [hn] at hx; linear_combination (-s (n + k) * x ^ k) * hx

theorem eval_times (c s : Nat → Z) {x : Z} (hx : x ^ 256 = -1) : eval (times c s) 256 x = eval c 256 x * eval s 256 x := by
  simp only [eval, times, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun i hi => ?_
  have := eval_shift s (mem_range.1 hi) hx
  simp only [eval] at this
  rw [mul_assoc, ← this, mul_sum]
  exact sum_congr rfl fun k _ => by ring

theorem cast_times (c s : Poly) (k : Nat) : ((times c.at s.at k : Int) : Z) = times (cast c) (cast s) k := by
  rw [times, times, Int.cast_sum]
  refine sum_congr rfl fun i _ => ?_
  simp only [shift, cast]; split <;> simp

theorem cast_multiply (a b : Poly) : Same (cast (multiplyNTT a b)) fun i => cast a i * cast b i := fun i hi => by
  simp only [cast, multiplyNTT, at_map2 _ _ _ hi, cast_mod, Int.cast_mul]

theorem nttInvZ_product (c s : Nat → Z) : Same (nttInvZ fun i => nttZ c i * nttZ s i) (times c s) := fun k hk => by
  rw [← nttInvZ_nttZ (times c s) k hk]
  exact nttInvZ_same (fun i hi => by rw [nttZ_eval _ hi, nttZ_eval _ hi, nttZ_eval _ hi, eval_times _ _ (root_256 hi)]) k hk

/-- ⟨⟨c s⟩⟩ of Algorithm 7 is the product in the ring. -/
theorem product (c s : Poly) {k : Nat} (hk : k < 256) :
    (nttInv (multiplyNTT (ntt c) (ntt s))).at k % (q : Nat) = times c.at s.at k % (q : Nat) := by
  refine mod_of_cast ?_
  rw [cast_times, ← nttInvZ_product _ _ k hk]
  exact nttInv_cast (fun i hi => by
    rw [cast_multiply _ _ i hi]; exact congrArg₂ (· * ·) (ntt_cast (fun _ _ => rfl) i hi) (ntt_cast (fun _ _ => rfl) i hi)) k hk

end PQ.Math.Dsa
