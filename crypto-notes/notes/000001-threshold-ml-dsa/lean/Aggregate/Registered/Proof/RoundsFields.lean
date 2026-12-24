import Aggregate.Flat.Proof.Digest.Field
import Aggregate.Registered.Statement.Trees
open Aggregate.Flat

/-! # True sums give the folds and the records as elements of the two fields -/

set_option linter.unusedSectionVars false

noncomputable section
namespace Aggregate.Registered
open Classical Finset Aggregate.Iop Aggregate.Iop.Inner Aggregate.Iop.Inner.FrontProof Aggregate.Flat Aggregate.Flat.DigestRing
open Aggregate.Circuit.Compact (W)

variable {F G : Type} [Field F] [Field G] [Algebra (ZMod 8380417) F] [Algebra (ZMod p) G] {A : Flat.Ext F} {B : Flat.Ext G}

/-- What bit `k` of an entry's fields counts in each field. -/
def bitF (A : Flat.Ext F) (k : ℕ) : F := if k < 207 then 2 ^ (k % 23) * A.x ^ (k / 23) else 0
@[inherit_doc bitF]
def bitG (B : Flat.Ext G) (k : ℕ) : G := if 207 ≤ k ∧ k < 412 then 2 ^ ((k - 207) % 41) * B.x ^ ((k - 207) / 41) else 0

theorem turn {R : Type} [CommRing R] {x : R} {d v : ℕ} (hx : x ^ d = 2) (hv : v < d) (c : ℕ → ℕ) :
    ∑ t ∈ range d, ((∑ u ∈ range d, if (if u + v < d then u + v else u + v - d) = t then
      (if u + v < d then 1 else 2) * c u else 0 : ℕ) : R) * x ^ t = x ^ v * ∑ u ∈ range d, (c u : R) * x ^ u := by
  simp only [Nat.cast_sum, sum_mul, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun u hu => ?_
  have hu := mem_range.1 hu
  rw [sum_eq_single (if u + v < d then u + v else u + v - d) (fun t _ ne => by rw [if_neg ne.symm]; simp)
    (fun h => (h (mem_range.2 (by split_ifs <;> omega))).elim), if_pos rfl]
  split_ifs with h
  · push_cast; ring
  · have : x ^ v * x ^ u = 2 * x ^ (u + v - d) := by rw [← hx, ← pow_add, ← pow_add]; congr 1; omega
    push_cast; linear_combination -(c u : R) * this

theorem of_field_left (hd : A.d = 9) (hx : A.x ^ 9 = 2) (o : Rows) (x k : ℕ) {a : F} (ha : A.of (o.block x 0) = a) :
    A.of (o.field x k) = a * bitF A k := by
  rw [Ext.of, hd] at ha ⊢
  by_cases h : k < 207
  · have hv : k / 23 < 9 := by omega
    simp only [Rows.field, Rows.inBase, baseOf, base, generator, if_pos h, if_pos hv, if_pos (show k < 412 by omega), bitF,
      zero_add, apply_ite Prod.fst, apply_ite Prod.snd, Nat.cast_mul, mul_assoc, ← mul_sum]
    rw [turn hx hv, ha]; push_cast; ring
  · rw [bitF, if_neg h, mul_zero]
    refine sum_eq_zero fun t ht => ?_
    have ht := mem_range.1 ht
    have g9 : ¬ (baseOf k).1 < 9 := by rw [baseOf, if_neg h]; dsimp only; omega
    rw [Rows.field, Rows.inBase, sum_eq_zero fun u _ => if_neg (by
      simp only [generator, base, if_neg g9]; split_ifs <;> dsimp only <;> omega)]
    simp
theorem of_field_right (hd : B.d = 5) (hx : B.x ^ 5 = 2) (o : Rows) (x k : ℕ) {a : G}
    (ha : ∀ d, B.of (o.block x (1 + d)) = 2 ^ (14 * d) * a) : B.of (fun t => o.field x k (9 + t)) = a * bitG B k := by
  by_cases h : 207 ≤ k ∧ k < 412
  · have hv : (k - 207) / 41 < 5 := by omega
    have g9 : ¬ 9 + 3 * ((k - 207) / 41) + (k - 207) % 41 / 14 < 9 := by omega
    have e1 : (9 + 3 * ((k - 207) / 41) + (k - 207) % 41 / 14 - 9) / 3 = (k - 207) / 41 := by omega
    have e2 : (9 + 3 * ((k - 207) / 41) + (k - 207) % 41 / 14 - 9) % 3 = (k - 207) % 41 / 14 := by omega
    have e3 (u t : ℕ) : ((if u + (k - 207) / 41 < 5 then 9 + u + (k - 207) / 41 else 9 + u + (k - 207) / 41 - 5) = 9 + t) =
        ((if u + (k - 207) / 41 < 5 then u + (k - 207) / 41 else u + (k - 207) / 41 - 5) = t) := by
      apply propext; split_ifs <;> omega
    have := ha ((k - 207) % 41 / 14)
    rw [Ext.of, hd] at this ⊢
    simp only [Rows.field, Rows.inBase, baseOf, base, generator, if_neg (not_lt.2 h.1), if_neg g9, if_pos h.2, bitG, if_pos h,
      e1, e2, apply_ite Prod.fst, apply_ite Prod.snd, e3, Nat.cast_mul, mul_assoc, ← mul_sum]
    rw [turn hx hv, this]
    conv_rhs => rw [← Nat.div_add_mod ((k - 207) % 41) 14, pow_add]
    push_cast; ring
  · rw [bitG, if_neg h, mul_zero]
    refine sum_eq_zero fun t _ => ?_
    beta_reduce
    by_cases h4 : k < 412
    · have h2 : k < 207 := by omega
      have g9 : k / 23 < 9 := by omega
      rw [Rows.field, Rows.inBase, sum_eq_zero fun u hu => if_neg (by
        simp only [generator, base, baseOf, if_pos h2, if_pos g9, mem_range] at hu ⊢; split_ifs <;> dsimp only <;> omega)]
      simp
    · simp [Rows.field, h4]

theorem cast_mod {R : Type} [CommRing R] (m : ℕ) [Algebra (ZMod m) R] : (m : R) = 0 := by
  rw [← map_natCast (algebraMap (ZMod m) R), ZMod.natCast_self, map_zero]
theorem of_record_left (hd : A.d = 9) (k : ℕ) : A.of (record k) = bitF A k := by
  have one (t : ℕ) (ht : t < 9) : (record k t : F) = if k < 207 ∧ t = k / 23 then 2 ^ (k % 23) else 0 := by
    simp only [record, if_pos ht]
    split_ifs with a b c d e
    · rw [show k - 23 * t = k % 23 by omega]; simp
    · omega
    · omega
    · rw [Nat.cast_mul, cast_mod, zero_mul]
    · omega
    · simp
  rw [Ext.of, hd, sum_congr rfl fun t ht => by rw [one t (mem_range.1 ht)], bitF]
  split_ifs with h
  · rw [sum_eq_single (k / 23) (fun t _ ne => by simp [ne]) (fun n => (n (mem_range.2 (by omega))).elim)]; simp [h]
  · simp [h]
theorem of_record_right (hd : B.d = 5) (k : ℕ) : B.of (fun t => record k (9 + t)) = bitG B k := by
  have one (t : ℕ) (ht : t < 5) : (record k (9 + t) : G) =
      if (207 ≤ k ∧ k < 412) ∧ t = (k - 207) / 41 then 2 ^ ((k - 207) % 41) else 0 := by
    simp only [record, if_neg (show ¬ 9 + t < 9 by omega), Nat.add_sub_cancel_left]
    split_ifs with a b c d e
    · rw [show k - (207 + 41 * t) = (k - 207) % 41 by omega, Nat.cast_pow, Nat.cast_ofNat]
    · omega
    · omega
    · rw [Nat.cast_mul, cast_mod p, zero_mul]
    · omega
    · simp
  rw [Ext.of, hd, sum_congr rfl fun t ht => by rw [one t (mem_range.1 ht)], bitG]
  split_ifs with h
  · rw [sum_eq_single ((k - 207) / 41) (fun t _ ne => by simp [ne]) (fun n => (n (mem_range.2 (by omega))).elim)]; simp [h]
  · simp [h]

/-- The extension of a table. -/
def extR {R : Type} [CommRing R] (N : ℕ) (T x : ℕ → R) : R := ∑ z ∈ range (2 ^ N), eqZ N x z * T z
/-- The fold in entry `x` and the remainders in record `y`, where bit `k` counts `β k`. -/
def entry {R : Type} [CommRing R] (β : ℕ → R) (c : ℕ → ℕ → W) (x : ℕ) : R :=
  ∑ w ∈ range 7, ∑ b ∈ range 64, if (c x w).getLsbD b then β (b + 64 * w) else 0
@[inherit_doc entry]
def kept {R : Type} [CommRing R] (β : ℕ → R) (c : ℕ → ℕ → W) (y : ℕ) : R :=
  ∑ i ∈ range 16, ∑ b ∈ range 64, if (c (i + 16 * y) 7).getLsbD b then β (b + 64 * i) else 0

section
variable {R : Type} [CommRing R] {X : Flat.Ext R} {o : Rows} {z c : ℕ → ℕ → W} {s : ℕ → ℕ} {β : ℕ → R}
theorem of_node (sd xh y : ℕ) : X.of (fun t => o.node z c sd xh y (s t)) = ∑ loc ∈ range 256, ∑ b ∈ range 64,
    if o.bit z c sd xh loc y b then X.of (fun t => o.power sd xh loc b (s t)) else 0 := of_sums X fun _ _ => rfl
theorem node_two (h : ∀ k, X.of (fun t => record k (s t)) = β k) (xh y : ℕ) :
    X.of (fun t => o.node z c 2 xh y (s t)) = kept β c (xh + 2 ^ o.hx * y) := by
  rw [of_node, kept, ← sum_subset (range_subset_range.2 (show 16 ≤ 256 by norm_num)) fun l _ hl =>
    sum_eq_zero fun b _ => by simp [Rows.bit, mt mem_range.2 hl]]
  exact sum_congr rfl fun l hl => sum_congr rfl fun b _ => by simp [Rows.bit, Rows.power, mem_range.1 hl, h]
theorem node_one {a : ℕ → R} (h : ∀ x k, X.of (fun t => o.field x k (s t)) = a x * β k) (xh y : ℕ) :
    X.of (fun t => o.node z c 1 xh y (s t)) = ∑ i ∈ range 16, a (i + 16 * xh) * entry β c (i + 16 * (xh + 2 ^ o.hx * y)) +
      a (2 ^ (o.hx + 4) + xh) * kept β c (xh + 2 ^ o.hx * y) := by
  rw [of_node, ← sum_subset (range_subset_range.2 (show 16 * 7 + 16 ≤ 256 by norm_num)) fun l _ hl =>
    sum_eq_zero fun b _ => by simp [Rows.bit, show ¬ l < 128 from mt mem_range.2 hl], sum_range_add, sum_split, sum_comm]
  simp only [entry, kept, mul_sum]
  congr 1
  · refine sum_congr rfl fun i hi => sum_congr rfl fun w hw => sum_congr rfl fun b _ => ?_
    have hi := mem_range.1 hi
    have hw := mem_range.1 hw
    simp [Rows.bit, Rows.power, show i + 16 * w < 128 by omega, show i + 16 * w < 112 by omega,
      show (i + 16 * w) % 16 = i by omega, show (i + 16 * w) / 16 = w by omega, h]
  · refine sum_congr rfl fun i hi => sum_congr rfl fun b _ => ?_
    have hi := mem_range.1 hi
    simp [Rows.bit, Rows.power, show 112 + i < 128 by omega, show (112 + i) % 16 = i by omega,
      show (112 + i) / 16 = 7 by omega, h]

/-- True long sums give the extensions of the folds and of the records. -/
theorem long_sums {R : Type} [Field R] {V : ℕ → R} (x : ℕ → R) (b₀ b₁ : R) {a : ℕ → R} (hx r : ℕ)
    (ha : ∀ k, a k = if k < 2 ^ (4 + hx) then b₀ * eqZ (4 + hx) x k else b₁ * eqZ hx (fun k => x (4 + k)) (k - 2 ^ (4 + hx)))
    (f g : ℕ → R) (hV : ∀ y < 2 ^ r, V y = ∑ xh ∈ range (2 ^ hx), (∑ i ∈ range 16, a (i + 16 * xh) *
      f (i + 16 * (xh + 2 ^ hx * y)) + a (2 ^ (hx + 4) + xh) * g (xh + 2 ^ hx * y))) :
    ∑ y ∈ range (2 ^ r), eqZ r (fun k => x (4 + hx + k)) y * V y =
      b₀ * extR (4 + hx + r) f x + b₁ * extR (4 + hx + r) (fun z => g (z / 16)) x := by
  have one : ∑ i ∈ range 16, eqZ 4 x i = 1 := by simp [sum_range_succ, eqZ, prod_range_succ, Nat.testBit]; ring
  simp only [extR, mul_sum, ← sum_add_distrib]
  rw [pow_add, sum_split]
  refine sum_congr rfl fun y hy => ?_
  have p4 : 2 ^ (4 + hx) = 16 * 2 ^ hx := by ring
  rw [hV y (mem_range.1 hy), p4, sum_split, mul_sum]
  refine sum_congr rfl fun xh hxh => ?_
  have hxh := mem_range.1 hxh
  have lt (i) (hi : i < 16) : i + 16 * xh < 2 ^ (4 + hx) := by omega
  rw [ha (2 ^ (hx + 4) + xh), add_comm hx 4, if_neg (by omega), Nat.add_sub_cancel_left, ← one_mul (b₁ * _), ← one, sum_mul,
    sum_mul, ← sum_add_distrib, mul_sum]
  refine sum_congr rfl fun i hi => ?_
  have hi := mem_range.1 hi
  have e := eqZ_two (4 + hx) r x y (lt i hi)
  have e' : eqZ (4 + hx) x (i + 16 * xh) = _ := eqZ_two 4 hx x xh hi
  rw [p4] at e
  rw [ha, if_pos (lt i hi), e, e', show (i + 16 * xh + 16 * 2 ^ hx * y) / 16 = xh + 2 ^ hx * y by rw [mul_assoc]; omega,
    show i + 16 * (xh + 2 ^ hx * y) = i + 16 * xh + 16 * 2 ^ hx * y by ring]
  ring
end

end Aggregate.Registered
