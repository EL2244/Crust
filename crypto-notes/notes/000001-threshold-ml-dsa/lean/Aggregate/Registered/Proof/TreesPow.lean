import Aggregate.Inner.Proof.Verifier.Twist
import Aggregate.Registered.Proof.TreesAlg

/-! # Registered flat form: the leaves of the entries, the tree of powers, and the sizes of the sums -/

set_option linter.unusedSectionVars false

noncomputable section
namespace Aggregate.Registered
open Classical Finset Aggregate.Iop Aggregate.Iop.Inner Aggregate.Iop.Inner.Trees Aggregate.Iop.Inner.Sum Aggregate.Iop.Front Aggregate.Iop.Inner.XLink
open Aggregate.Circuit.Compact (W)
variable {E : Type} [Field E] [Fintype E] [CharP E 2]

theorem pairs (f : ℕ → ℕ → ℕ → E) {m : ℕ} (hm : 412 ≤ m) :
    ∑ k ∈ range m, (if k < 412 then f k (baseOf k).1 (baseOf k).2 else 0) =
      ∑ a ∈ range 23, ∑ g ∈ range (2 ^ 5), if g < 24 ∧ a < bits g then f (bitAt g a) g a else 0 := by
  have h1 : ∀ k < 412, (baseOf k).2 < 23 ∧ (baseOf k).1 < 24 ∧ (baseOf k).2 < bits (baseOf k).1 ∧
    bitAt (baseOf k).1 (baseOf k).2 = k := by decide +kernel
  have h2 : ∀ g < 24, ∀ a < 23, a < bits g → bitAt g a < 412 ∧ baseOf (bitAt g a) = (g, a) := by decide +kernel
  rw [← sum_filter, ← sum_product', ← sum_filter]
  refine sum_nbij' (fun k => ((baseOf k).2, (baseOf k).1)) (fun x => bitAt x.2 x.1) ?_ ?_ ?_ ?_ ?_ <;>
    simp only [mem_filter, mem_range, mem_product, coe_filter, Set.mem_setOf_eq]
  · exact fun k hk => have := h1 k hk.2; ⟨⟨this.1, by omega⟩, this.2.1, this.2.2.1⟩
  · exact fun x hx => have := h2 _ hx.2.1 _ hx.1.1 hx.2.2; ⟨by omega, this.1⟩
  · exact fun k hk => (h1 k hk.2).2.2.2
  · exact fun x hx => by rw [(h2 _ hx.2.1 _ hx.1.1 hx.2.2).2]
  · exact fun k hk => by rw [(h1 k hk.2).2.2.2]

theorem pow_bits (Z : E) (x : ℕ) : ∀ n, ∏ a ∈ range n, (if x.testBit a then Z ^ 2 ^ a else 1) = Z ^ (x % 2 ^ n)
  | 0 => by simp [Nat.mod_one]
  | n + 1 => by
    rw [prod_range_succ, pow_bits Z x n, Nat.mod_pow_succ, pow_add, Nat.testBit_eq_decide_div_mod_eq]
    rcases Nat.mod_two_eq_zero_or_one (x / 2 ^ n) with h | h <;> simp [h]

theorem packed {w : ℕ} (hw : 0 < w) (v : ℕ → ℕ) (hv : ∀ u, v u < 2 ^ w) (Z : ℕ → E) : ∀ d,
    ∑ u ∈ range d, v u * 2 ^ (w * u) < 2 ^ (w * d) ∧ ∀ m, w * d ≤ m → ∏ l ∈ range m,
      (if (∑ u ∈ range d, v u * 2 ^ (w * u)).testBit l then Z (l / w) ^ 2 ^ (l % w) else 1) = ∏ u ∈ range d, Z u ^ v u
  | 0 => by simp
  | d + 1 => by
    obtain ⟨h1, h2⟩ := packed hw v hv Z d
    have lt : ∑ u ∈ range (d + 1), v u * 2 ^ (w * u) < 2 ^ (w * (d + 1)) := by
      have := Nat.mul_le_mul_right (2 ^ (w * d)) (Nat.succ_le_of_lt (hv d))
      rw [sum_range_succ, mul_add, mul_one, pow_add]
      nlinarith
    refine ⟨lt, fun m hm => ?_⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
    rw [prod_range_add, prod_eq_one (s := range k) fun i _ => if_neg (by
      rw [Nat.testBit_lt_two_pow (lt.trans_le (Nat.pow_le_pow_right two_pos (Nat.le_add_right _ _)))]; simp), mul_one,
      mul_add, mul_one, prod_range_add, prod_range_succ, ← h2 _ le_rfl,
      show Z d ^ v d = _ from (congrArg _ (Nat.mod_eq_of_lt (hv d))).symm.trans (pow_bits _ _ w).symm, sum_range_succ, add_comm (∑ u ∈ range d, _), mul_comm (v d)]
    refine congrArg₂ _ (prod_congr rfl fun l hl => ?_) (prod_congr rfl fun a ha => ?_)
    · rw [Nat.testBit_two_pow_mul_add _ h1, if_pos (mem_range.1 hl)]
    · rw [Nat.testBit_two_pow_mul_add _ h1, if_neg (Nat.le_add_right _ _).not_gt, Nat.add_sub_cancel_left,
        Nat.mul_add_div hw, Nat.div_eq_of_lt (mem_range.1 ha), add_zero, Nat.mul_add_mod, Nat.mod_eq_of_lt (mem_range.1 ha)]

theorem root_pow (a n : ℕ) (p q : ℕ → E) (h : ∀ k, q k = sqrt^[a] (p k)) (x : ℕ) : eqv n q x ^ 2 ^ a = eqv n p x := by
  have := rt_add_pow 0 (eqv n p x) a
  rw [zero_add, rt_eqv] at this
  rw [show q = fun k => rt a (p k) from funext fun k => (h k).trans (XLink.rt_eq ..)]
  exact this

namespace Rows
variable (o : Rows) (η : ℕ → E)
/-- The bases by place, the true values of the twist, and the whole first table of leaves. -/
def bases (x g : ℕ) : E := if g < 24 ∧ x < 2 ^ (o.hx + 4) + 2 ^ o.hx then raise η 0 14 (o.inBase x g) else 1
@[inherit_doc bases]
def twisted (pt : ℕ → E) (a : ℕ) : E :=
  ∑ x ∈ range (2 ^ (o.hx + 4 + 1)), ∑ g ∈ range (2 ^ 5), o.twist pt a x g * (o.bases η x g + 1)
@[inherit_doc bases]
def whole (l : ℕ) : E := if l < 2 ^ (o.hx + 14) then raise η 0 9 (o.leaf l) else raise η 0 14 (o.leaf l)

theorem whole_mul (l : ℕ) : o.whole η l * o.second η l = raise η 0 14 (o.leaf l) := by
  unfold whole second
  split_ifs
  · simp only [raise, zero_add]
    exact (prod_range_add (fun t => η t ^ o.leaf l t) 9 5).symm
  · exact mul_one _

theorem top_powers (h : o.Ok) (x : ℕ) {g : ℕ} : top 6 (nibbles o.digit (square η)) x g = o.bases η x g := by
  have e : ∀ F : ℕ → E, ∏ j ∈ range (2 ^ 2), ∏ l ∈ range 64, F (64 * j + l) = ∏ m ∈ range 256, F m :=
    fun F => (prod_pow_add 6 2 F).symm
  rw [top_nibbles 2, bases]
  split_ifs with hg
  · have hb : ∀ g < 24, 0 < (base g).2.2.2.2 ∧ (base g).2.2.2.2 * (base g).2.2.2.1 ≤ 256 ∧
      (∀ u < (base g).2.2.2.1, (generator g u).1 < 14) ∧
      ((base g).1 = 0 ∧ (base g).2.2.2.2 = 23 ∨ (base g).1 = 1 + (g - 9) % 3 ∧ (base g).2.2.2.2 = 41) := by decide +kernel
    obtain ⟨b1, b2, b3, b4⟩ := hb g hg.1
    obtain ⟨lt, pk⟩ := packed b1 (o.block x (base g).1) (fun u => by
      rcases b4 with e | e <;> rw [e.1, e.2]; exacts [(h.2.2 x u).1, (h.2.2 x u).2 _])
      (fun u => η (generator g u).1 ^ (generator g u).2) (base g).2.2.2.1
    unfold inBase
    rw [raise_sum, prod_congr (s₁ := range (base g).2.2.2.1) rfl (g := fun u => (η (generator g u).1 ^ (generator g u).2) ^ o.block x (base g).1 u)
      fun u hu => by
        rw [raise_zero, prod_eq_single (generator g u).1 (fun t _ ht => by rw [if_neg ht.symm, pow_zero])
          (fun c => absurd (mem_range.2 (b3 u (mem_range.1 hu))) c), if_pos rfl, pow_mul], ← pk _ b2, ← e]
    refine prod_congr rfl fun j hj => prod_congr rfl fun l hl => ?_
    have h1 : j < 4 := mem_range.1 hj
    have h2 := mem_range.1 hl
    have e1 : (2 ^ 2 * g + j) / 4 = g := by omega
    have e2 : (2 ^ 2 * g + j) % 4 = j := by omega
    have e3 : (64 * (2 ^ 2 * g + j) + l) / 256 = g := by omega
    have e4 : (64 * (2 ^ 2 * g + j) + l) % 256 = 64 * j + l := by omega
    simp only [digit, square, e1, e2, e3, e4, show 2 ^ 2 * g + j < 96 by omega, hg.2, decide_true, Bool.true_and]
    split_ifs with c1 c2
    · rfl
    · refine absurd ⟨by omega, Nat.div_lt_of_lt_mul (by_contra fun c => ?_)⟩ c2
      rw [Nat.testBit_lt_two_pow (lt.trans_le (Nat.pow_le_pow_right two_pos (not_lt.1 c)))] at c1
      cases c1
    · rfl
  · refine prod_eq_one fun j hj => prod_eq_one fun l _ => if_neg fun c => hg ?_
    have h1 : j < 4 := mem_range.1 hj
    simp only [digit, Bool.and_eq_true, decide_eq_true_eq] at c
    exact ⟨by omega, c.1.2⟩

theorem field_pairs (x : ℕ) (hx : x < 2 ^ (o.hx + 4) + 2 ^ o.hx) (f : ℕ → E) {m : ℕ} (hm : 412 ≤ m) :
    ∑ k ∈ range m, f k * (raise η 0 14 (o.field x k) + 1) = ∑ a ∈ range 23, ∑ g ∈ range (2 ^ 5),
      if g < 24 ∧ a < bits g then f (bitAt g a) * (o.bases η x g ^ 2 ^ a + 1) else 0 := by
  rw [show (∑ a ∈ range 23, ∑ g ∈ range (2 ^ 5), if g < 24 ∧ a < bits g then f (bitAt g a) * (o.bases η x g ^ 2 ^ a + 1) else 0) =
    ∑ a ∈ range 23, ∑ g ∈ range (2 ^ 5), if g < 24 ∧ a < bits g then f (bitAt g a) * (raise η 0 14 (o.inBase x g) ^ 2 ^ a + 1) else 0
    from sum_congr rfl fun a _ => sum_congr rfl fun g _ => ite_congr rfl (fun c => by rw [bases, if_pos ⟨c.1, hx⟩]) fun _ => rfl,
    ← pairs (fun k g a => f k * (raise η 0 14 (o.inBase x g) ^ 2 ^ a + 1)) hm]
  refine sum_congr rfl fun k _ => ?_
  unfold field
  split_ifs
  · simp only [raise, ← prod_pow, ← pow_mul, mul_comm]
  · rw [raise_nil, CharTwo.add_self_eq_zero, mul_zero]

theorem twisted_pow (pt : ℕ → E) : ∑ a : Fin 23, o.twisted η pt a ^ 2 ^ a.val =
    ∑ x ∈ range (2 ^ (o.hx + 4)), eqv (o.hx + 4) (Flat.cat 4 (drop 6 pt) (drop 14 pt)) x *
      ∑ k ∈ range (2 ^ (6 + 3)), eqv 9 (Flat.cat 6 pt (drop 10 pt)) k * (raise η 0 14 (o.field x k) + 1) +
    pt 10 * pt 11 * pt 12 * ∑ x ∈ range (2 ^ o.hx), eqv o.hx (drop 14 pt) x *
      ∑ k ∈ range (2 ^ 10), eqv 10 pt k * (raise η 0 14 (o.field (2 ^ (o.hx + 4) + x) k) + 1) := by
  have : ExpChar E 2 := .prime Nat.prime_two
  have r1 : ∀ a k, sqrt^[a] (pt k) ^ 2 ^ a = pt k := fun a k => by
    have := rt_add_pow 0 (pt k) a
    rwa [zero_add, ← XLink.rt_eq] at this
  have cut : ∀ F : ℕ → E, (∀ x, 2 ^ (o.hx + 4) + 2 ^ o.hx ≤ x → F x = 0) → ∑ x ∈ range (2 ^ (o.hx + 4 + 1)), F x =
      ∑ x ∈ range (2 ^ (o.hx + 4)), F x + ∑ x ∈ range (2 ^ o.hx), F (2 ^ (o.hx + 4) + x) := fun F hF => by
    rw [← sum_range_add]
    refine (sum_subset (range_subset_range.2 ?_) fun x _ hx => hF x (by simpa using hx)).symm
    have := Nat.pow_le_pow_right two_pos (Nat.le_add_right o.hx 4)
    rw [pow_succ _ (o.hx + 4)]; omega
  rw [Fin.sum_univ_eq_sum_range (fun a => o.twisted η pt a ^ 2 ^ a)]
  simp only [twisted, sum_pow_char_pow, mul_pow, add_pow_char_pow, one_pow]
  rw [sum_comm, cut _ fun x hx => sum_eq_zero fun a _ => sum_eq_zero fun g _ => by
    rw [bases, if_neg (by omega), one_pow, CharTwo.add_self_eq_zero, mul_zero], mul_sum]
  refine congrArg₂ _ (sum_congr rfl fun x hx => ?_) (sum_congr rfl fun x hx => ?_) <;> have hx := mem_range.1 hx
  · rw [o.field_pairs η x (hx.trans_le (Nat.le_add_right _ _)) _ (by norm_num), mul_sum]
    refine sum_congr rfl fun a _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun g _ => ?_
    simp only [twist, if_pos hx]
    split_ifs
    · rw [mul_pow, root_pow a 9 (Flat.cat 6 pt (drop 10 pt)) _ fun k => by unfold Flat.cat drop; split_ifs <;> rfl,
        root_pow a _ (Flat.cat 4 (drop 6 pt) (drop 14 pt)) _ fun k => by unfold Flat.cat drop; split_ifs <;> rfl]
      ring
    · simp
  · rw [o.field_pairs η _ (by omega) _ (by norm_num), mul_sum, mul_sum]
    refine sum_congr rfl fun a _ => ?_
    rw [mul_sum, mul_sum]
    refine sum_congr rfl fun g _ => ?_
    simp only [twist, if_neg (Nat.le_add_right _ x).not_gt, if_pos (Nat.add_lt_add_left hx _), Nat.add_sub_cancel_left]
    split_ifs
    · rw [mul_pow, mul_pow, mul_pow, mul_pow, r1, r1, r1, root_pow a 10 pt _ fun _ => rfl,
        root_pow a _ (drop 14 pt) (drop 14 fun k => sqrt^[a] (pt k)) fun _ => rfl]
      ring
    · simp

theorem ext_whole (pt : ℕ → E) : ext (o.hx + 16) (o.whole η) pt = ext (o.hx + 16) (o.first η) pt +
    eqv 2 (drop (o.hx + 14) pt) 1 * (1 + pt 13) * ∑ a : Fin 23, o.twisted η pt a ^ 2 ^ a.val := by
  have pos : 0 < 2 ^ (o.hx + 14) := by positivity
  let L (xh loc b : ℕ) : E := raise η 0 14 (o.power 1 xh loc b) + 1
  have side : ext (o.hx + 16) (o.whole η) pt + ext (o.hx + 16) (o.first η) pt = eqv 2 (drop (o.hx + 14) pt) 1 *
      ∑ l ∈ range (2 ^ (14 + o.hx)), eqv (14 + o.hx) pt l * L (l / 2 ^ 14) (l / 64 % 256) (l % 64) := by
    rw [ext, ext, ← sum_add_distrib]
    simp only [← mul_add]
    rw [show o.hx + 16 = o.hx + 14 + 2 by omega, split_drop, sum_eq_single 1 (fun sd _ h1 => by
      rw [sum_eq_zero fun l hl => ?_, mul_zero]
      have := mem_range.1 hl
      unfold whole first
      rcases Nat.lt_or_ge sd 1 with c | c
      · obtain rfl : sd = 0 := by omega
        rw [if_pos (by omega), if_pos (by omega), CharTwo.add_self_eq_zero, mul_zero]
      · have := Nat.mul_le_mul_left (2 ^ (o.hx + 14)) (show 2 ≤ sd by omega)
        rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), CharTwo.add_self_eq_zero, mul_zero]) (by simp),
      add_comm 14 o.hx]
    refine congrArg _ (sum_congr rfl fun l hl => congrArg _ ?_)
    have h1 := mem_range.1 hl
    have h2 : l / 2 ^ 14 < 2 ^ o.hx := Nat.div_lt_of_lt_mul (by rwa [← pow_add, add_comm])
    have e : 2 ^ (o.hx + 14) * 1 + l = 2 ^ 14 * 2 ^ o.hx + l := by ring
    rw [whole, first, if_neg (by omega), if_neg (by omega), if_pos (by omega), leaf, (div_mod h1 1).1, e,
      Nat.mul_add_div (by positivity), Nat.add_mod_left, Nat.mod_eq_of_lt h2,
      show (2 ^ 14 * 2 ^ o.hx + l) / 64 % 256 = l / 64 % 256 by omega, show (2 ^ 14 * 2 ^ o.hx + l) % 64 = l % 64 by omega]
  have node : ∀ xh, ∑ l ∈ range (2 ^ 14), eqv 14 pt l * L ((2 ^ 14 * xh + l) / 2 ^ 14) ((2 ^ 14 * xh + l) / 64 % 256)
      ((2 ^ 14 * xh + l) % 64) = (1 + pt 13) * (∑ i ∈ range (2 ^ 4), eqv 4 (drop 6 pt) i *
        ∑ k ∈ range (2 ^ (6 + 3)), eqv 9 (Flat.cat 6 pt (drop 10 pt)) k * (raise η 0 14 (o.field (2 ^ 4 * xh + i) k) + 1) +
      pt 10 * pt 11 * pt 12 * ∑ k ∈ range (2 ^ 10), eqv 10 pt k * (raise η 0 14 (o.field (2 ^ (o.hx + 4) + xh) k) + 1)) := by
    intro xh
    rw [split_drop 13 1, pow_one, sum_range_succ, sum_range_one, split_drop 10 3, sum_eq_zero (s := range (2 ^ 13)) fun l hl => by
      have := mem_range.1 hl
      simp only [L]
      rw [show o.power 1 _ _ _ = fun _ => 0 from funext fun t => by
        rw [power, if_neg one_ne_zero, if_neg (by omega), if_neg (by omega), if_neg (by omega)], raise_nil,
        CharTwo.add_self_eq_zero, mul_zero], mul_zero (eqv 1 (drop 13 pt) 1), add_zero]
    refine congrArg₂ _ (by simp [eqv, drop]) ?_
    simp only [split_sum 6 3, mul_sum]
    rw [sum_comm (s := range (2 ^ 4)), show (2 : ℕ) ^ 3 = 7 + 1 from rfl, sum_range_succ, sum_range_succ (n := 7),
      sum_eq_zero (s := range (2 ^ 4)) fun i _ => sum_eq_zero fun b _ => by
        rw [show o.field _ _ = fun _ => 0 from funext fun t => if_neg (by omega), raise_nil, CharTwo.add_self_eq_zero]; ring,
      add_zero]
    refine congrArg₂ _ (sum_congr rfl fun cw hc => ?_) (sum_congr rfl fun k hk => ?_)
    · have h1 := mem_range.1 hc
      rw [← mul_sum, split_drop 6 4, mul_sum]
      refine sum_congr rfl fun i hi => ?_
      rw [mul_sum, mul_sum]
      refine sum_congr rfl fun b hb => ?_
      have h2 : i < 16 := mem_range.1 hi
      have h3 : b < 64 := mem_range.1 hb
      simp only [L]
      rw [show o.power 1 _ _ _ = o.field (2 ^ 4 * xh + i) (2 ^ 6 * cw + b) from funext fun t => by
        rw [power, if_neg one_ne_zero, if_pos ⟨rfl, by omega⟩]; congr 1 <;> omega]
      ring
    · have h1 : k < 1024 := mem_range.1 hk
      simp only [L]
      rw [show o.power 1 _ _ _ = o.field (2 ^ (o.hx + 4) + xh) k from funext fun t => by
        rw [power, if_neg one_ne_zero, if_neg (by omega), if_pos ⟨rfl, by omega⟩]; congr 1 <;> omega,
        show eqv 3 (drop 10 pt) 7 = pt 10 * pt 11 * pt 12 by
          simp [eqv, drop, prod_range_succ, show Nat.testBit 7 1 = true by decide, show Nat.testBit 7 2 = true by decide]]
  rw [split_drop 14 o.hx] at side
  simp only [node] at side
  rw [twisted_pow, add_comm o.hx 4, split_sum 4 o.hx, add_comm 4 o.hx]
  refine (CharTwo.eq_add_iff_add_eq.2 (side.trans ?_)).trans (add_comm _ _)
  rw [mul_assoc (eqv 2 _ 1), mul_sum (range (2 ^ o.hx)) _ (pt 10 * pt 11 * pt 12), ← sum_add_distrib, mul_sum (range (2 ^ o.hx)) _ (1 + pt 13)]
  refine congrArg _ (sum_congr rfl fun xh _ => ?_)
  rw [mul_left_comm, mul_add, mul_sum, mul_left_comm (eqv o.hx _ xh)]
  exact congrArg _ (congrArg₂ _ (sum_congr rfl fun i _ => by ring) rfl)

/-! ## Sizes -/

/-- The greatest coordinates. -/
def full : Rows := ⟨0, 0, 0, 0, fun _ β _ => if β = 0 then 2 ^ 23 else 2 ^ 41⟩
theorem most_sum : ∀ t < 14, ∑ k ∈ range 412, full.field 0 k t ≤ 9 * 40957 * 2 ^ 41 ∧
    ∑ k ∈ range (2 ^ (6 + 4)), record k t < 2 ^ 68 := by decide +kernel

theorem field_le (h : o.Ok) (x m t : ℕ) : ∑ k ∈ range m, o.field x k t ≤ ∑ k ∈ range 412, full.field 0 k t := by
  refine (sum_le_sum_of_ne_zero (f := fun k => o.field x k t) (t := range 412) fun k _ hk =>
    mem_range.2 (by_contra fun c => hk (if_neg c))).trans (sum_le_sum fun k hk => ?_)
  simp only [field, if_pos (mem_range.1 hk)]
  refine Nat.mul_le_mul_left _ (sum_le_sum fun u _ => ?_)
  simp only [full]
  split_ifs with _ c
  · exact Nat.mul_le_mul_left _ (c ▸ (h.2.2 x u).1.le)
  · obtain ⟨d, e⟩ := Nat.exists_eq_add_of_le (Nat.pos_of_ne_zero c)
    exact Nat.mul_le_mul_left _ (e ▸ ((h.2.2 x u).2 d).le)
  · exact le_rfl

theorem node_le (z c : ℕ → ℕ → W) (sd xh y t : ℕ) :
    o.node z c sd xh y t ≤ ∑ loc ∈ range (2 ^ (4 + 4)), ∑ b ∈ range (2 ^ 6), o.power sd xh loc b t :=
  sum_le_sum fun _ _ => sum_le_sum fun _ _ => by split_ifs <;> simp

theorem node_most (h : o.Ok) (z c : ℕ → ℕ → W) (xh y t : ℕ) :
    o.node z c 1 xh y t ≤ 17 * ∑ k ∈ range 412, full.field 0 k t := by
  have most (x m) := o.field_le h x m t
  generalize ∑ k ∈ range 412, full.field 0 k t = M at most ⊢
  refine (o.node_le z c 1 xh y t).trans ?_
  rw [sum_pow_add 4 4, show (2 : ℕ) ^ 4 = 8 + 8 from rfl, sum_range_add, sum_eq_zero (s := range 8) (f := fun x => ∑ l ∈ range (8 + 8),
    ∑ b ∈ range (2 ^ 6), o.power 1 xh ((8 + 8) * (8 + x) + l) b t) fun _ _ => sum_eq_zero fun _ _ => sum_eq_zero fun _ _ => by
      rw [power, if_neg one_ne_zero, if_neg (by omega), if_neg (by omega), if_neg (by omega)], add_zero,
    sum_range_succ (n := 7), sum_comm, show 17 * M = 16 * M + M by ring]
  refine add_le_add ((sum_le_card_nsmul _ _ M fun i hi => ?_).trans (by simp)) ?_
  · have h1 := mem_range.1 hi
    refine le_trans ?_ ((sum_pow_add 6 3 _).symm.trans_le (most (i + 16 * xh) _))
    refine le_trans (le_of_eq (sum_congr rfl fun cw hc => sum_congr rfl fun b hb => ?_))
      (sum_le_sum_of_subset (range_subset_range.2 (by norm_num)))
    have h2 := mem_range.1 hc
    rw [power, if_neg one_ne_zero, if_pos ⟨rfl, by omega⟩]
    congr 1 <;> omega
  · refine le_trans (le_of_eq (sum_congr rfl fun i hi => sum_congr rfl fun b hb => ?_))
      ((sum_pow_add 6 4 _).symm.trans_le (most (2 ^ (o.hx + 4) + xh) _))
    have h1 := mem_range.1 hi
    rw [power, if_neg one_ne_zero, if_neg (by omega), if_pos ⟨rfl, by omega⟩]
    congr 1
    omega

theorem node_one (h : o.Ok) (z c : ℕ → ℕ → W) (xh y : ℕ) {t : ℕ} (ht : t < 14) :
    o.node z c 1 xh y t ≤ 17 * (9 * 40957 * 2 ^ 41) :=
  (o.node_most h z c xh y t).trans (Nat.mul_le_mul_left _ (most_sum t ht).1)

theorem node_two (z c : ℕ → ℕ → W) (xh y : ℕ) {t : ℕ} (ht : t < 14) : o.node z c 2 xh y t < 2 ^ 68 := by
  refine ((o.node_le z c 2 xh y t).trans (le_of_eq ?_)).trans_lt (most_sum t ht).2
  rw [sum_pow_add 6 4, ← sum_subset (s₁ := range (2 ^ 4)) (range_subset_range.2 (by norm_num)) fun loc _ hl =>
    sum_eq_zero fun b _ => by
      rw [power, if_neg two_ne_zero, if_neg (by omega), if_neg (by omega), if_neg fun c => hl (mem_range.2 c.2)]]
  refine sum_congr rfl fun loc hl => sum_congr rfl fun b _ => ?_
  rw [power, if_neg two_ne_zero, if_neg (by omega), if_neg (by omega), if_pos ⟨rfl, mem_range.1 hl⟩, add_comm]
  rfl
end Rows

end Aggregate.Registered
