import Refine.GlazeLasting.Proof.Arith.Base
/-! # Sums, differences, products and casts -/
noncomputable section
namespace Refine.GlazeLasting.Arith.Own
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_lasting Classical Finset
open MoulinUnaided.Ring (big three lt64)

theorem zero_eq : zq.Zq.ZERO = Array.make 3#usize [0#u64, 0#u64, 0#u64] := by unfold zq.Zq.ZERO; exact Std.Array.ext _ _ (by simp)
theorem zero : IsZ zq.Zq.ZERO 0 := by
  rw [zero_eq]; simpa using isZ_make (a := 0#u64) (b := 0#u64) (c := 0#u64) (n := 0) (by simp) (by simp) (by simp) (by simp)
theorem one : IsZ zq.Zq.ONE 1 := by
  unfold zq.Zq.ONE; simpa using isZ_make (a := 1#u64) (b := 0#u64) (c := 0#u64) (n := 1) (by simp) (by simp) (by simp) (by simp [Q])
theorem IsZ.to {x u v} (h : IsZ x u) (e : u = v) : IsZ x v := e ▸ h
theorem cast_val (u : ZQ) : ((u.val : ℕ) : ZQ) = u := ZMod.natCast_zmod_val u
@[step] theorem add_spec {x y u v} (hx : IsZ x u) (hy : IsZ y v) : zq.Zq.Insts.CoreOpsArithAddZqZq.add x y ⦃ r => IsZ r (u + v) ⦄ := by
  obtain ⟨a, b, c, rfl, ha, hb, hc, e, lt⟩ := IsZ.parts hx
  obtain ⟨a', b', c', rfl, ha', hb', hc', e', lt'⟩ := IsZ.parts hy
  unfold zq.Zq.Insts.CoreOpsArithAddZqZq.add
  have := limb_val
  step*
  simp only [Array.make_val, List.getElem_cons_zero, List.getElem_cons_succ] at *
  subst_vars
  have : i7.val < 2 ^ 44 ∧ i9.val < 2 ^ 44 ∧ i7.val + 2 ^ 44 * i9.val + 2 ^ 88 * (core.num.U64.wrapping_add (core.num.U64.wrapping_add i10 i11) i13).val = u.val + v.val := by
    rw [← e, ← e']; clear e e' hx hy
    simp (disch := omega) only [UScalar.val_and, wadd, mod64, Nat.shiftRight_eq_div_pow, Nat.and_two_pow_sub_one_eq_mod, *]
    clear * - ha hb hc ha' hb' hc'; omega
  refine spec_mono (settle_spec _ _ _ this.1 this.2.1 (by omega) (by omega)) fun r hr => IsZ.to hr ?_
  rw [this.2.2, Nat.cast_add, cast_val, cast_val]
theorem and_sign {t m : ℕ} (ht : t ≤ 1) (h : m = (2 ^ 64 - t) % 2 ^ 64) : 10239 &&& m = 10239 * t := by
  obtain rfl | rfl : t = 0 ∨ t = 1 := by omega
  all_goals rw [h]; decide +kernel
theorem borrow {a k A : ℕ} (ha : a < 2 ^ 44) (hk : k ≤ 2 ^ 44) (h : A = (a + (2 ^ 64 - k)) % 2 ^ 64) :
    ∃ s ≤ 1, A / 2 ^ 63 = s ∧ A % 2 ^ 44 < 2 ^ 44 ∧ A % 2 ^ 44 + k = a + 2 ^ 44 * s := by
  by_cases c : a < k
  · have : A = a + (2 ^ 64 - k) := by rw [h, Nat.mod_eq_of_lt (by omega)]
    exact ⟨1, le_rfl, by omega, by omega, by omega⟩
  · have : A = a - k := by rw [h, show a + (2 ^ 64 - k) = a - k + 2 ^ 64 by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    exact ⟨0, by omega, by omega, by omega, by omega⟩
theorem twice_off {a k s : ℕ} (hk : k < 2 ^ 44) (hs : s ≤ 1) : ((a + (2 ^ 64 - k)) % 2 ^ 64 + (2 ^ 64 - s)) % 2 ^ 64 = (a + (2 ^ 64 - (k + s))) % 2 ^ 64 := by
  rw [Nat.mod_add_mod, show a + (2 ^ 64 - k) + (2 ^ 64 - s) = a + (2 ^ 64 - (k + s)) + 2 ^ 64 by omega, Nat.add_mod_right]
theorem sub_nat {a b c a' b' c' A B C A1 B1 x y z : ℕ} (ha : a < 2 ^ 44) (hb : b < 2 ^ 44) (hc : c < 2 ^ 44) (ha' : a' < 2 ^ 44) (hb' : b' < 2 ^ 44)
    (hc' : c' < 2 ^ 44) (lt : a + 2 ^ 44 * b + 2 ^ 88 * c < 2 ^ 132 - 10239) (lt' : a' + 2 ^ 44 * b' + 2 ^ 88 * c' < 2 ^ 132 - 10239)
    (hA : A = (a + (2 ^ 64 - a')) % 2 ^ 64) (hB : B = ((b + (2 ^ 64 - b')) % 2 ^ 64 + (2 ^ 64 - A / 2 ^ 63)) % 2 ^ 64)
    (hC : C = ((c + (2 ^ 64 - c')) % 2 ^ 64 + (2 ^ 64 - B / 2 ^ 63)) % 2 ^ 64)
    (hA1 : A1 = (A % 2 ^ 44 + (2 ^ 64 - (10239 &&& (2 ^ 64 - C / 2 ^ 63) % 2 ^ 64))) % 2 ^ 64) (hB1 : B1 = (B % 2 ^ 44 + (2 ^ 64 - A1 / 2 ^ 63)) % 2 ^ 64)
    (hx : x = A1 % 2 ^ 44) (hy : y = B1 % 2 ^ 44) (hz : z = (C % 2 ^ 44 + (2 ^ 64 - B1 / 2 ^ 63)) % 2 ^ 64 % 2 ^ 44) :
    x < 2 ^ 44 ∧ y < 2 ^ 44 ∧ z < 2 ^ 44 ∧ ((x + 2 ^ 44 * y + 2 ^ 88 * z + (a' + 2 ^ 44 * b' + 2 ^ 88 * c') = a + 2 ^ 44 * b + 2 ^ 88 * c) ∨
      x + 2 ^ 44 * y + 2 ^ 88 * z + (a' + 2 ^ 44 * b' + 2 ^ 88 * c') = a + 2 ^ 44 * b + 2 ^ 88 * c + (2 ^ 132 - 10239)) ∧
      x + 2 ^ 44 * y + 2 ^ 88 * z < 2 ^ 132 - 10239 := by
  obtain ⟨s, hs, e0, l0, e0'⟩ := borrow ha ha'.le hA
  rw [e0, twice_off hb' hs] at hB
  obtain ⟨t, ht, e1, l1, e1'⟩ := borrow hb (by omega) hB
  rw [e1, twice_off hc' ht] at hC
  obtain ⟨w, hw, e2, l2, e2'⟩ := borrow hc (by omega) hC
  rw [e2, and_sign hw rfl] at hA1
  obtain ⟨p, hp, e3, l3, e3'⟩ := borrow l0 (by omega) hA1
  rw [e3] at hB1
  obtain ⟨q, hq, e4, l4, e4'⟩ := borrow l1 (by omega) hB1
  rw [e4] at hz
  obtain ⟨o, ho, -, l5, e5'⟩ := borrow l2 (k := q) (by omega) rfl
  rw [← hx] at l3 e3'; rw [← hy] at l4 e4'; rw [← hz] at l5 e5'
  clear hA hB hC hA1 hB1 hx hy hz e0 e1 e2 e3 e4
  generalize A % 2 ^ 44 = ra, B % 2 ^ 44 = rb, C % 2 ^ 44 = rc at *
  have sum : x + 2 ^ 44 * y + 2 ^ 88 * z + (a' + 2 ^ 44 * b' + 2 ^ 88 * c') + 10239 * w = a + 2 ^ 44 * b + 2 ^ 88 * c + 2 ^ 132 * (w + o) := by omega
  have low : ra + 2 ^ 44 * rb + 2 ^ 88 * rc + (a' + 2 ^ 44 * b' + 2 ^ 88 * c') = a + 2 ^ 44 * b + 2 ^ 88 * c + 2 ^ 132 * w := by omega
  have b1 : x + 2 ^ 44 * y + 2 ^ 88 * z < 2 ^ 132 := by clear * - l3 l4 l5; omega
  have b2 : ra + 2 ^ 44 * rb + 2 ^ 88 * rc < 2 ^ 132 := by clear * - l0 l1 l2; omega
  refine ⟨l3, l4, l5, ?_⟩
  generalize x + 2 ^ 44 * y + 2 ^ 88 * z = X, ra + 2 ^ 44 * rb + 2 ^ 88 * rc = R, a + 2 ^ 44 * b + 2 ^ 88 * c = U, a' + 2 ^ 44 * b' + 2 ^ 88 * c' = V at *
  clear * - sum low b1 b2 lt lt' hw ho
  obtain rfl | rfl : w = 0 ∨ w = 1 := by omega
  all_goals obtain rfl | rfl : o = 0 ∨ o = 1 := by omega
  all_goals omega
theorem isZ_of {a b c : U64} {u : ZQ} (ha : a.val < 2 ^ 44) (hb : b.val < 2 ^ 44) (hc : c.val < 2 ^ 44)
    (lt : a.val + 2 ^ 44 * b.val + 2 ^ 88 * c.val < 2 ^ 132 - 10239) (h : ((a.val + 2 ^ 44 * b.val + 2 ^ 88 * c.val : ℕ) : ZQ) = u) :
    IsZ (Array.make 3#usize [a, b, c]) u := h ▸ isZ_make ha hb hc (Nat.mod_eq_of_lt lt).symm
@[step] theorem sub_spec {x y u v} (hx : IsZ x u) (hy : IsZ y v) : zq.Zq.Insts.CoreOpsArithSubZqZq.sub x y ⦃ r => IsZ r (u - v) ⦄ := by
  obtain ⟨a, b, c, rfl, ha, hb, hc, e, lt⟩ := IsZ.parts hx
  obtain ⟨a', b', c', rfl, ha', hb', hc', e', lt'⟩ := IsZ.parts hy
  unfold zq.Zq.Insts.CoreOpsArithSubZqZq.sub
  have := fold_val
  step*
  simp only [Array.make_val, List.getElem_cons_zero, List.getElem_cons_succ] at *
  subst_vars
  have := sub_nat ha hb hc ha' hb' hc' (by omega) (by omega) rfl rfl rfl rfl rfl (x := i20.val) (y := i22.val) (z := i28.val) ?_ ?_ ?_
  · refine isZ_of this.1 this.2.1 this.2.2.1 this.2.2.2.2 (eq_sub_of_add_eq ?_)
    rw [← cast_val u, ← cast_val v, ← e, ← e', ← Nat.cast_add]
    rcases this.2.2.2.1 with h | h
    · rw [h]
    · exact cast_eq (k := 0) (l := 1) (by rw [h]; ring)
  all_goals clear e e'; simp only [UScalar.val_and, wsub, Nat.shiftRight_eq_div_pow, Nat.and_two_pow_sub_one_eq_mod, *]
@[step] theorem neg_spec {x u} (hx : IsZ x u) : zq.Zq.Insts.CoreOpsArithNegZq.neg x ⦃ r => IsZ r (-u) ⦄ :=
  spec_mono (sub_spec zero hx) fun _ h => IsZ.to h (zero_sub u)
@[step] theorem from_u64_spec (x : U64) : zq.Zq.from_u64 x ⦃ r => IsZ r (x.val : ℕ) ⦄ := by
  unfold zq.Zq.from_u64
  have := limb_val; have := lt64 x
  step*
  refine isZ_make ?_ ?_ (by simp) ?_
  all_goals simp only [UScalar.val_and, Nat.shiftRight_eq_div_pow, Nat.and_two_pow_sub_one_eq_mod, Q_val, *]
  · omega
  · omega
  · show _ + _ + 2 ^ 88 * 0 = _; omega
theorem or_up {lo v k : ℕ} (h : lo < 2 ^ k) : lo ||| v * 2 ^ k = lo + v * 2 ^ k := by rw [Nat.or_comm, MoulinUnaided.Ring.or_add h, Nat.add_comm]
@[step] theorem from_words_spec (low : U128) (top : U64) : zq.Zq.from_words low top ⦃ r => IsZ r (low.val + 2 ^ 128 * top.val : ℕ) ⦄ := by
  unfold zq.Zq.from_words
  have := limb_val; have := lt64 top; have := lt128 low
  iterate 13 step
  have : i3.val = low.val % 2 ^ 44 ∧ i8.val = low.val / 2 ^ 44 % 2 ^ 44 ∧ i12.val = low.val / 2 ^ 88 + top.val * 2 ^ 40 := by
    simp only [UScalar.val_and, UScalar.val_or, to64, to128, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, Nat.and_two_pow_sub_one_eq_mod, U128.size, U128.numBits, UScalarTy.numBits, *]
    refine ⟨by omega, by omega, ?_⟩
    rw [Nat.mod_eq_of_lt (by omega), or_up (by omega)]
  refine spec_mono (fold_spec _ _ _ (by omega) (by omega) (by omega)) fun r hr => IsZ.to hr (congrArg _ (by omega))

end Refine.GlazeLasting.Arith.Own
