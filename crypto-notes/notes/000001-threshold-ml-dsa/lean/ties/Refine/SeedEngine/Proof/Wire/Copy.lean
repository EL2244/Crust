import Refine.SeedEngine.Statement.Bytes
import Refine.SeedEngine.Proof.Fields
import Refine.Mldsa.Proof.Scalar
/-! # Runs of bits -/
noncomputable section
namespace Refine.SeedEngine.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine _root_.SeedEngine

namespace Copy
theorem usize_max (W : Words64) : Usize.max = 2 ^ 64 - 1 := by rw [Usize.max, Usize.numBits, UScalarTy.numBits, W]
theorem bit_set (l : List U64) (k : ℕ) (v : U64) (hk : k < l.length) (i : ℕ) :
    bit (l.set k v) i = if i / 64 = k then v.val.testBit (i % 64) else bit l i := by
  rw [bit_eq, bit_eq]
  split
  · rename_i c; subst c; simp [List.getElem!_eq_getElem?_getD, List.getElem?_set_self hk]
  · rename_i c; simp [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm c)]
theorem bit_at (l : List U64) (k j : ℕ) (hk : k < l.length) (hj : j < 64) : (l[k]).val.testBit j = bit l (64 * k + j) := by
  rw [bit_eq, show (64 * k + j) / 64 = k by omega, show (64 * k + j) % 64 = j by omega, getElem!_pos l _ hk]
theorem shl_bit {x y : U64} {s : ℕ} (h : y.val = x.val <<< s % U64.size) (j : ℕ) (hj : j < 64) :
    y.val.testBit j = (decide (s ≤ j) && x.val.testBit (j - s)) := by
  rw [h, show U64.size = 2 ^ 64 by simp [U64.size, U64.numBits], Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft]; simp [hj]

/-- r is target with the first d bits of the run in place. -/
def Done (target source : List U64) (t f d : ℕ) (r : List U64) : Prop :=
  r.length = target.length ∧ ∀ i, bit r i = if t ≤ i ∧ i < t + d then bit source (f + (i - t)) else bit target i

theorem loop_spec (W : Words64) (target source r : Slice U64) (t f len d : Usize) (ht : target.val.length < 2 ^ 56)
    (hs : source.val.length < 2 ^ 56) (h1 : t.val + len.val ≤ 64 * target.val.length) (h2 : f.val + len.val ≤ 64 * source.val.length)
    (hz : ∀ i < len.val, bit target.val (t.val + i) = false) (hd : d.val ≤ len.val) (h : Done target.val source.val t.val f.val d.val r.val) :
    wire.copy_bits_loop r t source f len d ⦃ y => Done target.val source.val t.val f.val len.val y.val ⦄ := by
  have M := usize_max W
  unfold wire.copy_bits_loop
  refine loop.spec_decr_nat (fun s => len.val - s.2.val)
    (fun s => s.2.val ≤ len.val ∧ Done target.val source.val t.val f.val s.2.val s.1.val) _ _ _ ?_ ⟨hd, h⟩
  clear hd h r d
  rintro ⟨r, d⟩ ⟨hd, hl, hr⟩
  dsimp only at hd hl hr
  simp only [wire.copy_bits_loop.body]
  split
  · rename_i c
    have c : d.val < len.val := by scalar_tac
    step as ⟨a, ha⟩
    step as ⟨b, hb⟩
    step as ⟨i, hi⟩
    step as ⟨room, hroom⟩
    step as ⟨i1, hi1⟩
    apply WP.spec_bind (Pₘ := fun (k : Usize) => k.val = min (len.val - d.val) (64 - b.val % 64))
    · split
      · step as ⟨k, hk⟩
        scalar_tac
      · rw [WP.spec_ok]; scalar_tac
    intro k hk
    step as ⟨i2, hi2⟩
    step as ⟨w, hw⟩
    step as ⟨i4, hi4⟩
    step as ⟨x, hx⟩
    step as ⟨i5, hi5⟩
    step as ⟨i6, hi6⟩
    have xb : ∀ j, a.val % 64 + j < 64 → x.val.testBit j = bit source.val (a.val + j) := fun j hj => by
      rw [hx, Nat.testBit_shiftRight, hw, bit_at _ _ _ _ (by omega)]; congr 1; omega
    apply WP.spec_bind (Pₘ := fun (x1 : U64) => ∀ j < k.val, x1.val.testBit j = bit source.val (a.val + j))
    · split
      · rename_i c1
        have c1 : 64 < i6.val := by scalar_tac
        step as ⟨i7, hi7⟩
        step as ⟨i8, hi8⟩
        step as ⟨w1, hw1⟩
        step as ⟨i10, hi10⟩
        step as ⟨i11, hi11⟩
        step as ⟨y, hy⟩
        intro j hj
        rw [UScalar.val_or, Nat.testBit_or, shl_bit hy j (by omega)]
        by_cases c2 : a.val % 64 + j < 64
        · rw [xb j c2, decide_eq_false (by omega)]; simp
        · have : w.val < 2 ^ 64 := w.hBounds
          rw [hx, Nat.testBit_shiftRight, Nat.testBit_lt_two_pow (this.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega))),
            decide_eq_true (by omega), hw1, bit_at _ _ _ _ (by omega), Bool.false_or, Bool.true_and]
          congr 1; omega
      · rename_i c1
        have c1 : i6.val ≤ 64 := by scalar_tac
        rw [WP.spec_ok]
        exact fun j hj => xb j (by omega)
    intro x1 hx1
    apply WP.spec_bind (Pₘ := fun (x2 : U64) => ∀ j < 64, x2.val.testBit j = (decide (j < k.val) && bit source.val (a.val + j)))
    · split
      · rename_i c1
        have c1 : k.val < 64 := by scalar_tac
        step as ⟨i7, hi7⟩
        have p : 2 ^ k.val < 2 ^ 64 := Nat.pow_lt_pow_right (by norm_num) c1
        have e7 : i7.val = 2 ^ k.val := by
          rw [hi7, Nat.shiftLeft_eq, one_mul]; exact Nat.mod_eq_of_lt (by simpa [U64.size, U64.numBits] using p)
        have := Nat.two_pow_pos k.val
        step as ⟨i8, hi8⟩
        intro j hj
        rw [UScalar.val_and, hi8, e7, Nat.testBit_and, Nat.testBit_two_pow_sub_one]
        by_cases c2 : j < k.val
        · rw [hx1 j c2]; simp [c2]
        · simp [c2]
      · rename_i c1
        have c1 : 64 ≤ k.val := by scalar_tac
        rw [WP.spec_ok]
        intro j hj
        rw [hx1 j (by omega), decide_eq_true (by omega), Bool.true_and]
    intro x2 hx2
    step as ⟨i7, hi7⟩
    step as ⟨y, hy⟩
    step as ⟨i9, hi9⟩
    step as ⟨u, hu⟩
    step as ⟨v, hv⟩
    step as ⟨s, hs'⟩
    step as ⟨d2, hd2⟩
    refine ⟨by omega, ⟨by simpa [hs'] using hl, fun j => ?_⟩, by omega⟩
    have es : s.val = r.val.set i9.val v := by rw [hs']; simp
    rw [es, bit_set _ _ _ (by omega)]
    by_cases c1 : j / 64 = i9.val
    · rw [if_pos c1, hv, UScalar.val_or, Nat.testBit_or, shl_bit hy _ (by omega), hx2 _ (by omega), hu, bit_at _ _ _ _ (by omega),
        show 64 * i9.val + j % 64 = j by omega, hr j]
      by_cases c2 : j < b.val
      · rw [decide_eq_false (by omega), Bool.false_and, Bool.or_false]
        exact if_congr (by omega) rfl rfl
      · by_cases c3 : j < b.val + k.val
        · have := hz (j - t.val) (by omega)
          rw [show t.val + (j - t.val) = j by omega] at this
          rw [if_neg (by omega), this, if_pos (by omega), decide_eq_true (by omega), decide_eq_true (by omega)]
          simp only [Bool.false_or, Bool.true_and]; congr 1; omega
        · rw [decide_eq_false (p := _ < k.val) (by omega), if_neg (by omega), if_neg (by omega)]; simp
    · rw [if_neg c1, hr j]
      exact if_congr (by omega) rfl rfl
  · rename_i c
    have c : d.val = len.val := by scalar_tac
    rw [WP.spec_ok]
    exact ⟨hl, c ▸ hr⟩
end Copy
open Copy

variable (W : Words64)
include W
@[step] theorem copy_bits_spec (target source : Slice U64) (to' from' len : Usize) (ht : target.val.length < 2 ^ 56)
    (hs : source.val.length < 2 ^ 56) (h1 : to'.val + len.val ≤ 64 * target.val.length) (h2 : from'.val + len.val ≤ 64 * source.val.length)
    (hz : ∀ i < len.val, bit target.val (to'.val + i) = false) :
    wire.copy_bits target to' source from' len ⦃ r => r.val.length = target.val.length ∧ ∀ i, bit r.val i =
      if to'.val ≤ i ∧ i < to'.val + len.val then bit source.val (from'.val + (i - to'.val)) else bit target.val i ⦄ := by
  have M := usize_max W
  have none : Done target.val source.val to'.val from'.val 0 target.val := ⟨rfl, fun i => by rw [if_neg (by omega)]⟩
  unfold wire.copy_bits
  step as ⟨b, hb⟩
  apply WP.spec_bind (Pₘ := fun (p : Slice U64 × Usize) => p.2.val ≤ len.val ∧ Done target.val source.val to'.val from'.val p.2.val p.1.val)
  · split
    · step as ⟨b1, hb1⟩
      split
      · step as ⟨i, hi⟩
        step as ⟨d, hd⟩
        step as ⟨i1, hi1⟩
        step as ⟨i2, hi2⟩
        step as ⟨i3, hi3⟩
        step as ⟨s, back, s1, s2, s3⟩
        step as ⟨i4, hi4⟩
        step as ⟨i5, hi5⟩
        step as ⟨i6, hi6⟩
        step as ⟨u, u1, u2⟩
        have z1 : from'.val % 64 = 0 := by rw [← hb]; assumption
        have z2 : to'.val % 64 = 0 := by rw [← hb1]; assumption
        have : s.length = u.length := by omega
        step as ⟨y, hy⟩
        have lu : u.val.length = i6.val - i4.val := u2
        refine ⟨by omega, by simp [s3], fun j => ?_⟩
        rw [s3, hy, bit_eq, bit_eq, bit_eq, Slice.setSlice!_val]
        split
        · rw [List.getElem!_setSlice!_middle _ _ _ _ (by omega), u1, List.getElem!_slice _ _ _ _ (by omega),
            show (from'.val + (j - to'.val)) % 64 = j % 64 by omega, show (from'.val + (j - to'.val)) / 64 = i4.val + (j / 64 - i1.val) by omega]
        · rw [List.getElem!_setSlice!_same _ _ _ _ (by omega)]
      · rw [WP.spec_ok]; exact ⟨by simp, none⟩
    · rw [WP.spec_ok]; exact ⟨by simp, none⟩
  · rintro ⟨r, d⟩ ⟨hd, h⟩
    exact loop_spec W target source r to' from' len d ht hs h1 h2 hz hd h
omit W
theorem copies : Copies := fun W t s a b n ht hs h1 h2 hz => copy_bits_spec W t s a b n ht hs h1 h2 hz

end Refine.SeedEngine.Proof
