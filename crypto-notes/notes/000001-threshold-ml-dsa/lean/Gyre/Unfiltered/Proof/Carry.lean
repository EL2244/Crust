import Gyre.Unfiltered.Proof.Base1
open Common

noncomputable section
namespace Gyre.Unfiltered
open Classical Finset

namespace Carry

def ind (p : Prop) : ℕ := if p then 1 else 0

theorem ind_eq (p : Prop) [Decidable p] : ind p = if p then 1 else 0 := by
  unfold ind
  congr

theorem two_bits (f : Fin (6 * 256) → ℕ → Prop) (b b' : Vec 6 Fq) (c : Fin (6 * 256)) {x y : ℕ} (hx : x < 2)
    (hy : y < 2) (hb : b c = x) (hb' : b' c = y) : two f b b' (b * b') c = ind (f c (2 * x + y)) := by
  simp only [two, Fin.sum_univ_four, Matrix.cons_val, Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.one_apply, hb, hb']
  interval_cases x <;> interval_cases y <;> simp [ind]

theorem wrap_top : ∀ T < 32, ∀ t < 32,
    ((if t / 8 < 2 * (T / 16 % 2) + T / 8 % 2 then 1 else 0) +
      (if 2 * (T / 16 % 2) + T / 8 % 2 = t / 8 then 1 else 0) *
        ((if t / 2 % 4 < 2 * (T / 4 % 2) + T / 2 % 2 then 1 else 0) +
          (if 2 * (T / 4 % 2) + T / 2 % 2 = t / 2 % 4 then 1 else 0) *
            (if t % 2 = 0 then 1 else T % 2)) : ℕ) = if t ≤ T then 1 else 0 := by
  decide +kernel

theorem wrap_bits {r t : ℕ} (hr : r < 2 ^ 23) (ht : t < 32) :
    ind (t / 8 < 2 * (r / 2 ^ 22 % 2) + r / 2 ^ 21 % 2) + ind (2 * (r / 2 ^ 22 % 2) + r / 2 ^ 21 % 2 = t / 8) *
      (ind (t / 2 % 4 < 2 * (r / 2 ^ 20 % 2) + r / 2 ^ 19 % 2) +
        ind (2 * (r / 2 ^ 20 % 2) + r / 2 ^ 19 % 2 = t / 2 % 4) * if t % 2 = 0 then 1 else r / 2 ^ 18 % 2) =
      ind (2 ^ 18 * t ≤ r) := by
  have h := wrap_top (r / 2 ^ 18) (by omega) t ht
  have h22 : r / 2 ^ 22 = r / 2 ^ 18 / 16 := by rw [Nat.div_div_eq_div_mul]; norm_num
  have h21 : r / 2 ^ 21 = r / 2 ^ 18 / 8 := by rw [Nat.div_div_eq_div_mul]; norm_num
  have h20 : r / 2 ^ 20 = r / 2 ^ 18 / 4 := by rw [Nat.div_div_eq_div_mul]; norm_num
  have h19 : r / 2 ^ 19 = r / 2 ^ 18 / 2 := by rw [Nat.div_div_eq_div_mul]; norm_num
  have ht : 2 ^ 18 * t ≤ r ↔ t ≤ r / 2 ^ 18 := by omega
  rw [h22, h21, h20, h19, ht, ind_eq, ind_eq, ind_eq, ind_eq, ind_eq, h]

def bor (x y z : ℕ) : ℕ := if x < y + z then 1 else 0

theorem bor_lt (x y z : ℕ) : bor x y z < 2 := by
  unfold bor
  split_ifs <;> omega

theorem borrow_bits {x y z : ℕ} (hx : x < 2) (hy : y < 2) (hz : z < 2) :
    (2 : Fq)⁻¹ • ((x : Fq) + y - 2 • (x * y) - x + y) + (1 - (x + y - 2 • (x * y))) * z = bor x y z := by
  have h2 : (2 : Fq) ≠ 0 := by decide
  have : (2 : Fq)⁻¹ • ((x : Fq) + y - 2 • (x * y) - x + y) = y - x * y := by
    rw [smul_eq_mul, inv_mul_eq_iff_eq_mul₀ h2]
    ring
  rw [this]
  interval_cases x <;> interval_cases y <;> interval_cases z <;> norm_num [bor]

def last (u s w : ℕ) : ℕ := bor (u / 2 ^ 3 % 2) (s / 2 ^ 3 % 2) (bor (u / 2 ^ 2 % 2) (s / 2 ^ 2 % 2)
  (bor (u / 2 ^ 1 % 2) (s / 2 ^ 1 % 2) (bor (u / 2 ^ 0 % 2) (s / 2 ^ 0 % 2) (1 - w))))

theorem last_spec : ∀ u < 16, ∀ s < 16, ∀ w < 2,
    s + 1 ≤ u + w + 16 * last u s w ∧ u + w + 16 * last u s w < s + 17 := by
  decide +kernel

theorem last_mod (u r w : ℕ) : last u (r % 16) w = last u r w := by
  unfold last
  rw [show r % 16 / 2 ^ 3 % 2 = r / 2 ^ 3 % 2 by omega, show r % 16 / 2 ^ 2 % 2 = r / 2 ^ 2 % 2 by omega,
    show r % 16 / 2 ^ 1 % 2 = r / 2 ^ 1 % 2 by omega, show r % 16 / 2 ^ 0 % 2 = r / 2 ^ 0 % 2 by omega]

theorem borrows {u w : ℕ} (r : ℕ) (hu : u < 16) (hw : w < 2) :
    ∃ e < 16, e + r % 16 + 1 = u + w + 16 * last u r w := by
  have h := last_spec u hu (r % 16) (Nat.mod_lt _ (by norm_num)) w hw
  rw [last_mod] at h
  exact ⟨u + w + 16 * last u r w - r % 16 - 1, by omega, by omega⟩

def wraps (d R : Fq) : ℕ := ind (2 ^ 18 * th d ≤ R.val)

theorem wraps_cases (d R : Fq) :
    wraps d R = 1 ∧ 2 ^ 18 * th d ≤ R.val ∨ wraps d R = 0 ∧ R.val < 2 ^ 18 * th d := by
  rw [wraps, ind_eq]
  split_ifs <;> omega

theorem th_le (d : Fq) : 2 ^ 18 * th d + d.val ≤ 8380417 := by
  have : d.val < 8380417 := ZMod.val_lt d
  have : th d = (8380417 - d.val) / 2 ^ 18 := rfl
  omega

theorem lift_add (d R : Fq) : lift d (d + R) = d.val + R.val - q * wraps d R := by
  have hR : R.val < 8380417 := ZMod.val_lt R
  have ht := th_le d
  have hw := wraps_cases d R
  have hq : ((q : ℕ) : Fq) = 0 := ZMod.natCast_self q
  obtain ⟨a, ha, hl⟩ : ∃ a < q, a + 2 ^ 18 * th d + q * wraps d R = R.val + q :=
    ⟨R.val + q - 2 ^ 18 * th d - q * wraps d R, by simp only [q]; omega, by simp only [q]; omega⟩
  have h : d + R - (off d : ℤ) = (a : Fq) := by
    have := congrArg (Nat.cast : ℕ → Fq) hl
    simp only [Nat.cast_add, Nat.cast_mul, hq, ZMod.natCast_zmod_val, Nat.cast_pow, Nat.cast_ofNat] at this
    simp only [off, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_natCast, hq, ZMod.natCast_zmod_val,
      Int.cast_pow, Int.cast_ofNat]
    linear_combination -this
  rw [lift, h, ZMod.val_cast_of_lt ha, off]
  zify at hl
  linear_combination hl

theorem digit_eq (d R : Fq) (u : ZMod 16) {e z : ℕ} (he : e < 16)
    (h : e + R.val % 16 + 1 = u.val + wraps d R + 16 * z) :
    (u - (lift d (d + R) : ℤ) + (d.val : ℕ) - 1 : ZMod 16).val = e := by
  have hq : ((q : ℕ) : ZMod 16) = 1 := by decide
  have h16 : (16 : ZMod 16) = 0 := by decide
  have h' := congrArg (Nat.cast : ℕ → ZMod 16) h
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat, ZMod.natCast_mod, ZMod.natCast_zmod_val, h16,
    zero_mul, add_zero] at h'
  have : (u - (lift d (d + R) : ℤ) + (d.val : ℕ) - 1 : ZMod 16) = e := by
    rw [lift_add]
    simp only [Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_natCast, hq]
    linear_combination -h'
  rw [this, ZMod.val_cast_of_lt he]

end Carry

theorem carry : Carry := by
  intro d R u b ub p inner outer wrap B
  funext c
  have m (a : ℕ) : a % 2 < 2 := Nat.mod_lt _ (by norm_num)
  have two (f : Fin (6 * 256) → ℕ → Prop) (i j : ℕ) := Carry.two_bits f (b i) (b j) c (m _) (m _) rfl rfl
  have hw : wrap c = Carry.wraps (d c) (R c) := by
    have := Carry.th_le (d c)
    rw [Carry.wraps, ← Carry.wrap_bits ((ZMod.val_lt (R c)).trans (by norm_num)) (by omega)]
    simp only [wrap, outer, inner, Pi.add_apply, Pi.mul_apply, two, Nat.cast_add, Nat.cast_mul, Nat.cast_ite,
      Nat.cast_one, b]
  have hB (i : ℕ) (last : Vec 6 Fq) {z : ℕ} (hz : z < 2) (hl : last c = z) :
      B i last c = Carry.bor ((u c).val / 2 ^ i % 2) ((R c).val / 2 ^ i % 2) z := by
    rw [← Carry.borrow_bits (m _) (m _) hz, ← hl]
    simp only [B, p, ub, b, Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.smul_apply, Pi.one_apply]
  have ho : Carry.wraps (d c) (R c) < 2 := by have := Carry.wraps_cases (d c) (R c); omega
  have h0 : (1 - wrap) c = (1 - Carry.wraps (d c) (R c) : ℕ) := by
    rw [Nat.cast_sub (by omega), ← hw, Nat.cast_one, Pi.sub_apply, Pi.one_apply]
  have h3 : B 3 (B 2 (B 1 (B 0 (1 - wrap)))) c = Carry.last (u c).val (R c).val (Carry.wraps (d c) (R c)) :=
    hB 3 _ (Carry.bor_lt ..) (hB 2 _ (Carry.bor_lt ..) (hB 1 _ (Carry.bor_lt ..) (hB 0 _ (by omega) h0)))
  obtain ⟨e, he, h⟩ := Carry.borrows (R c).val (ZMod.val_lt (u c)) ho
  have hd : digits d (w1Of d (d + R) u) c = e := congrArg Nat.cast (Carry.digit_eq (d c) (R c) (u c) he h)
  have h' := congrArg (Nat.cast : ℕ → Fq) h
  rw [Nat.cast_add, Nat.cast_add, Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_one] at h'
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.one_apply, h3, hw, hd]
  rw [nsmul_eq_mul]
  linear_combination -h'

end Gyre.Unfiltered
