import Common.Regularity.Proof.Span
/-! # One coefficient: high bits, low bits and Power2Round -/
noncomputable section
namespace Common.Regularity
open Classical

/-- HighBits of one coefficient. -/
abbrev hi (r : Fq) : ZMod 16 := useHint false r
/-- LowBits of one coefficient. -/
abbrev lo (r : Fq) : ℤ := (decompose r).2
/-- MakeHint of one coefficient. -/
def hint (z r : Fq) : Bool := hi r ≠ hi (r + z)
theorem highBits_apply (w : Vec 6 Fq) (k) : highBits w k = hi (w k) := rfl
theorem lowBits_apply (w : Vec 6 Fq) (k) : lowBits w k = lo (w k) := rfl
theorem makeHint_apply (z r : Vec 6 Fq) (k) : makeHint z r k = hint (z k) (r k) := by
  rw [makeHint_form, highBits_apply, highBits_apply]; rfl

theorem q_zero : (8380417 : Fq) = 0 := by exact_mod_cast ZMod.natCast_self q

/-- An integer in `[0, q)` is the value of its class. -/
theorem val_of_int {x : Fq} {m : ℤ} (hx : x = (m : Fq)) (h0 : 0 ≤ m) (h1 : m < 8380417) : (x.val : ℤ) = m := by
  rw [hx, ZMod.val_intCast]; exact Int.emod_eq_of_lt h0 h1

/-- Two integers with one class differ by a multiple of `q`. -/
theorem dvd_of_cast {a b : ℤ} (h : (a : Fq) = b) : (8380417 : ℤ) ∣ b - a :=
  (ZMod.intCast_eq_intCast_iff_dvd_sub a b q).1 h

theorem cast16 (w : ZMod 16) (j : ℤ) : (j : ZMod 16) = w ↔ j % 16 = w.val := by
  rw [← ZMod.val_injective 16 |>.eq_iff, ← Int.natCast_inj, ZMod.val_intCast]; rfl

/-- The parts of `r`: a digit `h` below 16 gives its high bits, and `r` is `523776 h` plus its low bits, up to one `q`. The
low bits reach `-261888` only where `q` is added, and there `h` is 0. -/
theorem parts (r : Fq) : ∃ h : ℤ, 0 ≤ h ∧ h < 16 ∧ hi r = (h : ZMod 16) ∧
    ((r.val : ℤ) = 523776 * h + lo r ∧ -261888 < lo r ∨
      (r.val : ℤ) = 523776 * h + lo r + 8380417 ∧ h = 0) ∧ -261888 ≤ lo r ∧ lo r ≤ 261888 := by
  have hlt : (r.val : ℤ) < 8380417 := by exact_mod_cast ZMod.val_lt r
  have h0 : (0 : ℤ) ≤ r.val := Int.natCast_nonneg _
  (unfold hi lo; rewrite [useHint_fun]; beta_reduce; rewrite [decompose_fun]; beta_reduce; unfold modpm)
  simp only [q, Nat.cast_ofNat, Bool.false_eq_true, if_false]
  split_ifs <;> simp only at * <;> refine ⟨_, ?_, ?_, rfl, ?_, ?_, ?_⟩ <;> omega

theorem lo_range (r : Fq) : -261888 ≤ lo r ∧ lo r ≤ 261888 := by
  obtain ⟨_, _, _, _, _, h⟩ := parts r; exact h

/-- Every `r` is 523776 times its high bits plus its low bits. -/
theorem hi_lo (r : Fq) : r = 523776 * ((hi r).val : Fq) + lo r := by
  obtain ⟨h, h0, h1, hh, hv, -⟩ := parts r
  have e : ((hi r).val : ℤ) = h := by rw [hh, ZMod.val_intCast]; exact Int.emod_eq_of_lt h0 h1
  have e' : ((hi r).val : Fq) = (h : Fq) := by
    rw [← e, Int.cast_natCast]
  have hr : ((r.val : ℤ) : Fq) = r := by simp
  rw [e']
  rcases hv with ⟨hv, -⟩ | ⟨hv, -⟩ <;> rw [hv] at hr <;> push_cast at hr
  · exact hr.symm
  · linear_combination q_zero - hr

/-- If `e` lies in `(-261888, 261888]`, then `523776 w + e` has high bits `w` and low bits `e`. -/
theorem hi_lo_of (w : ZMod 16) (e : ℤ) (e0 : -261888 < e) (e1 : e ≤ 261888) :
    hi (523776 * (w.val : Fq) + e) = w ∧ lo (523776 * (w.val : Fq) + e) = e := by
  have hw : w.val < 16 := ZMod.val_lt w
  set r : Fq := 523776 * (w.val : Fq) + e with hr
  have hv : (r.val : ℤ) = 523776 * w.val + e ∨ (r.val : ℤ) = 523776 * w.val + e + 8380417 := by
    by_cases c : 0 ≤ 523776 * (w.val : ℤ) + e
    · exact .inl (val_of_int (by push_cast; exact hr) c (by omega))
    · refine .inr (val_of_int ?_ (by omega) (by omega))
      push_cast; rw [q_zero, add_zero]
  obtain ⟨h, h0, h1, hh, hp, l0, l1⟩ := parts r
  have hl : lo r = e ∧ h = w.val := by omega
  refine ⟨?_, hl.1⟩
  rw [hh, cast16, Int.emod_eq_of_lt h0 h1, hl.2]

theorem hi_of {r : Fq} {w : ZMod 16} {e : ℤ} (h : r = 523776 * (w.val : Fq) + e) (e0 : -261888 < e)
    (e1 : e ≤ 261888) : hi r = w := h ▸ (hi_lo_of w e e0 e1).1
theorem lo_of {r : Fq} {w : ZMod 16} {e : ℤ} (h : r = 523776 * (w.val : Fq) + e) (e0 : -261888 < e)
    (e1 : e ≤ 261888) : lo r = e := h ▸ (hi_lo_of w e e0 e1).2

/-- A small integer is the centred value of its class. -/
theorem centred_of {x : Fq} {m : ℤ} (hx : x = (m : Fq)) (h0 : -4190208 ≤ m) (h1 : m ≤ 4190208) : x.valMinAbs = m := by
  rw [ZMod.valMinAbs_spec]
  refine ⟨hx, ?_⟩
  simp only [Set.mem_Ioc, q]
  omega

/-- A short term does not move the high part of a value whose low part keeps the signer's margin. -/
theorem hi_add {v : Fq} {s : ℤ} (hv : |lo v| < 261888 - 196) (s0 : -196 ≤ s) (s1 : s ≤ 196) : hi (v + s) = hi v := by
  obtain ⟨l0, l1⟩ := abs_lt.1 hv
  refine hi_of (e := lo v + s) ?_ (by omega) (by omega)
  push_cast
  linear_combination hi_lo v

/-- Power2Round: `t = 2^d t₁ + t₀`. -/
theorem scaleUp_add_low (t : Vec 6 Fq) : scaleUp (high t) + modq (low t) = t := by
  funext k
  have hx : ((t k).val : ℤ) < 8380417 := by exact_mod_cast ZMod.val_lt (t k)
  have h0 : (0 : ℤ) ≤ (t k).val := Int.natCast_nonneg _
  have e : (((high t k).val : ℕ) : ℤ) * 8192 + modpm (t k).val 8192 = (t k).val := by
    simp only [high_form, Fin.val_ofNat]
    unfold modpm
    split_ifs <;> omega
  have e' := congrArg (Int.cast : ℤ → Fq) e
  push_cast at e'
  rw [ZMod.natCast_zmod_val] at e'
  simp only [Pi.add_apply, scaleUp, modq, low_form]
  linear_combination e'

theorem abs_low_le (t : Vec 6 Fq) (k) : |low t k| ≤ 4096 := by
  (rewrite [low_fun]; beta_reduce; unfold modpm)
  split_ifs <;> (rw [abs_le]; omega)

end Common.Regularity
