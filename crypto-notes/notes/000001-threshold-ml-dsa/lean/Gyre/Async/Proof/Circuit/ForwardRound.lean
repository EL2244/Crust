import Gyre.Async.Proof.Arith.Base1
import Gyre.Async.Statement.Circuit.Signing
import Common.Regularity.Proof.CellsRound
open Common

noncomputable section
namespace Gyre.Async.Circuit
open Classical

theorem q_zero : (8380417 : Fq) = 0 := by exact_mod_cast ZMod.natCast_self q

theorem val_of_int {x : Fq} {m : ℤ} (hx : x = (m : Fq)) (h0 : 0 ≤ m) (h1 : m < 8380417) : (x.val : ℤ) = m := by
  rw [hx, ZMod.val_intCast]; exact Int.emod_eq_of_lt h0 h1

theorem dvd_of_cast {a b : ℤ} (h : (a : Fq) = b) : (8380417 : ℤ) ∣ b - a :=
  (ZMod.intCast_eq_intCast_iff_dvd_sub a b q).1 h

theorem parts (r : Fq) : ∃ h : ℤ, 0 ≤ h ∧ h < 16 ∧ highBits r = (h : ZMod 16) ∧
    ((r.val : ℤ) = 523776 * h + lowBits r ∧ -261888 < lowBits r ∨
      (r.val : ℤ) = 523776 * h + lowBits r + 8380417 ∧ h = 0) ∧ -261888 ≤ lowBits r ∧ lowBits r ≤ 261888 := by
  have hlt : (r.val : ℤ) < 8380417 := by exact_mod_cast ZMod.val_lt r
  have h0 : (0 : ℤ) ≤ r.val := Int.natCast_nonneg _
  (unfold highBits; rewrite [Arith.useHint_fun]; beta_reduce; rewrite [lowBits_fun]; beta_reduce; unfold modpm)
  simp only [q, Nat.cast_ofNat, Bool.false_eq_true, if_false]
  split_ifs <;> simp only at * <;> refine ⟨_, ?_, ?_, rfl, ?_, ?_, ?_⟩ <;> omega

theorem high_low (r : Fq) : r = 523776 * ((highBits r).val : Fq) + lowBits r := by
  obtain ⟨h, h0, h1, hh, hv, -⟩ := parts r
  have e : ((highBits r).val : ℤ) = h := by rw [hh, ZMod.val_intCast]; exact Int.emod_eq_of_lt h0 h1
  have e' : ((highBits r).val : Fq) = (h : Fq) := by
    rw [← e, Int.cast_natCast]
  have hr : ((r.val : ℤ) : Fq) = r := by simp
  rw [e']
  rcases hv with ⟨hv, -⟩ | ⟨hv, -⟩ <;> rw [hv] at hr <;> push_cast at hr
  · exact hr.symm
  · linear_combination q_zero - hr

theorem high_low_of (w : ZMod 16) (e : ℤ) (e0 : -261888 < e) (e1 : e ≤ 261888) :
    highBits (523776 * (w.val : Fq) + e) = w ∧ lowBits (523776 * (w.val : Fq) + e) = e := by
  have hw : w.val < 16 := ZMod.val_lt w
  set r : Fq := 523776 * (w.val : Fq) + e with hr
  have hv : (r.val : ℤ) = 523776 * w.val + e ∨ (r.val : ℤ) = 523776 * w.val + e + 8380417 := by
    by_cases c : 0 ≤ 523776 * (w.val : ℤ) + e
    · exact .inl (val_of_int (by push_cast; exact hr) c (by omega))
    · refine .inr (val_of_int ?_ (by omega) (by omega))
      push_cast; rw [q_zero, add_zero]
  obtain ⟨h, h0, h1, hh, hp, l0, l1⟩ := parts r
  have hl : lowBits r = e ∧ h = w.val := by omega
  refine ⟨?_, hl.1⟩
  rw [hh, Regularity.cast16, Int.emod_eq_of_lt h0 h1, hl.2]

theorem high_of {r : Fq} {w : ZMod 16} {e : ℤ} (h : r = 523776 * (w.val : Fq) + e) (e0 : -261888 < e)
    (e1 : e ≤ 261888) : highBits r = w := h ▸ (high_low_of w e e0 e1).1
theorem low_of {r : Fq} {w : ZMod 16} {e : ℤ} (h : r = 523776 * (w.val : Fq) + e) (e0 : -261888 < e)
    (e1 : e ≤ 261888) : lowBits r = e := h ▸ (high_low_of w e e0 e1).2

theorem centred {x : Fq} {m : ℤ} (hx : x = (m : Fq)) (h0 : -4190208 ≤ m) (h1 : m ≤ 4190208) : x.valMinAbs = m := by
  rw [ZMod.valMinAbs_spec]
  refine ⟨hx, ?_⟩
  simp only [Set.mem_Ioc, q]
  omega

theorem off_range (d : Fq) : -256 < off d ∧ off d ≤ 0 := by
  have hd : d.val < 8380417 := ZMod.val_lt d
  unfold off th q
  omega

theorem lift_cast (d x : Fq) : ((lift d x : ℤ) : Fq) = x := by
  rw [lift, Int.cast_add, Int.cast_natCast, ZMod.natCast_zmod_val, add_sub_cancel]

theorem lift_range (d x : Fq) : off d ≤ lift d x ∧ lift d x < off d + q := by
  have := ZMod.val_lt (x - (off d : Fq))
  unfold lift; omega

theorem lift_eq {d x : Fq} {m : ℤ} (hm : (m : Fq) = x) (h1 : off d ≤ m) (h2 : m < off d + q) : lift d x = m := by
  have hc : ((lift d x : ℤ) : Fq) = (m : Fq) := by rw [lift_cast, hm]
  obtain ⟨k, hk⟩ := dvd_of_cast hc
  have := lift_range d x
  unfold q at *
  omega

end Gyre.Async.Circuit
