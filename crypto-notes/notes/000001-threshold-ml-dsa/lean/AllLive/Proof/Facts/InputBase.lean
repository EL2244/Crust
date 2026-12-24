import AllLive.Proof.Facts.Steer
/-! # Cells and phases of opened values at 10 and 11 bits -/
noncomputable section
namespace AllLive.Proof
open Classical Common
open Finset hiding image
open Rime (phase phases cells nearest turn)

/-- The cell of one value, at `b` bits. -/
def hiAt (b w : ℕ) : ℕ := (w + w / 1024) / 2 ^ (23 - b)
theorem val_lt_q (x : Fq) : x.val < q := ZMod.val_lt x
theorem hiAt_lt {b : ℕ} (hb : b = 10 ∨ b = 11) (x : Fq) : hiAt b x.val < 2 ^ b := by
  have := val_lt_q x; unfold q at this; unfold hiAt; rcases hb with rfl | rfl <;> norm_num <;> omega
theorem cell_val {r : Row} (hb : r.bits = 10 ∨ r.bits = 11) (w : Vec 6 Fq) (p) : (r.cell w p).val = hiAt r.bits (w p).val := by
  unfold Row.cell; rw [ZMod.val_natCast]; exact Nat.mod_eq_of_lt (hiAt_lt hb _)
/-- Two values of one cell are close. -/
theorem hiAt_close {b a a' : ℕ} (hb : b = 10 ∨ b = 11) (h : hiAt b a = hiAt b a') :
    a < a' + (if b = 10 then 8185 else 4093) := by
  unfold hiAt at h; rcases hb with rfl | rfl <;> norm_num at h ⊢ <;> omega
theorem count_cell {b : ℕ} (hb : b = 10 ∨ b = 11) (S : Finset ℕ) :
    #{x : Fq | hiAt b x.val ∈ S} ≤ #S * (if b = 10 then 8185 else 4093) := by
  set m := if b = 10 then 8185 else 4093
  refine (card_le_card_of_injOn (t := S ×ˢ range m) (fun x => (hiAt b x.val, x.val % m)) (fun x hx => ?_)
    fun x _ x' _ e => ?_).trans (by rw [card_product, card_range])
  · rw [mem_coe, mem_filter] at hx
    rw [mem_coe, mem_product, mem_range]
    exact ⟨hx.2, Nat.mod_lt _ (by rcases hb with rfl | rfl <;> simp [m])⟩
  · obtain ⟨e1, e2⟩ := Prod.mk.inj e
    have a1 := hiAt_close hb e1; have a2 := hiAt_close hb e1.symm
    refine ZMod.val_injective _ ?_
    rcases hb with rfl | rfl <;> simp only [m, if_true, show (11 : ℕ) ≠ 10 by norm_num, if_false] at a1 a2 e2 <;> omega

/-- The phase of an opened value. -/
theorem phase_opened {r : Row} (hb : r.bits = 10 ∨ r.bits = 11) (x : Pad r.bits) (p) :
    (phase (r.opened x) p).val = 2 ^ (15 - r.bits) * (2 * (x p).val + r.N) % 65536 := by
  rw [phase, ZMod.val_natCast, Row.opened, ZMod.val_natCast]
  simp only [q]
  generalize 2 * (x p).val + r.N = Y
  rcases hb with h | h <;> rw [h] <;> norm_num
  · have hr := Nat.mod_lt Y (show 0 < 2048 by norm_num)
    rw [← Nat.div_add_mod Y 2048]
    generalize Y % 2048 = s at *
    rw [show (2048 * (Y / 2048) + s) * 8380417 / 2048 = s * 8380417 / 2048 + 8380417 * (Y / 2048) by omega,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (show s * 8380417 / 2048 < 8380417 by omega),
      Nat.div_eq_of_lt_le (k := 32 * s) (by omega) (by omega)]
    omega
  · have hr := Nat.mod_lt Y (show 0 < 4096 by norm_num)
    rw [← Nat.div_add_mod Y 4096]
    generalize Y % 4096 = s at *
    rw [show (4096 * (Y / 4096) + s) * 8380417 / 4096 = s * 8380417 / 4096 + 8380417 * (Y / 4096) by omega,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (show s * 8380417 / 4096 < 8380417 by omega),
      Nat.div_eq_of_lt_le (k := 16 * s) (by omega) (by omega)]
    omega
end AllLive.Proof
