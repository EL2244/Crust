import SailArm.WitnessPac2
/-! # The state signs every address below 2^25 -/
noncomputable section
namespace SailArm.Code
open Sail Armv9 Armv9.Functions Register Isa Isa.Core Isa.A64 Isa.A64.Decode

set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

def mark (c : W) (r : BitVec 25) : W := ((c.extractLsb' 56 8 ++ 0#1) ++ c.extractLsb' 25 30) ++ r
theorem mark_bit (c : W) (r i) : (mark c r).getLsbD i = if i < 25 then r.getLsbD i else if i = 55 then false else c.getLsbD i := by
  unfold mark; rw [BitVec.getLsbD_append, BitVec.getLsbD_append, BitVec.getLsbD_append]
  simp only [BitVec.getLsbD_extractLsb']
  split; · rfl
  split; · rw [if_neg (by omega), show 25 + (i - 25) = i by omega]; simp [*]
  split; · rw [if_pos (by omega)]; simp
  rw [if_neg (by omega), show 56 + (i - 25 - 30 - 1) = i by omega]
  by_cases h : i < 64
  · simp [show i - 25 - 30 - 1 < 8 by omega]
  · simp [BitVec.getLsbD_of_ge c i (by omega)]
theorem mark_55 (c r) : (mark c r).extractLsb' 55 1 = 0#1 := by ext i hi; simp [← BitVec.getLsbD_eq_getElem, mark_bit, show i = 0 by omega]
theorem mark_63 (r) : (mark 0#64 r).extractLsb' 63 1 = 0#1 := by ext i hi; simp [← BitVec.getLsbD_eq_getElem, mark_bit, show i = 0 by omega]
theorem mark_ext (r) : mark 0#64 r &&& 36028796985409536#64 = 0#64 := by
  ext i hi; simp only [← BitVec.getLsbD_eq_getElem, BitVec.getLsbD_and, mark_bit]; split
  · rw [show (36028796985409536#64).getLsbD i = false from (by decide : ∀ i < 25, (36028796985409536#64).getLsbD i = false) i ‹_›]; simp
  · simp
theorem mark_low (c r) : (mark c r).extractLsb' 0 25 = r := by ext i hi; simp [← BitVec.getLsbD_eq_getElem, mark_bit, hi]
theorem mark_mid (c r) : (mark c r).extractLsb' 25 30 = c.extractLsb' 25 30 := by ext i hi; simp [← BitVec.getLsbD_eq_getElem, mark_bit, hi, show 25 + i ≠ 55 by omega]
theorem mark_top (c r) : (mark c r).extractLsb' 56 8 = c.extractLsb' 56 8 := by ext i hi; simp [← BitVec.getLsbD_eq_getElem, mark_bit, hi, show ¬ 56 + i < 25 by omega, show 56 + i ≠ 55 by omega]
theorem mark_zero (r : BitVec 25) : (0#39 ++ r : W) = mark 0#64 r := by
  ext i hi; rw [← BitVec.getLsbD_eq_getElem, ← BitVec.getLsbD_eq_getElem, mark_bit, BitVec.getLsbD_append]; simp
theorem zero_mid : (0#64).extractLsb' 25 30 = 0#30 := rfl
theorem zero_top : (0#64).extractLsb' 56 8 = 0#8 := rfl
theorem marks (b : Boot w true σ) (r : BitVec 25) (sp : W) : Signs T σ (mark 0#64 r) sp (mark (qarma (mark 0#64 r) sp 1#64 2#64) r) := by
  refine ⟨by rw [b.feat]; cases w <;> rfl, fun τ s c => ?_, fun τ s c => ?_⟩
  all_goals
    have b := b.same s
    have q d m k k' := runQarma (d := d) (m := m) (k := k) (k' := k') c.toTotal b.rc
    have t x := tbi0 (x := x) b c
    have t' x := mtx0 (x := x) b c
    refine WP.eq ?_
    cases w <;> sail_run [b.feat, Bool.and_false, b.sctlr, b.tcr, b.hcr, b.scr, b.pa, b.ttbr, b.mair, b.hi, b.lo, inHost_boot b, c.el, mark_55, mark_63, mark_ext, mark_low, mark_mid, mark_top, mark_zero, zero_mid, zero_top, BitVec.xor_self, BitVec.zero_xor] using [q, t, t'] <;> sail_rfl
def signedAt (a sp : W) : W := mark (qarma a sp 1#64 2#64) (a.setWidth 25)
theorem signs_at (b : Boot w true σ) {a : W} (h : a.toNat < 2 ^ 25) (sp : W) : Signs T σ a sp (signedAt a sp) := by
  have : mark 0#64 (a.setWidth 25) = a := by rw [← mark_zero]; apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_append]; simp; omega
  have k := marks (T := T) b (a.setWidth 25) sp
  rwa [this] at k
theorem signed_low (a sp : W) : (signedAt a sp).toNat % 2 ^ 25 = a.toNat % 2 ^ 25 := by simpa [signedAt] using congrArg BitVec.toNat (mark_low (qarma a sp 1#64 2#64) (a.setWidth 25))

end SailArm.Code
