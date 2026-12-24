import Small.Bridge.X64Jump
import Small.Bridge.X64Vector
/-! Each instruction that is read as an operation does it. -/
namespace Small.X64
open Bridge
open Isa Isa.Core Isa.X86

theorem scalar_does {m ops o} (h : scalar m ops = some o) : DoesS m ops o := by
  unfold scalar at h
  split at h
  · obtain ⟨rfl, h'⟩ := Option.ite_none_right_eq_some.1 h
    cases h'; exact nop_does
  · exact add_does h
  · exact sub_does h
  · exact and_does h
  · exact or_does h
  · exact xor_does h
  · obtain ⟨a, h⟩ := Option.ite_none_right_eq_some.1 h
    rw [← Option.some.inj h]; exact not_does a.1 (wide_iff.1 a.2)
  · next d w b =>
    obtain ⟨n, h⟩ := Option.ite_none_left_eq_some.1 h
    obtain ⟨a, h⟩ := Option.ite_none_right_eq_some.1 h
    obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.1 h
    have hw := wide_iff.1 a.2
    have : b.width = some w := by
      cases b <;> simp only [src, Option.ite_none_right_eq_some, reduceCtorEq] at hc n
      · obtain ⟨⟨rfl, k⟩, -⟩ := hc; exact width_r k hw
      · exact absurd trivial n
      · rcases hw with rfl | rfl <;> simp [Operand.width, hc.1, okWidth]
    refine imul_does a.1 a.1 hw hc (by open_sem; simp [this]) fun _ => ?_
    simp [extra, Shows.bitMask, Shows.stringStore, Shows.division, Shows.shiftCount, Shows.highHalves, width_r a.1 hw]
    split <;> simp
  · obtain ⟨⟨hd, ha, hw, rfl⟩, h⟩ := Option.ite_none_right_eq_some.1 h
    obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.1 h
    rw [wide_iff] at hw
    refine imul_does hd ha hw hc (by open_sem; simp [width_r ha hw]) fun _ => ?_
    simp [extra, Shows.bitMask, Shows.stringStore, Shows.division, Shows.shiftCount, Shows.highHalves, width_r hd hw]
  · exact shift_does (k := .shl) (by simp) h
  · exact shift_does (k := .shr) (by simp) h
  · exact shift_does (k := .rol) (by simp) h
  · obtain ⟨⟨a, rfl⟩, h'⟩ := Option.ite_none_right_eq_some.1 h
    cases h'; exact mul_does a
  · obtain ⟨⟨a, rfl⟩, h'⟩ := Option.ite_none_right_eq_some.1 h
    cases h'; exact div_does a
  · obtain ⟨⟨a, rfl⟩, h'⟩ := Option.ite_none_right_eq_some.1 h
    obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.1 h'
    exact cmp_does a hc
  · next d w b =>
    obtain ⟨a, h⟩ := Option.ite_none_right_eq_some.1 h
    obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.1 h
    have hw := wide_iff.1 a.2
    exact get_does a.1 hw (by omega) (Nat.le_refl _) hc (fun x e => by open_sem; simp [width_r a.1 hw, e]) fun _ => by cases b <;> rfl
  · obtain ⟨a, h⟩ := Option.ite_none_right_eq_some.1 h
    obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.1 h
    exact put_does a.1 (by simpa [wide_iff] using a.2.1) a.2.2 hc
  · next d w r u =>
    obtain ⟨⟨hd, hr, hw, hu⟩, h⟩ := Option.ite_none_right_eq_some.1 h
    rw [wide_iff] at hw
    rw [← Option.some.inj h]
    refine get_does (sx := false) hd hw (by omega) (by omega) (by simp [src, hr]) (fun x e => ?_) fun _ => rfl
    have : (Operand.r r u).width = some u := by rcases hu with rfl | rfl <;> simp [Operand.width, hr, okWidth]
    open_sem; simp [this, e]; omega
  · next d w m =>
    obtain ⟨⟨hd, hw, hu⟩, h⟩ := Option.ite_none_right_eq_some.1 h
    obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.1 h
    rw [wide_iff] at hw
    have z := get_does (m := .movzx) (k := 8 * m.size) (b := .mem m) (c := .mem c) (sx := false) hd hw (by omega) (by omega) (by simp [src, hc]) (fun x e => by
      have : (Operand.mem m).width = some (8 * m.size) := by rcases hu with u | u <;> simp [Operand.width, u, okWidth]
      open_sem; simp [this, e]; omega) fun _ => rfl
    rwa [Nat.mul_div_cancel_left _ (by decide)] at z
  · obtain ⟨a, h'⟩ := Option.ite_none_left_eq_some.1 h
    obtain ⟨b, rfl⟩ := Decidable.not_not.1 a
    split at h'
    · cases h'; exact near_does b ‹_›
    · obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.1 h'
      exact lea_does b hc
  · obtain ⟨⟨a, b, rfl, rfl⟩, h'⟩ := Option.ite_none_right_eq_some.1 h
    obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.1 h'
    exact pick_does a b hc
  · obtain ⟨⟨a, rfl⟩, h'⟩ := Option.ite_none_right_eq_some.1 h
    obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.1 h'
    exact set_does a hc
  · cases h; exact jmp_does _
  · obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.1 h
    exact jcc_does hc _
  · obtain ⟨⟨a, rfl⟩, h'⟩ := Option.ite_none_right_eq_some.1 h
    cases h'; exact push_does a
  · obtain ⟨⟨a, b, rfl⟩, h'⟩ := Option.ite_none_right_eq_some.1 h
    cases h'; exact pop_does a b
  · cases h; exact call_rel _
  · obtain ⟨⟨a, rfl⟩, h'⟩ := Option.ite_none_right_eq_some.1 h
    cases h'; exact call_reg a
  · obtain ⟨rfl, h'⟩ := Option.ite_none_right_eq_some.1 h
    cases h'; exact ret_does
  · cases h
theorem does {i m} (h : of i = some m) : Does view i m := by
  unfold of at h
  split at h
  · next e => obtain ⟨a, h⟩ := Option.ite_none_right_eq_some.1 h; exact (scalar_does h).does e a
  · next e => obtain ⟨a, h⟩ := Option.ite_none_right_eq_some.1 h; exact vector_does e a h
  · cases h

end Small.X64
