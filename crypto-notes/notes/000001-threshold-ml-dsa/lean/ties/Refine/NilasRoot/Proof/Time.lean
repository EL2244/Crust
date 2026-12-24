import Refine.NilasRoot.Proof.Der
import Refine.NilasRoot.Proof.Calendar
/-! # The X.509 writer: dates, as the model computes them -/
namespace Refine.NilasRoot
open Aeneas Aeneas.Std Result ControlFlow Common Rust nilas nilas_root Refine.Nilas Classical

@[step] theorem time_spec (s : U64) (h : s.val ≤ 253402300799) :
    x509.time s ⦃ r => bytes r.val = _root_.NilasRoot.X509.time s.val ∧ r.val.length ≤ 19 ⦄ := by
  have big' := big
  unfold x509.time
  step as ⟨days, hd⟩
  step as ⟨year, month, day, this⟩
  obtain ⟨n, m₁, m₂, d₁, d₂⟩ := _root_.NilasRoot.X509.date_of days.val
  have hy := (_root_.NilasRoot.X509.year_range d₁ d₂ n (by omega) (by omega)).2
  have hd' := d₂.trans (_root_.NilasRoot.X509.months_le ..).2
  rw [← this] at hy m₂ hd'
  dsimp only at hy m₂ hd'
  rw [hd] at this
  have goal : ∀ text7 : alloc.vec.Vec U8, bytes text7.val = (if 2050 ≤ year.val then
        _root_.NilasRoot.X509.twoDigits (year.val / 100) else []) ++ _root_.NilasRoot.X509.twoDigits (year.val % 100) ++
        _root_.NilasRoot.X509.twoDigits month.val ++
        _root_.NilasRoot.X509.twoDigits day.val ++
        _root_.NilasRoot.X509.twoDigits (s.val / 3600 % 24) ++ _root_.NilasRoot.X509.twoDigits (s.val / 60 % 60) ++
        _root_.NilasRoot.X509.twoDigits (s.val % 60) ++ [byte 90#u8] →
      ∀ tag : U8, tag.val = (if 2050 ≤ year.val then 24 else 23) →
      _root_.NilasRoot.X509.tlv (byte tag) (bytes text7.val) = _root_.NilasRoot.X509.time s.val := by
    intro text7 e tag et
    rw [e, byte_eq, et, show byte 90#u8 = 0x5a by decide]
    simp only [_root_.NilasRoot.X509.time, ← this]
    split_ifs <;> rfl
  clear * - big' hy m₂ hd' goal
  split
  · have c : 2050 ≤ year.val := by scalar_tac
    step*
    all_goals try simp only [deref_val, new_val, List.length_nil] at *
    all_goals try (show _ ≤ _; scalar_tac)
    refine ⟨?_, by scalar_tac⟩
    rw [r_post]
    refine goal _ ?_ _ (by split_ifs; rfl)
    rw [text7_post, text6_post, text5_post, text4_post, text3_post, text2_post, text1_post, text_post, if_pos c]
    simp only [*]
    simp only [bytes, List.map_nil, List.nil_append]
  · have c : ¬ 2050 ≤ year.val := by scalar_tac
    step*
    all_goals try simp only [deref_val, new_val, List.length_nil] at *
    all_goals try (show _ ≤ _; scalar_tac)
    refine ⟨?_, by scalar_tac⟩
    rw [r_post]
    refine goal _ ?_ _ (by split_ifs; rfl)
    rw [text7_post, text6_post, text5_post, text4_post, text3_post, text2_post, text1_post, if_neg c]
    simp only [*]
    simp only [bytes, List.map_nil, List.nil_append]

end Refine.NilasRoot
