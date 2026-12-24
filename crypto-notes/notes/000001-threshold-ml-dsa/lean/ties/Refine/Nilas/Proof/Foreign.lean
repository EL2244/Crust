import Refine.Nilas.Statement.Party
import Rust.Std.Spec
/-! # A group other than the share's (party.rs) -/
noncomputable section
namespace Refine.Nilas
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust nilas

/-! ## A group other than the share's -/

theorem foreignGroups : ForeignGroups := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro X grp x request τ h
    unfold party.Offer.open
    simp only [array_ne, bind_tc_ok, decide_eq_true_eq]
    split
    · simp
    · rw [if_pos (h.resolve_left ‹_›)]; simp
  · intro X grp x seed h
    unfold party.Opened.commit party.commit
    simp only [array_ne, bind_tc_ok, decide_eq_true_eq]
    split
    · simp
    · rw [if_pos (h.resolve_left ‹_›)]; simp
  · intro X grp x seed h
    unfold party.Signer.commit party.commit
    simp only [array_ne, bind_tc_ok, decide_eq_true_eq]
    split
    · simp
    · rw [if_pos (h.resolve_left ‹_›)]; simp
  · intro X grp x request h
    unfold party.Opened.finish
    simp only [array_ne, bind_tc_ok, decide_eq_true_eq]
    split
    · simp
    · rw [if_pos (h.resolve_left ‹_›)]; simp
  · intro X grp x nc request ctx M h
    unfold party.Signer.reveal
    simp only [array_ne, bind_tc_ok, decide_eq_true_eq]
    split
    · simp
    · rw [if_pos (h.resolve_left ‹_›)]; simp
  · intro X grp x bd request h
    unfold party.Signer.answer
    simp only [array_ne, bind_tc_ok, decide_eq_true_eq]
    split
    · simp
    · rw [if_pos (h.resolve_left ‹_›)]; simp

end Refine.Nilas
