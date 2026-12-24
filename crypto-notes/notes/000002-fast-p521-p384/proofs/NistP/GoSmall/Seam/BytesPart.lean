import NistP.GoSmall.Seam.BytesSet
import NistP.GoSmall.Seam.BytesDigits
/-! # The calls on bytes, digits and touch -/
namespace NistP.GoSmall.Seam
open Isa Words Trace Trace.Link Trace.Link.Tie Edge.Sym
variable {F : Forms} {C : Curve} (h : Pair C F) {lanes arm b : Bool}

theorem vector_rel {k P} (e : vector F lanes k = some P) : ¬ P.rel matches .setBytes _ | .leftmost | .fillBytes _ | .digits .. | .touch .. := by
  simp only [vector] at e
  cases lanes; · cases e
  simp only [Bool.not_true, Bool.false_eq_true, if_false] at e
  iterate 3
    split at e
    · split at e; swap; · cases e
      obtain ⟨-, ⟨⟩⟩ := Option.ite_none_right_eq_some.1 e; simp
  obtain ⟨-, e⟩ := Option.ite_none_left_eq_some.1 e
  split at e
  · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq, Prod.exists] at e
    obtain ⟨σ, r, e1, a, m, x, y, o, e2, -, rfl⟩ := e; simp
  obtain ⟨-, e⟩ := Option.ite_none_left_eq_some.1 e
  split at e <;> simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq, Prod.exists] at e
  · obtain ⟨σ, r, e1, t, len, off, ds, nums, e2, c, e3, sm, rfl⟩ := e; simp
  · obtain ⟨σ, r, e1, u, e2, l, e3, t, e4, rfl⟩ := e; simp

theorem bytes_part : Part h lanes (target arm b) fun r => r matches .setBytes _ | .leftmost | .fillBytes _ | .digits .. | .touch .. := by
  rintro ⟨name, args, f, n⟩ P e0 fi td hr
  have tx : texted C.toParams F P := by
    simp only [fine, tied, Bool.and_eq_true, e0] at fi; exact fi.2
  have e := e0
  unfold plan at e
  dsimp only at e
  split at e
  · exact absurd hr (vector_rel e)
  split at e
  · obtain ⟨-, e⟩ := Option.ite_none_right_eq_some.1 e
    obtain ⟨x, e1, e⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨t, e2, rfl⟩ := Option.map_eq_some_iff.1 e
    cases hr
  split at e
  case h_10 =>
    split at e
    · obtain ⟨⟨rfl, n0, l, sm⟩, ⟨⟩⟩ := Option.ite_none_right_eq_some.1 e; subst name; exact cross_leftmost' h n0 l sm
    split at e
    · obtain ⟨⟨rfl, n0, l, sm, m⟩, ⟨⟩⟩ := Option.ite_none_right_eq_some.1 e; subst name; exact cross_setBytes' h n0 l sm m
    repeat' split at e
    all_goals cases e <;> cases hr
  case h_11 =>
    split at e
    · obtain ⟨⟨rfl, rfl, -, sm, dv, m⟩, ⟨⟩⟩ := Option.ite_none_right_eq_some.1 e
      exact cross_touch h ‹_› sm dv m (Nat.eq_of_beq_eq_true (tidy_lists td))
    · cases e
  case h_12 =>
    obtain ⟨c, e⟩ := Option.ite_none_left_eq_some.1 e
    obtain rfl := not_not.1 c
    split at e
    · cases e; subst name; exact cross_setBytes h
    split at e
    · cases e; subst name; exact cross_leftmost h
    repeat' split at e
    all_goals cases e <;> cases hr
  case h_13 => obtain ⟨⟨rfl, rfl, rfl⟩, ⟨⟩⟩ := Option.ite_none_right_eq_some.1 e; exact cross_fillBytes h
  case h_19 =>
    obtain ⟨⟨rfl, -, rfl, rfl, -, n0⟩, ⟨⟩⟩ := Option.ite_none_right_eq_some.1 e
    exact cross_digits h n0 (by simpa [texted, vectors] using tx)
  all_goals (repeat' split at e)
  all_goals cases e <;> cases hr

end NistP.GoSmall.Seam
