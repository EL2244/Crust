import NistP.GoSmall.Seam.Elements
import NistP.GoSmall.Seam.ElementsAdd
import NistP.GoSmall.Seam.ElementsWords
import NistP.GoSmall.Seam.ElementsPut
import NistP.GoSmall.Seam.ElementsScan
import NistP.GoSmall.Seam.ElementsPick
import NistP.GoSmall.Seam.Modulus
import NistP.GoSmall.Seam.NumbersA
import NistP.GoSmall.Seam.NumbersB
import NistP.GoSmall.Seam.NumbersC
import NistP.GoSmall.Seam.Der
import NistP.GoSmall.Seam.BytesPart
/-! # The calls of word code -/
namespace NistP.GoSmall.Seam
open Isa Words Trace Trace.Link Trace.Link.Tie Edge.Sym
variable {F : Forms} {C : Curve} {h : Pair C F} {lanes arm b : Bool}

theorem listed_two {name n m x f c} (e : lists ⟨name, .items (n + 1) :: (.replicate (n + 1) (.const 0) ++ .items m :: x), f, c⟩) : m = x.length := by
  simp only [lists, List.replicate_succ, List.cons_append] at e
  rw [← List.cons_append, ← List.replicate_succ, List.drop_left' List.length_replicate] at e
  exact (Nat.eq_of_beq_eq_true e).symm

set_option exponentiation.threshold 600 in
set_option maxRecDepth 100000 in
theorem no_int : ∀ {y : Trace.Arg}, Link.small y → (∀ i, y = .int i → False) → (y matches .dat _ | .const _) = true
  | .dat _, _, _ | .const _, _, _ => rfl
  | .int _, _, no => (no _ rfl).elim
  | .cell _, x, _ | .cells .., x, _ | .tab .., x, _ | .items _, x, _ => Bool.noConfusion x

variable (h)
/-- All calls, given those on vectors, the units on words and the inversion by units. -/
theorem joined (vec : ∀ k P, k.name ∈ F.vec.names → plan C.toParams F lanes sizes k = some P → fine C.toParams F lanes k → tidy (target arm b).arm k → Crosses h lanes (target arm b) k P)
    (rest : Part h lanes (target arm b) fun r => r matches .six .. | .three _ | .inverse _ _ true _) :
    Part h lanes (target arm b) fun _ => True := by
  rintro ⟨name, args, f, n⟩ P e0 fi td -
  have tx : texted C.toParams F P := by
    simp only [fine, tied, Bool.and_eq_true, e0] at fi; exact fi.2
  have other := rest _ P e0 fi td
  have bytes := bytes_part (arm := arm) (b := b) h _ P e0 fi td
  have e := e0
  unfold plan at e
  dsimp only at e
  split at e
  · exact vec _ _ ‹_› e0 fi td
  split at e
  · obtain ⟨-, e⟩ := Option.ite_none_right_eq_some.1 e
    obtain ⟨x, e1, e⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨t, e2, rfl⟩ := Option.map_eq_some_iff.1 e
    first | exact other rfl | exact bytes rfl
  split at e <;> (try simp only [ne_eq, Option.ite_none_left_eq_some, Option.ite_none_right_eq_some, Option.some.injEq, not_not, Bool.not_eq_eq_eq_not, Bool.not_true] at e)
  · obtain ⟨rfl, e⟩ := e
    split at e
    · cases e; subst name; exact three h (.head _)
    split at e
    · cases e; subst name; exact three h (.tail _ (.head _))
    · obtain ⟨rfl, ⟨⟩⟩ := Option.ite_none_right_eq_some.1 e; exact cross_add h
  · obtain ⟨⟨rfl, rfl, n1⟩, rfl⟩ := e; exact cross_sqr h n1
  · obtain ⟨⟨rfl, rfl⟩, rfl⟩ := e; exact cross_words h
  · obtain ⟨⟨rfl, rfl, lt⟩, rfl⟩ := e; exact cross_setWords h rfl
  · obtain ⟨rfl, e⟩ := e
    split at e
    · cases e; subst name; exact cross_setWords h rfl
    · obtain ⟨rfl, ⟨⟩⟩ := Option.ite_none_right_eq_some.1 e; exact cross_negate h
  · obtain ⟨⟨rfl, rfl, hs⟩, rfl⟩ := e; exact cross_put h hs
  · obtain ⟨⟨rfl, rfl, l, m, rfl⟩, rfl⟩ := e
    exact cross_scan h l (by simpa [texted, vectors, texts] using tx)
  · obtain ⟨⟨rfl, rfl, l, m, rfl, sd⟩, rfl⟩ := e
    refine cross_pick h l (by simpa [texted, vectors, texts] using tx) ?_ sd
    have := tidy_small td
    rename_i d _ _
    rcases d with (_ | _) | _ | _ | _ | _ | _ | _ <;> first | rfl | (cases sd; done) | simp [vast] at this
  · obtain ⟨-, rfl⟩ := e; first | exact other rfl | exact bytes rfl
  · split at e
    · obtain ⟨-, ⟨⟩⟩ := Option.ite_none_right_eq_some.1 e; first | exact other rfl | exact bytes rfl
    split at e
    · obtain ⟨-, ⟨⟩⟩ := Option.ite_none_right_eq_some.1 e; first | exact other rfl | exact bytes rfl
    split at e; · cases e
    rename_i c
    obtain ⟨rfl, z⟩ : n = _ ∧ _ := by simpa only [not_or, not_not] using c
    split at e
    · obtain ⟨⟨rfl, rfl⟩, ⟨⟩⟩ := Option.ite_none_right_eq_some.1 e
      rename_i d
      rw [show _ = _ ++ _ from (List.take_append_drop ..).symm.trans (congrArg₂ _ z d)]; exact cross_readDER h
    · obtain ⟨⟨rfl, rfl, l, s⟩, ⟨⟩⟩ := Option.ite_none_right_eq_some.1 e
      have li := tidy_lists td
      have d : List.drop _ _ = Trace.Arg.items _ :: _ := ‹_›
      rw [show _ = _ ++ _ from (List.take_append_drop ..).symm.trans (congrArg₂ _ z d)] at li ⊢
      obtain rfl := listed_two (n := 2 * C.toParams.bytes + 8) li
      exact cross_writeDER h l s
    · cases e
  · split at e
    · obtain ⟨-, ⟨⟩⟩ := Option.ite_none_right_eq_some.1 e; first | exact other rfl | exact bytes rfl
    · cases e
  · obtain ⟨rfl, e⟩ := e
    split at e
    · cases e; first | exact other rfl | exact bytes rfl
    split at e
    · cases e; first | exact other rfl | exact bytes rfl
    split at e
    · cases e; subst name; exact cross_veil h
    split at e
    · cases e; subst name; exact cross_unveil h
    · obtain ⟨rfl, ⟨⟩⟩ := Option.ite_none_right_eq_some.1 e; exact cross_isZero h
  · obtain ⟨-, rfl⟩ := e; first | exact other rfl | exact bytes rfl
  · split at e
    · cases e; obtain ⟨rfl, rfl⟩ := ‹_ ∧ _›; exact sum h rfl
    · obtain ⟨⟨rfl, rfl⟩, ⟨⟩⟩ := Option.ite_none_right_eq_some.1 e; exact cross_diff h rfl
  · split at e
    · cases e; obtain ⟨rfl, rfl, lt⟩ := ‹_ ∧ _›; exact sum h rfl
    split at e
    · cases e; obtain ⟨rfl, rfl, lt⟩ := ‹_ ∧ _›; exact cross_diff h rfl
    · obtain ⟨⟨rfl, rfl, lt⟩, ⟨⟩⟩ := Option.ite_none_right_eq_some.1 e; exact cross_half h
  · obtain ⟨c, e⟩ := e
    obtain ⟨n1, o⟩ := not_or.1 c
    obtain rfl := not_not.1 n1
    replace o := not_not.1 o
    split at e
    · cases e; subst name; exact cross_inRange h o
    · obtain ⟨rfl, ⟨⟩⟩ := Option.ite_none_right_eq_some.1 e; exact cross_reduce h o
  · obtain ⟨⟨rfl | rfl, rfl, o, hi⟩, rfl⟩ := e
    · exact cross_inverse h o hi
    · first | exact other rfl | exact bytes rfl
  · obtain ⟨⟨rfl, rfl, sm⟩, rfl⟩ := e
    exact cross_product h (no_int sm ‹_›)
  · obtain ⟨-, rfl⟩ := e; first | exact other rfl | exact bytes rfl
  · cases e

/-- The premise `vec`, from the texts for vectors and the units. -/
theorem vec_of (cross : ∀ {k P}, k.name ∈ F.vec.names → vector F lanes k = some P → texted C.toParams F P → good C.toParams F P k.count → tidy (target arm b).arm k → ¬ (P.rel matches .unit .. | .look ..) → Crosses h lanes (target arm b) k P)
    (units : Part h lanes (target arm b) fun r => r matches .unit .. | .look ..) (k P) (n : k.name ∈ F.vec.names) (e : plan C.toParams F lanes sizes k = some P) (fi : fine C.toParams F lanes k) (td : tidy (target arm b).arm k) :
    Crosses h lanes (target arm b) k P := by
  by_cases u : P.rel matches .unit .. | .look ..
  · exact units k P e fi td u
  have f := fi
  simp only [fine, tied, sound, Bool.and_eq_true, e] at f
  exact cross n ((if_pos n).symm.trans e) f.2 f.1.2.1.1 td u

theorem vec_none (k P) (n : k.name ∈ F.vec.names) (e : plan C.toParams F false sizes k = some P) (_ : fine C.toParams F false k) (_ : tidy (target arm b).arm k) : Crosses h false (target arm b) k P :=
  nomatch ((if_pos n).symm.trans e : vector F false k = some P)

end NistP.GoSmall.Seam
