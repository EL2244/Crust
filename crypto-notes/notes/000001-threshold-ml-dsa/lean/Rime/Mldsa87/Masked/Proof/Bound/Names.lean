import Rime.Mldsa87.Masked.Proof.Box.BuiltLeaf
import Rime.Mldsa87.Masked.Statement
open Common.Hop
noncomputable section
namespace Rime.Mldsa87.MaskedForm.Bound
open Classical Finset Shared.Games Common
theorem draw_ok {t : ℕ} {ok : Core.Try t → Prop} {a : Core.Try t} (h : ok a) :
    Law.Calls (Odd ok) (call (Sum.inl (Core.Call.draw a)) : Prog (Core.Call t ⊕ Empty) (Two Core.Call.Reply Nothing) _) 0 :=
  calls_call _ (by simp [Odd, h])
theorem other_ok {t : ℕ} {ok : Core.Try t → Prop} {x : Core.Call t} (h : ∀ a, x ≠ .draw a) :
    Law.Calls (Odd ok) (call (Sum.inl x) : Prog (Core.Call t ⊕ Empty) (Two Core.Call.Reply Nothing) _) 0 :=
  calls_call _ (by cases x <;> simp_all [Odd])
theorem names : Names := by
  intro ρ W C' x s
  cases x with
  | f y => exact Law.calls_map.2 (other_ok nofun)
  | tries => trivial
  | load j e => trivial
  | start S mu => trivial
  | deal rest => exact Core.calls_if (Law.calls_map.2 (other_ok nofun)) trivial
  | bind m i off =>
    simp only [Core.Many.toIdeal]
    split
    · next c n _ =>
      have hc : #c.honest ≤ min ρ.t (ρ.n - #W.C) := by
        refine le_min ((card_le_card sdiff_subset).trans (le_of_eq c.S.2)) ?_
        have := card_le_card (sdiff_subset_sdiff (subset_univ c.S.1) (le_refl W.C))
        rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin] at this
        exact this
      exact Core.calls_if (Core.calls_if (calls_le (m := 0) (calls_each (n := 0) fun _ => draw_ok ⟨hc, rfl, rfl⟩)
        (fun _ => trivial) le_rfl) (Law.calls_map.2 (calls_sample _))) trivial
    · trivial
  | sign m i c₀ =>
    simp only [Core.Many.toIdeal]
    split
    · refine Core.calls_if (Law.calls_map.2 ?_) trivial
      split
      · exact Law.calls_map.2 (Law.calls_mono (calls_each (n := 0) fun _ => other_ok fun _ h => by cases h) (by simp))
      · exact Law.calls_map.2 (calls_sample _)
    · trivial
end Rime.Mldsa87.MaskedForm.Bound
