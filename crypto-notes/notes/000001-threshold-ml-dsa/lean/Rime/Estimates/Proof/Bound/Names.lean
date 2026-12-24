import Rime.Estimates.Proof.Statement
open Common.Hop
noncomputable section
namespace Rime.Estimates.Bound
open Classical Finset Shared.Games Common
theorem draw_ok {t : ℕ} {ok : Rest.Core.Try t → Prop} {a : Rest.Core.Try t} (h : ok a) :
    Law.Calls (Odd ok) (call (Sum.inl (Rest.Core.Call.draw a)) : Prog (Rest.Core.Call t ⊕ Empty) (Two Rest.Core.Call.Reply Nothing) _) 0 :=
  calls_call _ (by simp [Odd, h])
theorem other_ok {t : ℕ} {ok : Rest.Core.Try t → Prop} {x : Rest.Core.Call t} (h : ∀ a, x ≠ .draw a) :
    Law.Calls (Odd ok) (call (Sum.inl x) : Prog (Rest.Core.Call t ⊕ Empty) (Two Rest.Core.Call.Reply Nothing) _) 0 :=
  calls_call _ (by cases x <;> simp_all [Odd])
theorem names : Names := by
  intro ρ W C' x s
  cases x with
  | f y => exact Law.calls_map.2 (other_ok nofun)
  | tries => trivial
  | load j e => trivial
  | start S mu => trivial
  | deal rest => exact calls_ite (Law.calls_map.2 (other_ok nofun)) trivial
  | bind m i off =>
    simp only [Rest.Core.Many.toIdeal]
    split
    · next c n _ =>
      have hc : #c.honest ≤ min ρ.t (ρ.n - #W.C) := by
        refine le_min ((card_le_card sdiff_subset).trans (le_of_eq c.S.2)) ?_
        have := card_le_card (sdiff_subset_sdiff (subset_univ c.S.1) (le_refl W.C))
        rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin] at this
        exact this
      exact calls_ite (calls_ite (calls_le (m := 0) (calls_each (n := 0) fun _ => draw_ok ⟨hc, rfl, rfl⟩)
        (fun _ => trivial) le_rfl) (Law.calls_map.2 (calls_sample _))) trivial
    · trivial
  | sign m i c₀ =>
    simp only [Rest.Core.Many.toIdeal]
    split
    · refine calls_ite (Law.calls_map.2 ?_) trivial
      split
      · exact Law.calls_map.2 (Law.calls_mono (calls_each (n := 0) fun _ => other_ok fun _ h => by cases h) (by simp))
      · exact Law.calls_map.2 (calls_sample _)
    · trivial
end Rime.Estimates.Bound
