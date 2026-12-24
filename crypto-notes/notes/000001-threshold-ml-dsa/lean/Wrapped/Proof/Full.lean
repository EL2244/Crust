import Wrapped.Statement
/-! # The premises carry over to the preprocessing that shows all

No premise reads the early or late part of a view, and Fit holds jointly with the signature. So adding the signature to
what an accepted attempt opens, on both sides of Fit, keeps all four. -/
noncomputable section
namespace Wrapped
open Classical Function Common

theorem map_at_image {α β : Type} (p : PMF α) {f : α → β} (hf : Injective f) (a : α) : p.map f (f a) = p a := by
  rw [PMF.map_apply, tsum_eq_single a]
  · simp
  · intro b hb; rw [if_neg (fun h => hb (hf h).symm)]

theorem map_off_image {α β : Type} (p : PMF α) {f : α → β} (b : β) (hb : ∀ a, f a ≠ b) : p.map f b = 0 := by
  rw [PMF.map_apply]; simp [fun a => (hb a).symm]

namespace Prep
variable (P : Prep)

theorem full_masks (h : P.Masks) : P.full.Masks := by
  intro H A s k g a mu
  obtain ⟨h1, -⟩ := h H A s k g a mu
  refine ⟨?_, fun r hr hn => ?_⟩
  · rw [← h1]; simp only [PMF.map_comp]; rfl
  · simp only [PMF.support_map, Set.mem_image] at hr
    obtain ⟨r', -, rfl⟩ := hr
    dsimp only at hn ⊢
    rw [hn]; rfl

theorem full_fit (h : P.Fit) : P.full.Fit := by
  intro H A s k g a mu x σ h1 h2
  let f : (P.View × Option P.Rel) × Option Sig → (P.View × Option (Option P.Rel × Sig)) × Option Sig :=
    fun r => ((r.1.1, r.2.map fun σ => (r.1.2, σ)), r.2)
  let e : P.View × Option P.Rel → P.View × Option (Option P.Rel × Sig) := fun x => (x.1, some (x.2, σ))
  have he : Injective e := by
    rintro ⟨v, r⟩ ⟨v', r'⟩ hh
    simp only [e, Prod.mk.injEq, Option.some.injEq, and_true] at hh
    exact Prod.ext hh.1 hh.2
  change (P.real H A s k g a mu).map f (x, some σ) = _ * (_ * (P.fit H A (image A s) k g a σ).map (Option.map e) (some x))
  by_cases hx : ∃ y, e y = x
  · obtain ⟨y, rfl⟩ := hx
    have e1 : (P.real H A s k g a mu).map f (e y, some σ) = P.real H A s k g a mu (y, some σ) := by
      rw [PMF.map_apply, tsum_eq_single (y, some σ)]
      · exact if_pos rfl
      · rintro ⟨⟨v, r⟩, o⟩ hb
        refine if_neg fun hh => hb ?_
        simp only [f, e, Prod.mk.injEq] at hh
        obtain ⟨⟨hv, hr⟩, rfl⟩ := hh
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq, and_true] at hr
        exact Prod.ext (Prod.ext hv.symm hr.symm) rfl
    have e2 := map_at_image (P.fit H A (image A s) k g a σ) (Option.map_injective he) (some y)
    rw [e1, h H A s k g a mu y σ h1 h2, ← e2]; rfl
  · have e1 := map_off_image (P.real H A s k g a mu) (f := f) (x, some σ) (by
      rintro ⟨⟨v, r⟩, o⟩ hh
      simp only [f, Prod.mk.injEq] at hh
      obtain ⟨hx', rfl⟩ := hh
      exact hx ⟨(v, r), hx'⟩)
    have e2 := map_off_image (P.fit H A (image A s) k g a σ) (f := Option.map e) (some x) (fun r hh => by
      cases r with
      | none => simp at hh
      | some y => exact hx ⟨y, Option.some.inj hh⟩)
    rw [e1, e2]; simp
end Prep

theorem full_of : Full := fun P hm hu hf hr => ⟨P.full_masks hm, hu, P.full_fit hf, hr⟩
end Wrapped
