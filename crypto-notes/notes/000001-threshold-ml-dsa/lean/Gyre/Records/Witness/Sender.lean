import Gyre.Records.Proof.Seats
/-! # A link has one sender -/
noncomputable section
namespace Gyre.Records.Witness
open Common Classical
open Gyre.Engine (Setup Party)
variable {p : Setup} {π : Primitives}

theorem linkTo_link {σ : Drawn p π} {a i u ek t b} (h : linkTo σ a i u ek = use (.link t b)) : ∃ k g, seatOf π u.2.2 i = some k ∧ t = tag k g ∧
    ∃ x, σ[b.val]? = some x ∧ x.2.2 = ek ∧ if g then x.2.1.1.map Label.purpose = some u else x.2.1 = u := by
  have at' {g c} (e : linkAt u.2.2 i g c = use (.link t b)) : ∃ k, seatOf π u.2.2 i = some k ∧ t = tag k g ∧ c = b := by
    rcases linkAt_cases u.2.2 i g c with e' | ⟨k, hk, e'⟩ <;> rw [e'] at e
    · cases e
    · obtain ⟨rfl, rfl⟩ := Service.link.inj (Sum.inl.inj (Prog.ask.inj e).1); exact ⟨k, hk, rfl, rfl⟩
  unfold linkTo at h
  split at h
  · rename_i e; obtain ⟨k, hk, rfl, rfl⟩ := at' h; exact ⟨k, false, hk, rfl, by simpa using List.find?_some e⟩
  · rename_i e; obtain ⟨k, hk, rfl, rfl⟩ := at' h; exact ⟨k, true, hk, rfl, by simpa using List.find?_some e⟩
  · cases Sum.inl.inj (Prog.ask.inj h).1
/-- Two encapsulations that use one link come from one party, for one purpose and to one key, also if more link keys are drawn between them. -/
theorem one_sender {σ σ' : Drawn p π} (later : σ <+: σ') {a a' i i' u u' ek ek' t b} (h : linkTo σ a i u ek = use (.link t b))
    (h' : linkTo σ' a' i' u' ek' = use (.link t b)) : i = i' ∧ u = u' ∧ ek = ek' := by
  obtain ⟨k, g, hk, rfl, x, hx, rfl, hu⟩ := linkTo_link h
  obtain ⟨k', g', hk', e, y, hy, rfl, hu'⟩ := linkTo_link h'
  obtain ⟨τ, rfl⟩ := later
  rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 hx).1, hx] at hy
  obtain rfl := Option.some.inj hy
  obtain ⟨rfl, e₂⟩ := Prod.mk.inj (finProdFinEquiv.injective e)
  obtain rfl : g = g' := by cases g <;> cases g' <;> first | rfl | exact absurd e₂ (by decide)
  obtain rfl : u = u' := by
    cases g
    exacts [hu.symm.trans hu', Option.some.inj (hu.symm.trans hu')]
  exact ⟨seatOf_inj hk hk', rfl, rfl⟩
end Gyre.Records.Witness
