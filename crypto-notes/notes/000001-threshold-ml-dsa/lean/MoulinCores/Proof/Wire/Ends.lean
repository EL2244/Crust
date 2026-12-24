import MoulinCores.Proof.Wire.Ends.Lock

/-! # Both ends of the first kind, and the calls of its translator -/
noncomputable section
namespace MoulinCores.Wire.First
open Common Common.KeyOnly Finset Function Classical

theorem stepEnds : StepEnds := fun _ _ panel C C' N A ok sub card =>
  have hC := card ▸ card_le_card sub
  ⟨Ends.outer panel C N A, fun _ _ _ => Ends.outer_calls panel C N, Ends.game_le panel C C' N ok hC A,
    Ends.of_coupled panel C C' N A (Ends.Rel C C' N) (fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, .first ok hC, .first, .first ok hC, nofun, nofun,
      fun _ _ _ h => by simp [Book.At] at h, ∅, subset_rfl, by simp, rfl, nofun⟩)
    (fun g _ z s u h => Ends.step g ok hC sub card z s u h) fun _ _ _ h => by rw [h.2.2.2.book]; exact ⟨rfl, rfl⟩⟩

namespace Ends
variable {p : Profile} {R : Rings p} {α : Type} (panel : p.Crew → Finset p.Party) (C C' : Finset p.Party) (N : Counts)
section
variable {Q : Type} {Y : Q → Type} {c : Q → ℕ}
theorem costs_aside {d : With (R := R) Q Y α} {n} (h : Costs (Sum.elim c fun _ => 0) d n) : Costs c (aside Table.law d) n := by
  refine Costs.map (Costs.serve ?_ h _)
  rintro (z | z) T
  · exact (Costs.call le_rfl).map
  · simp only [keeps]; split
    · trivial
    · exact (Costs.sample _ _).map
theorem costs_look (z : Table R) : Costs (Sum.elim c fun _ => 0) (look (A := Y) z) 0 := Costs.call le_rfl
theorem costs_fake (k lead m ν) (M : Notes R) (j l) : Costs (Sum.elim c fun _ => 0) (fake (A := Y) panel C C' k lead m ν M j l) 0 := by
  rw [fake_eq, ← draws_via (Q := Empty) (A := fun _ => Unit) C (fun | .inl e => e.elim | .inr z => look z) fun _ => rfl]
  refine Costs.map (Costs.via (c := fun _ => 0) ?_ (Costs.zero _ 0))
  rintro (e | z)
  · exact e.elim
  · exact costs_look z
end
theorem costs_translate {c : Bytes ⊕ Call p → ℕ} {u w : ℕ} (hu : ∀ z, c (.inl z) ≤ u) (hw : ∀ x, c (.inr x) ≤ w) {c' : Bytes ⊕ Move R → ℕ}
    (h₁ : ∀ z, u ≤ c' (.inl z)) (h₂ : ∀ x a b t, 4 * u + w ≤ c' (.inr (.call x a b t))) (h₃ : ∀ a j e, w ≤ c' (.inr (.answer a j e)))
    {A : Player R α} {n} (hA : Costs c' A n) : Costs c (translate panel C C' N A) n := by
  refine Costs.map (costs_aside (Costs.serve ?_ hA _))
  rintro (z | z | ⟨x, named, pool, reply⟩ | ⟨j, z, named⟩ | ⟨a, j, e⟩) ⟨W, M⟩
  · exact Costs.map (Costs.call ((hu z).trans (h₁ z)))
  · refine Costs.map ?_
    cases M.set z with
    | none => exact (costs_look _).le (Nat.zero_le _)
    | some v => trivial
  · refine Costs.le (a := 4 * u + w) ?_ (h₂ ..)
    show Costs _ (relay panel C C' N _ _) _
    by_cases hx : W.Admits N x
    · rw [relay_eq panel C C' N named pool reply hx]
      refine Costs.bind (a := w) (b := 4 * u) (Costs.call (hw x)) (fun r' => Costs.bind (a := u * 4) (b := 0) ?_ (fun o => ?_) (by omega)) (by omega)
      · refine Costs.via ?_ ((step_hashes C N x W.book).times u)
        rintro (z | z)
        · exact Costs.call (by simpa using hu z)
        · trivial
      · simp only [restR]
        rcases toSend o.2 _ with _ | ⟨⟨j, l⟩, q⟩
        · rcases testing o.2 x _ with _ | ⟨a, j, v⟩ <;> trivial
        · exact (costs_fake panel C C' ..).map
    · rw [relay, if_neg hx]; trivial
  · exact Costs.ite ((costs_look _).le (Nat.zero_le _)).map.map trivial
  · refine Costs.le (a := w) ?_ (h₃ ..)
    show Costs _ (relay panel C C' N _ _) _
    simp only [relay]
    split
    · refine Costs.ite trivial ((costs_fake panel C C' ..).bind (b := w) (fun o => ?_) (by omega))
      refine Costs.ite (Costs.bind (a := w) (b := 0) (Costs.call (hw _)) (fun _ => ?_) le_rfl) trivial
      exact (Costs.sample _ 0).map.bind (fun _ => Costs.pure _ 0) le_rfl
    · trivial
end Ends

theorem translatorCalls : TranslatorCalls := fun _ _ panel C C' N _ A h h' m hA => by
  refine ⟨costs_iff.1 (Ends.costs_translate panel C C' N (u := 1) (w := 0) (fun _ => le_rfl) (fun _ => le_rfl) ?_ ?_ ?_
      ((costs_iff.2 hA.1).add ((costs_iff.2 hA.2.2).times 4))),
    costs_iff.1 (Ends.costs_translate panel C C' N (u := 0) (w := 1) (fun _ => le_rfl) (fun _ => le_rfl) ?_ ?_ ?_ (costs_iff.2 hA.2.2))⟩
  all_goals intros; simp

end MoulinCores.Wire.First
