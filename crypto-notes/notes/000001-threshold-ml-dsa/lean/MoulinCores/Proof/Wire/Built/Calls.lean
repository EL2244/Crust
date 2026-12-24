import MoulinCores.Statement.Wire.Built
import MoulinCores.Proof.Wire.FirstKind

/-! # Built messages: the calls of the translator, and the bounds -/
noncomputable section
namespace MoulinCores.Wire.First.Built
open Common Common.KeyOnly Finset Function Classical
variable {p : Profile} {R : Rings p} {α : Type} {c : Bytes ⊕ Move R → ℕ} {d : ℕ}

theorem costs_fetch (hd : ∀ j y n, c (.inr (.deposit j y n)) ≤ d) (j y n) (M : Memo R) : Costs c (fetch j y n M) d := by
  unfold fetch
  exact Costs.ite (Costs.call (hd ..)).map trivial
theorem costs_fold (hd : ∀ j y n, c (.inr (.deposit j y n)) ≤ d) (κ : Name) (L : List p.Party) (M : Memo R) :
    Costs c (L.foldlM (fun M j => fetch j (.pool κ.1) (fun _ => {}) M >>= fetch j (.kit κ) fun _ => {}) M) (2 * L.length * d) := by
  induction L generalizing M with
  | nil => trivial
  | cons j L ih =>
    rw [List.foldlM_cons]
    refine Costs.bind (a := 2 * d) (b := 2 * L.length * d)
      (Costs.bind (a := d) (b := d) (costs_fetch hd ..) (fun _ => costs_fetch hd ..) (by omega)) (fun M => ih M) ?_
    rw [List.length_cons]; exact le_of_eq (by ring)
theorem costs_translate {c' : Bytes ⊕ Move R → ℕ} {u : ℕ} (hd : ∀ j y n, c (.inr (.deposit j y n)) ≤ d)
    (hu : ∀ x n k r, c (.inr (.call x n k r)) ≤ u) (h₀ : ∀ z, c (.inl z) ≤ c' (.inl z)) (h₁ : ∀ z, c (.inr (.hash z)) ≤ c' (.inr (.hash z)))
    (h₂ : ∀ x n k r, u + 2 * p.N * d ≤ c' (.inr (.call x n k r))) (h₃ : ∀ j y n, 2 * d ≤ c' (.inr (.deposit j y n)))
    (h₄ : ∀ a j e, c (.inr (.answer a j e)) ≤ c' (.inr (.answer a j e))) {A : Player R α} {n} (hA : Costs c' A n) : Costs c (translate A) n := by
  refine Costs.map (Costs.serve ?_ hA _)
  rintro (z | z | ⟨x, named, pool, reply⟩ | ⟨j, y, named⟩ | ⟨a, j, e⟩) M
  · exact (Costs.call (h₀ z)).map
  · exact (Costs.call (h₁ z)).map
  · refine Costs.le (a := u + 2 * p.N * d) ?_ (h₂ ..)
    show Costs _ (relay _ _) _
    have all (v : View) (M : Memo R) := costs_fold hd v.kit (univ : Finset p.Party).toList M
    rw [length_toList, card_univ, Fintype.card_fin] at all
    simp only [relay]
    split
    all_goals
      refine Costs.bind (a := u) (b := 2 * p.N * d) (Costs.call (hu ..)) (fun o => ?_) le_rfl
      split
      · exact Costs.ite trivial (Costs.bind (b := 0) (all ..) (fun _ => trivial) le_rfl)
      · trivial
  · refine Costs.le (a := 2 * d) ?_ (h₃ ..)
    show Costs _ (relay _ _) _
    simp only [relay]
    refine Costs.ite trivial (Costs.bind (a := d) (b := d) (costs_fetch hd ..) (fun M => ?_) (by omega))
    split
    · trivial
    · split
      · exact Costs.bind (b := 0) (costs_fetch hd ..) (fun _ => trivial) le_rfl
      · trivial
  · exact (Costs.call (h₄ ..)).map

theorem translatorCalls : TranslatorCalls := fun p _ _ A h h' m hA => by
  refine ⟨⟨costs_iff.1 (costs_translate (d := 0) (u := 0) ?_ ?_ ?_ ?_ ?_ ?_ ?_ (costs_iff.2 hA.1)),
      costs_iff.1 (costs_translate (d := 0) (u := 0) ?_ ?_ ?_ ?_ ?_ ?_ ?_ (costs_iff.2 hA.2.1)),
      costs_iff.1 (costs_translate (d := 1) (u := 1) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ((costs_iff.2 hA.2.2).times (2 * p.N + 1)))⟩,
    costs_iff.1 (costs_translate (d := 0) (u := 1) ?_ ?_ ?_ ?_ ?_ ?_ ?_ (costs_iff.2 hA.2.2))⟩
  all_goals first | (intros; simp; done) | (intros; simp; omega) | (intro j _ _; have := j.pos; simp; omega)

variable (panel : p.Crew → Finset p.Party) (C C' : Finset p.Party) (N : Counts) {h h' n m : ℕ}
/-- Deposits cost nothing in the step to the ideal game. -/
theorem realizes_free {ε : ℝ} (ok : p.Ok) (hR : Ok R panel ε) (sub : C ⊆ C') (card : #C' = p.f) {A : Player R (Bytes × Sig)} (hA : A.Calls h h' n)
    (hm : Law.Calls (fun | .inr (.call ..) | .inr (.answer ..) => true | _ => false) A m) :
    Pr (First.game panel C C' N A) ≤ Pr (MoulinCores.game C N (First.translate panel C C' N A)) + (h' + 4 * m) * ε := by
  have hC : #C ≤ p.f := card ▸ card_le_card sub
  have calls : (Ends.outer panel C N A).Calls h' m := ⟨(Ends.outer_calls panel C N hA).1,
    costs_iff.1 (Ends.costs_outer panel C N (fun _ => rfl) (fun _ _ => rfl) (fun _ => le_rfl) (fun _ _ _ _ => Nat.zero_le _)
      (fun _ _ _ _ _ _ => Bool.toNat_le _) (fun _ _ _ _ _ _ _ => Bool.toNat_le _) (fun _ _ _ _ _ _ _ _ => le_rfl) (costs_iff.2 hm))⟩
  have a := Ends.game_le panel C C' N ok hC A
  have b := stepBoard p R panel C C' ε _ h' m ok hR sub card calls
  have c : Pr (run (lockBoard panel C C') (Ends.outer panel C N A)) ≤ Pr (MoulinCores.game C N (First.translate panel C C' N A)) :=
    Ends.of_coupled panel C C' N A (Ends.Rel C C' N) (fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, .first ok hC, .first, .first ok hC, nofun, nofun,
      fun _ _ _ h => by simp [Book.At] at h, ∅, subset_rfl, by simp, rfl, nofun⟩)
    (fun g _ z s u h => Ends.step g ok hC sub card z s u h) fun _ _ _ h => by rw [h.2.2.2.book]; exact ⟨rfl, rfl⟩
  linarith
theorem calls_free {A : Player R α} (hA : A.Calls h h' n)
    (hm : Law.Calls (fun | .inr (.call ..) | .inr (.answer ..) => true | _ => false) A m) : (First.translate panel C C' N A).Calls (h + 4 * m) m := by
  refine ⟨costs_iff.1 (Ends.costs_translate panel C C' N (u := 1) (w := 0) (fun _ => le_rfl) (fun _ => le_rfl) ?_ ?_ ?_
      ((costs_iff.2 hA.1).add ((costs_iff.2 hm).times 4))),
    costs_iff.1 (Ends.costs_translate panel C C' N (u := 0) (w := 1) (fun _ => le_rfl) (fun _ => le_rfl) ?_ ?_ ?_ (costs_iff.2 hm))⟩
  all_goals intros; simp

theorem unforgeable_of (t : Translates) (u : MoulinCores.Unforgeable) (i : MoulinCores.InNumbers) : Unforgeable := by
  intro p R panel C C' N A h h' m ε ok hR sub card hQ hA B y
  have hC : #C ≤ p.f := card ▸ card_le_card sub
  obtain ⟨k₁, k₂⟩ := translatorCalls p R _ A h h' m hA
  have a := t p R panel C C' N A ε ok hR hC
  have b := realizes_free panel C C' N ok hR sub card k₁ k₂
  have c := calls_free panel C C' N k₁ k₂
  refine ⟨c, fun α h₂ h₃ => ?_, fun x hT => ?_⟩
  · have := u p C N _ _ _ α ok hC hQ h₂ h₃ c
    linarith
  · have := i p C N _ _ _ x ok hC hQ hT c
    linarith

end MoulinCores.Wire.First.Built
