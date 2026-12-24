import RobustTools.Proof.Tallies
import RobustTools.Proof.Keys
/-! Facts on the simulation of entries, for proofs that import it. -/
noncomputable section
namespace RobustTools.Proof.Tallies
open Finset Function Classical Common Tallying Entries
set_option linter.unusedSectionVars false
variable {H : Type} [Fintype H] {f : ℕ} {G : Tallying H f} {L : G.Log} {κ : G.Key} {j : H} {a : G.Frame} {d : G.Own} {c : G.Rg}

theorem spanned_eq_bot : spanned L κ d c = ⊥ ↔ tested L κ d c = 0 := by
  constructor
  · exact fun h => funext fun i => AddSubgroup.mem_bot.1 (h ▸ Ideal.subset_span ⟨i, rfl⟩)
  · refine fun h => eq_bot_iff.2 fun y hy => ?_
    obtain ⟨b, rfl⟩ := mem_spanned.1 hy
    simp [h]

/-- Before an opening, the last commit fixes the honest sum exactly if all tested values are zero in each ring in use. -/
theorem tight_iff (sh : L.shown a.blind = none) :
    Committing.Goal.Tight (S := G.commits) (L.goal κ a d) a.rings ↔ ∀ c ∈ a.rings, tested L κ d c = 0 := by
  refine forall₂_congr fun c _ => ?_
  rw [goal_none sh]
  split_ifs with p
  · simpa using p.2
  · simp [spanned_eq_bot]

variable (m u : G.Entry)
/-- An entry that is not the last one is the uniform value. -/
theorem entry_early (hc : c ∈ a.rings) (early : ¬ L.Others κ a.P j) : (L.goal κ a d).entry a.rings (L.Others κ a.P j) m u c = u c := by
  simp only [Committing.Goal.entry, if_pos hc, if_neg early]
/-- In fields, the last entry before an opening makes the sum of the terms if the tested values are zero, and else it is the uniform
value. -/
theorem entry_field (plain : G.plain) (sh : L.shown a.blind = none) (hc : c ∈ a.rings) (last : L.Others κ a.P j) :
    (L.goal κ a d).entry a.rings (L.Others κ a.P j) m u c =
      if tested L κ d c = 0 then d.t c + L.total κ (·.1.t c) - m c else u c := by
  simp only [Committing.Goal.entry, if_pos hc, if_pos last, goal_none sh]
  by_cases z : tested L κ d c = 0
  · simp [z, spanned_eq_bot.2 z, pick_bot]
  · simp [z, plain]
/-- In other rings, it adds a uniform element of the ideal of the tested values. -/
theorem entry_ring (plain : ¬ G.plain) (sh : L.shown a.blind = none) (hc : c ∈ a.rings) (last : L.Others κ a.P j) :
    (L.goal κ a d).entry a.rings (L.Others κ a.P j) m u c = d.t c + L.total κ (·.1.t c) - m c + pick (spanned L κ d c) (u c) := by
  simp [Committing.Goal.entry, if_pos hc, if_pos last, goal_none sh, plain]
/-- In all rings, it makes the sum of the terms if the tested values are zero. -/
theorem entry_zero (sh : L.shown a.blind = none) (hc : c ∈ a.rings) (last : L.Others κ a.P j) (z : tested L κ d c = 0) :
    (L.goal κ a d).entry a.rings (L.Others κ a.P j) m u c = d.t c + L.total κ (·.1.t c) - m c := by
  simp [Committing.Goal.entry, if_pos hc, if_pos last, goal_none sh, z, spanned_eq_bot.2 z, pick_bot]
/-- After an opening, the last entry follows from the terms, the blinds and the tested values. -/
theorem entry_open {β} (sh : L.shown a.blind = some β) (hc : c ∈ a.rings) (last : L.Others κ a.P j) :
    (L.goal κ a d).entry a.rings (L.Others κ a.P j) m u c = d.t c + L.total κ (·.1.t c) + ∑ i, β c i * tested L κ d c i - m c := by
  simp [Committing.Goal.entry, if_pos hc, if_pos last, goal_some sh, pick_bot]

/-- Among `3f + 1` holders, let each party form one entry at most for each label of blinds, and let tallies have `2f + 1` senders or more.
Then a label serves one completion. -/
theorem one_completion (hN : Fintype.card H = 3 * f + 1) (hC : #G.corrupt ≤ f) (neat : Neat L) (honest : j ∈ a.P \ G.corrupt)
    (many : 2 * f + 1 ≤ #a.P) (same : ∀ l y, L.made κ l = some y → y.1 = a)
    (once : ∀ l κ₁ κ₂ y₁ y₂, L.made κ₁ l = some y₁ → L.made κ₂ l = some y₂ → y₁.1.blind = y₂.1.blind → κ₁ = κ₂)
    (first : ∀ κ' y, L.made κ' j = some y → y.1.blind ≠ a.blind) (last : L.Others κ a.P j) (κ' : G.Key) (c : G.Rg) :
    ¬ L.Done κ' a.blind c := by
  rintro ⟨j', y', s', hb, -, all⟩
  have made (l : H) (hl : l ∈ y'.1.P \ G.corrupt) : ∃ y, L.made κ' l = some y ∧ y.1 = y'.1 := by
    by_cases e : l = j'
    · exact ⟨y', e ▸ s', rfl⟩
    · obtain ⟨y, s⟩ := Option.ne_none_iff_exists'.1 (all l (mem_erase.2 ⟨e, hl⟩))
      exact ⟨y, s, (neat _ _ _ s').2.2 _ _ s⟩
  have no : j ∉ y'.1.P := fun hj => by
    obtain ⟨y, s, e⟩ := made j (mem_sdiff.2 ⟨hj, (mem_sdiff.1 honest).2⟩)
    exact first κ' y s (e ▸ hb)
  obtain ⟨l, hl, hl'⟩ := ((twoSets H f G.corrupt a.P y'.1.P hN hC).1 many (neat _ _ _ s').2.1).2
  obtain ⟨y₁, s₁, e₁⟩ := made l (mem_sdiff.2 ⟨(mem_inter.1 hl).2, hl'⟩)
  obtain ⟨y₂, s₂⟩ := Option.ne_none_iff_exists'.1 (last l (mem_erase.2 ⟨fun e => no (e ▸ (mem_inter.1 hl).2),
    mem_sdiff.2 ⟨(mem_inter.1 hl).1, hl'⟩⟩))
  obtain rfl : κ' = κ := once l _ _ _ _ s₁ s₂ (by rw [e₁, hb, same _ _ s₂])
  exact no (same _ _ s' ▸ (mem_sdiff.1 honest).1)

end RobustTools.Proof.Tallies
