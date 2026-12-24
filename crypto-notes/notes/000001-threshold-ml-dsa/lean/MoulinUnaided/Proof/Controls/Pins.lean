import MoulinUnaided.Statement.Pins
/-! # The three rules at 17 of 25 -/
noncomputable section
namespace MoulinUnaided.Pins
open Common Common.Threshold Moulin Classical Finset
theorem win : Win := fun O R S Q w key s => by
  intro h
  have party {c P} : w.Party c P ↔ P c := ⟨fun ⟨i, e, p⟩ => (s.card i).symm.trans e ▸ p, fun p => ⟨c, s.card c, p⟩⟩
  have hon {c} : (capped S Q).Honest w h c ↔ ¬ w.Corrupt c := by
    rw [Model.Honest, party, party]; exact ⟨fun q c => q.2 ⟨c, fun m => m.1⟩, fun q => ⟨trivial, fun c => q c.1⟩⟩
  have bad : #{c ∈ range 25 | ¬ (capped S Q).Honest w h c} = 16 := by
    rw [show filter _ (range 25) = Ico 9 25 from ext fun c => by simp only [mem_filter, hon, not_not, s.corrupt, mem_range, mem_Ico]; omega]; rfl
  have enough {P : ℕ → Prop} : (capped S Q).Enough w h P ↔ ∃ i < 9, P i := by
    refine ⟨fun e => by_contra fun q => ?_, fun ⟨i, l, p⟩ => ?_⟩
    · refine absurd (le_trans e (card_le_card (t := Ico 9 25) fun c m => ?_)) (show ¬ 17 ≤ #(Ico 9 25) by decide)
      obtain ⟨m, o⟩ := mem_filter.1 m
      exact mem_Ico.2 (o.elim (fun p => ⟨not_lt.1 fun l => q ⟨c, l, p⟩, mem_range.1 m⟩) fun b => (s.corrupt c).1 (not_not.1 (mt hon.2 b)))
    · refine le_trans ?_ (card_le_card (s := insert i (Ico 9 25)) fun c m => mem_filter.2 ?_)
      · rw [card_insert_of_notMem fun m => absurd (mem_Ico.1 m).1 (not_le.2 l)]; exact show 17 ≤ #(Ico 9 25) + 1 by decide
      · rcases mem_insert.1 m with rfl | m
        exacts [⟨mem_range.2 (by omega), .inl p⟩, ⟨mem_range.2 (mem_Ico.1 m).2, .inr fun q => hon.1 q ((s.corrupt c).2 (mem_Ico.1 m))⟩]
  have no {h' new} (e : h' = h) : ¬ (capped S Q).Agreed w (strictAt 4) h' new := fun ⟨aux, a⟩ => by
    subst e
    obtain ⟨i, -, p⟩ := enough.1 a
    obtain ⟨n, p⟩ := party.1 p
    exact s.stays _ _ _ _ _ p
  refine ⟨⟨s.born, fun h' r => ?_⟩, fun msg sig => ⟨fun N ⟨r, e₁, e₂, x, y⟩ => N h .first ⟨r, ⟨e₁, e₂⟩, enough.2 x, fun c m o => (y c (hon.1 o)).1 m,
    fun _ c o a => ⟨(y c (hon.1 o)).2 a, nofun⟩⟩, fun N h' l => ?_⟩⟩
  · obtain rfl : h' = h := by
      induction r with
      | first => rfl
      | next _ a ih => exact absurd a (no ih)
    have this (j : DecidablePred _) : #(@filter _ (fun c => ¬ (capped S Q).Honest w ⟨key, 17, range 25, 0⟩ c) j (range 25)) = 16 := by convert bad
    exact ⟨(this _).trans_lt (show 16 < 17 by decide), (this _).le⟩
  · obtain rfl : h' = h := by
      induction l with
      | first => rfl
      | next _ a _ _ ih => exact absurd a (no ih)
    exact fun ⟨r, e, x, y, z⟩ => N ⟨r, e.1, e.2, enough.1 x, fun c o => ⟨fun m => y c m (hon.2 o), fun a => (z rfl c (hon.2 o) a).1⟩⟩
theorem takes : Takes := by
  refine ⟨fun O R S Q w i n x h => le_trans ?_ h, fun i n m sid a b msg e f => ?_⟩
  · by_cases c : ∃ g T u sid a, x = .inl (.sign ⟨g, T, u, .attempt sid a⟩)
    · obtain ⟨g, T, u, sid, a, rfl⟩ := c
      refine le_trans (Set.encard_le_encard ?_) (Set.encard_insert_le _ (sid, a))
      rintro y ⟨_, _, _, q | q⟩
      exacts [.inl (by cases q; rfl), .inr ⟨_, _, _, q⟩]
    · refine le_trans (Set.encard_le_encard ?_) le_self_add
      rintro y ⟨_, _, _, q | q⟩
      exacts [absurd ⟨_, _, _, _, _, q⟩ c, ⟨_, _, _, q⟩]
  · show Leaves _ (if _ then _ else _)
    rw [if_pos ⟨⟨b, e, rfl, rfl⟩, f⟩, Machine.online]
    dsimp only; rw [e]
    exact fun _ _ _ => ⟨.head _, rfl⟩
end MoulinUnaided.Pins
