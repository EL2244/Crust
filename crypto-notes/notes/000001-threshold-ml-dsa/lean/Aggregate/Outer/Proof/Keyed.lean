import Aggregate.Outer.Statement.Keyed
open Compressed

/-! # Keyed calls: the proof -/

noncomputable section
namespace Aggregate.Outer
open Classical Aggregate.Iop Aggregate.Iop.Chains Aggregate.Iop.Oracle Function
variable {C V I : Type} {S : SysFR C V} {shared : S.Label → Prop}

theorem place_inj (k : I) : Injective (place (S := S) shared k) := fun _ _ h => congrArg Prod.snd h
theorem view_put (k : I) (D : DB (Keyed I C) V) (c : C) (u : V) :
    view shared k (D.put (place shared k c) u) = (view shared k D).put c u := by
  funext x
  simp only [view, DB.put, update_apply, (place_inj k).eq_iff]
theorem view_drop (k : I) (D : DB (Keyed I C) V) (c : C) :
    view shared k (D.drop (place shared k c)) = (view shared k D).drop c := by
  funext x
  simp only [view, DB.drop, update_apply, (place_inj k).eq_iff]
theorem view_drop_other (k : I) (D : DB (Keyed I C) V) {j} (h : ∀ c, place shared k c ≠ j) :
    view shared k (D.drop j) = view shared k D := by
  funext x
  simp only [view, DB.drop, update_apply, h x, if_false]
theorem st_of_view {k : I} {D : DB (Keyed I C) V} (h : S.sys.ST (view shared k D)) : (keyed I S shared).sys.ST D := by
  obtain ⟨c, c', u, u', h1, h2, h3, h4, h5⟩ := h
  exact ⟨place shared k c, place shared k c', u, u', fun e => h1 (place_inj k e), h2, h3,
    Prod.ext (congrArg (tag shared k) h4) h4, h5⟩
theorem chance_le' [Fintype V] {A B : Set V} (h : A ⊆ B) : chance A ≤ chance B := by
  unfold chance
  gcongr
  exact (Set.toFinite _)
theorem chance_none [Fintype V] {A : Set V} (h : ∀ u, u ∉ A) : chance A = 0 := by
  rw [Set.eq_empty_of_forall_notMem h]; simp [chance]

theorem Proof.keyedCalls : KeyedCalls := by
  intro C V I _ S shared N hN hcv hfield hM
  refine ⟨⟨fun j k => hM.keys j.2 k, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · rintro ⟨_ | k, c⟩
    · simp [keyed]
    · have sub (P : LKind → Prop) : {p | (keyed I S shared).field (some k, c) p ≠ none ∧ P ((keyed I S shared).lkind p)} ⊆
          (fun p => (tag shared k p, p)) '' {p | S.field c p ≠ none ∧ P (S.lkind p)} := by
        rintro ⟨a, p⟩ ⟨h1, h2⟩
        simp only [keyed, Option.bind_some] at h1
        split_ifs at h1 with ha
        · exact ⟨p, ⟨h1, h2⟩, by rw [ha]⟩
        · exact absurd rfl h1
      exact ⟨((Set.encard_le_encard (sub (· = .digest))).trans (Set.encard_image_le _ _)).trans (hM.fields c).1,
        ((Set.encard_le_encard (sub (· ≠ .digest))).trans (Set.encard_image_le _ _)).trans (hM.fields c).2⟩
  · rintro ⟨_ | k, c⟩ <;> simp [keyed, hM.own]
  · rintro D ⟨k, ch⟩ hb
    obtain ⟨h1, h2, h3⟩ := hM.inside _ ch hb
    exact ⟨⟨_, h1, rfl⟩, h2, by rintro _ ⟨c, hc, rfl⟩; exact h3 c hc⟩
  · rintro D ⟨k, ch⟩ j hst hj
    by_cases h : ∃ c, place shared k c = j
    · obtain ⟨c, rfl⟩ := h
      obtain ⟨h1, h2⟩ := hM.lemmaL (view shared k D) ch c (mt st_of_view hst) fun hc => hj ⟨c, hc, rfl⟩
      simp only [keyed, view_drop, h1, h2, and_self]
    · simp only [keyed, view_drop_other k D (not_exists.1 h), and_self]
  · rintro D ⟨a, c⟩ hj
    have key : ∀ u k ch, (keyed I S shared).sys.Edge D (a, c) u (k, ch) → place shared k (S.last ch) = (a, c) →
        a = some k ∧ place shared k c = (a, c) ∧ S.sys.Edge (view shared k D) c u ch ∧ S.last ch = c := by
      intro u k ch ⟨h1, h2, h3⟩ hl
      have hc : S.last ch = c := congrArg Prod.snd hl
      subst hc
      have hn : ¬ shared (S.label (S.last ch)) := fun hs => hcv _ hs (hM.inside _ ch h2).2.1
      refine ⟨(congrArg Prod.fst hl).symm.trans (if_neg hn), hl, ?_, rfl⟩
      rw [← hl] at h1 h2 h3
      refine ⟨fun hs => h1 (st_of_view (view_put k D _ u ▸ hs)), view_put k D _ u ▸ h2, ?_⟩
      obtain ⟨c', hc', e⟩ := h3
      rw [place_inj k e, view_put] at hc'
      exact hc'
    by_cases h : ∃ k, a = some k ∧ place shared k c = (a, c)
    · obtain ⟨k, ha, hp⟩ := h
      refine le_trans (chance_le' ?_) (hM.last (view shared k D) c (by rw [view, hp, hj]))
      rintro u ⟨⟨k', ch⟩, h1, h2⟩
      obtain ⟨h3, -, h4, h5⟩ := key u k' ch h1 h2
      obtain rfl : k' = k := Option.some.inj (h3.symm.trans ha)
      exact ⟨ch, h4, h5⟩
    · refine (chance_none ?_).le.trans hN.1
      rintro u ⟨⟨k, ch⟩, h1, h2⟩
      exact h ⟨k, (key u k ch h1 h2).1, (key u k ch h1 h2).2.1⟩
  · rintro D ⟨k, ch⟩ _ u hst hb ⟨c, hc, rfl⟩ hl hu
    obtain ⟨c₀, h1, h2⟩ := hM.held (view shared k D) ch c u (mt st_of_view hst) hb hc (fun e => hl (congrArg _ e)) hu
    have hn : ¬ shared (S.label c₀) := fun hs => by simp [hfield c₀ _ hs] at h2
    exact ⟨place shared k c₀, h1, by simp [keyed, place, tag, hn, h2]⟩
  · rintro D ⟨k, ch⟩ hst hb _ ⟨c, hc, rfl⟩ _ ⟨c', hc', rfl⟩ e
    exact congrArg _ (hM.labels _ ch (mt st_of_view hst) hb hc hc' (congrArg Prod.snd e))
  · rintro D ⟨k, ch⟩ hst hb
    exact (Set.encard_image_le _ _).trans (hM.size _ ch (mt st_of_view hst) hb)
  · rintro E ⟨k, ch⟩ j hst hb hj
    by_cases h : ∃ c, place shared k c = j
    · obtain ⟨c, rfl⟩ := h
      refine le_trans (chance_le' ?_) (hM.removal (view shared k E) ch c (mt st_of_view hst) hb hj)
      rintro u ⟨h1, c', hc', e⟩
      rw [place_inj k e, view_put] at hc'
      exact ⟨fun hs => h1 (st_of_view (view_put k E _ u ▸ hs)), hc'⟩
    · refine (chance_none fun u hu => h ?_).le.trans ?_
      · obtain ⟨-, c, -, e⟩ := hu
        exact ⟨c, e⟩
      · split_ifs
        · exact hN.2.1.trans hN.2.2.1
        · exact le_rfl
  · rintro k D (h | ⟨-, ch, h⟩)
    · exact .inl (st_of_view h)
    · exact (_root_.em _).imp_right fun hn => ⟨hn, (k, ch), h⟩

end Aggregate.Outer
