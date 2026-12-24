import Reshare.Proof.KeyFiles.Step

/-! The claims on safety follow from the invariant. -/

namespace Reshare.KeyFiles

theorem whole : Whole := by
  intro K P N X _ _ _ _ s st hr r o hf
  have h := hr.inv
  have each : ∀ p ∈ s.member (s.home r),
      (st.place (s.home r) p).faulty = true ∨ Keeps s st r p ∨ Passed s st r p := by
    intro p hp
    rcases h.whole r o hf p hp with n | n
    · rcases ((h.loc _ o p).nam r n).2.2.1 with w | w | w
      · cases d : due (st.held p) (s.home r) (st.place (s.home r) p) with
        | true => exact Or.inr (Or.inr (h.passed o d n))
        | false =>
          obtain ⟨_, _, _, a, b⟩ := (h.loc _ o p).sto w
          cases g : (st.place (s.home r) p).garbled with
          | true => exact Or.inl ((h.loc _ o p).gar g)
          | false => exact Or.inr (Or.inl ⟨⟨w, g⟩, n, a, b, d⟩)
      · exact Or.inl w
      · exact Or.inr (Or.inr w)
    · exact Or.inl n.2
  refine ⟨each, fun np hc => ?_, ?_⟩
  · have sub : s.member (s.home r) ⊆ holders s st r ∪ faulty s st (s.home r) := by
      intro p hp
      simp only [holders, faulty, Finset.mem_union, Finset.mem_filter]
      cases z : (st.place (s.home r) p).faulty with
      | true => exact Or.inr ⟨hp, rfl⟩
      | false =>
        rcases each p hp with a | a | a
        · rw [z] at a; cases a
        · exact Or.inl ⟨hp, rfl, a⟩
        · exact absurd a (np p hp)
    have := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
    omega
  · obtain ⟨t, a, b⟩ := h.top r hf
    exact ⟨t, a, b, fun p ⟨r', c, d, e⟩ => absurd (b.2 r' (h.took p r' c) d) (not_le.mpr e)⟩

theorem gone : Gone := by
  intro K P N X _ _ _ _ s st fr hr r p k o hs lt sv hp
  have h := hr.inv
  have l := h.loc k o p
  suffices lv : (st.place k p).Leaving by
    refine ⟨lv, fun idle => ?_⟩
    obtain ⟨a, b, c⟩ := idle k hp
    rcases lv with z | z | z | z
    · exact z
    · rw [(h.lst k o p).sound z.1 z.2] at a; cases a
    · exact absurd z b
    · rw [c] at z; cases z
  cases hg : (st.place k p).garbled with
  | true => exact Or.inr (Or.inr (Or.inr hg))
  | false =>
  cases hx : (st.place k p).exposed with
  | true => exact Or.inl (Or.inl hx)
  | false =>
    obtain ⟨g, g1, g2⟩ := h.seen p r hs
    have fin : (st.place k p).serves = true → (st.place k p).key = some (s.key r) →
        (st.place k p).Leaving := fun a b =>
      ((h.lst k o p).full fr (due_iff.mpr ⟨a, _, g, b, g1, lt.trans_le g2⟩)).elim
        (fun z => Or.inr (Or.inl ⟨z, a⟩)) fun z => Or.inl (Or.inl z)
    have made : ∀ r', s.purpose k = none → s.home r' = k → s.key r' = s.key r →
        (st.place k p).name = some r' := by
      intro r' a b c
      obtain ⟨r1, t, _, k1⟩ := h.held p _ g g1
      obtain ⟨r0, f0, k0, g0⟩ :=
        (h.root r1 (h.apart.1.1 r1 r' (k1.trans c.symm) ▸ b ▸ o) (h.took p r1 t)).2
      subst b
      obtain rfl := fr r' r0 o a g0 ((k0.trans k1).trans c.symm).symm
      exact (h.whole _ o f0 p hp).resolve_right fun z => by simp [hx] at z
    cases w : (st.place k p).word with
    | unborn => exact Or.inl (Or.inr (l.blank w).2.1)
    | gone => exact Or.inl (Or.inr (l.gone w))
    | closed => exact Or.inr (Or.inr (Or.inl w))
    | broken => exact Or.inl (Or.inl (l.brk w))
    | «open» =>
      rcases sv with a | ⟨a, r', b, c⟩
      · exact fin (serves_iff.mpr ⟨Or.inl w, hg⟩) ((l.opn w).2.1.trans a)
      · have := made r' a b c
        rw [(l.opn w).1] at this; cases this
    | stored =>
      obtain ⟨r2, n, ky, _⟩ := l.sto w
      refine fin (serves_iff.mpr ⟨Or.inr w, hg⟩) (ky.trans (congrArg some ?_))
      rcases sv with a | ⟨a, r', b, c⟩
      · obtain ⟨b, c, _⟩ := l.nam r2 n
        rcases c with c | c <;> rw [b, a] at c
        · cases c
        · exact (Option.some.inj c).symm
      · have := made r' a b c
        rw [n] at this; cases this; exact c

theorem oneName : OneName := fun _ _ _ _ _ _ _ _ _ _ hr => hr.inv.one

theorem oneLine : OneLine := by
  intro K P N X _ _ _ _ s st fr hr r r' o hf hf' hk ne
  have sv : Serves s (s.home r) (s.key r) :=
    (hr.inv.root r o hf).1.elim (fun z => Or.inr ⟨z, r, rfl, rfl⟩) Or.inl
  exact ⟨fun c => ne (hr.inv.one r r' o hf hf' c),
    fun c p hp z => gone K P N X s st fr hr r' p _ o z c (hk ▸ sv) hp⟩

theorem finishes : Finishes := by
  intro K P N X _ _ _ _ s st hr k p o hc
  rcases hc with ⟨a, b⟩ | ⟨w, g⟩
  · have d := (hr.inv.lst k o p).sound a b
    obtain ⟨w, g⟩ := serves_iff.mp b
    have w' : (st.place k p).word ≠ .closed := by rcases w with w | w <;> simp [w]
    simp [w', g, a, d, run, step, State.put, set, Place.material, Place.Reads]
  · simp [w, g, run, step, State.put, set, Place.material, Place.Reads]

end Reshare.KeyFiles
