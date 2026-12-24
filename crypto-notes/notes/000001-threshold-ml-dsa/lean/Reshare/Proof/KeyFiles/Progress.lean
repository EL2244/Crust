import Reshare.Proof.KeyFiles.Step

/-! A move to a new committee can be played to its key file by honest moves. -/

namespace Reshare.KeyFiles

variable {K P N X : Type} [LinearOrder K] [DecidableEq P] [DecidableEq N] [DecidableEq X]

theorem Leads.trans {s : Setup K P N X} {a b c : State K P N X} (h : Leads s a b)
    (g : Leads s b c) : Leads s a c := by
  induction h with
  | done => exact g
  | move x hx e _ ih => exact .move x hx e (ih g)

theorem Leads.one {s : Setup K P N X} {a b : State K P N X} (x : Action K P N)
    (hx : Honest s a x) (h : step s full a x = some b) : Leads s a b :=
  .move x hx h (.done b)

/-- The same steps at each host of a set, one host after another. -/
theorem phase (s : Setup K P N X) (G : State K P N X → Prop) (A B : State K P N X → P → Prop)
    (h : ∀ st p, G st → A st p → ∃ st', Leads s st st' ∧ G st' ∧ B st' p ∧
      ∀ q, q ≠ p → (A st q → A st' q) ∧ (B st q → B st' q)) (m : Finset P) :
    ∀ st, G st → (∀ p ∈ m, A st p) → ∃ st', Leads s st st' ∧ G st' ∧ (∀ p ∈ m, B st' p) ∧
      ∀ q, q ∉ m → (A st q → A st' q) ∧ (B st q → B st' q) := by
  induction m using Finset.induction_on with
  | empty => exact fun st g _ => ⟨st, .done st, g, by simp, fun _ _ => ⟨id, id⟩⟩
  | insert p m hp ih =>
    intro st g a
    obtain ⟨s1, l1, g1, b1, f1⟩ := ih st g fun q hq => a q (Finset.mem_insert_of_mem hq)
    obtain ⟨s2, l2, g2, b2, f2⟩ := h s1 p g1 ((f1 p hp).1 (a p (Finset.mem_insert_self _ _)))
    refine ⟨s2, l1.trans l2, g2, fun q hq => ?_, fun q hq => ?_⟩
    · rcases Finset.mem_insert.mp hq with rfl | hq
      · exact b2
      · exact (f2 q fun e => hp (e ▸ hq)).2 (b1 q hq)
    · simp only [Finset.mem_insert, not_or] at hq
      exact ⟨fun z => (f2 q hq.1).1 ((f1 q hq.2).1 z), fun z => (f2 q hq.1).2 ((f1 q hq.2).2 z)⟩

omit [DecidableEq P] [DecidableEq N] [DecidableEq X] in
theorem not_due {held : X → Option K} {k : K} {c : Place N X} {x : X} (hk : c.key = some x)
    (h : ∀ g, held x = some g → g ≤ k) : due held k c = false :=
  Bool.eq_false_iff.mpr fun e => by
    obtain ⟨_, y, g, a, b, d⟩ := due_iff.mp e
    rw [hk] at a; cases a
    exact absurd d (not_lt.mpr (h g b))

/-- What the run keeps of an old holder. -/
def Holds (s : Setup K P N X) (t : State K P N X) (r : N) (p : P) : Prop :=
  (t.place (s.home r) p).faulty = false ∧ (t.place (s.home r) p).word = .stored ∧
    (t.place (s.home r) p).garbled = false ∧ (t.place (s.home r) p).name = some r ∧
    (t.place (s.home r) p).share = true ∧ (t.place (s.home r) p).secrets = true ∧
    (t.place (s.home r) p).key = some (s.key r) ∧ ∀ g, t.held p (s.key r) = some g → g ≤ s.home r

omit [DecidableEq P] [DecidableEq X] in
theorem Holds.mem {s : Setup K P N X} {t : State K P N X} {r : N} {p : P} (h : Holds s t r p)
    (m : p ∈ s.member (s.home r)) : p ∈ holders s t r := by
  obtain ⟨a, b, c, d, e, f, g, i⟩ := h
  exact Finset.mem_filter.mpr ⟨m, a, ⟨b, c⟩, d, e, f, not_due g i⟩

theorem progress : Progress := by
  intro K P N X _ _ _ _ s st hr old new shown o _ _ hf hT hand hk low hn hp lt near above blank pos size
  have inv := hr.inv
  have side := hr.side
  have num := hr.2.1
  have ne : s.home old ≠ s.home new := (num _ _ lt).ne
  have o' : s.outside (s.home new) = false := (inv.apart.1.1 new old hn).trans o
  have shownFile : st.file shown = true := hand.elim (side.pub _) fun ⟨q, a, _⟩ => side.seen q _ a
  have held0 : ∀ p ∈ holders s st old, Holds s st old p := by
    intro p hp
    obtain ⟨_, a, ⟨b, c⟩, d, e, f, g⟩ := Finset.mem_filter.mp hp
    obtain ⟨r, n, ky, _⟩ := (inv.loc _ o p).sto b
    rw [d] at n; cases n
    refine ⟨a, b, c, d, e, f, ky, fun i hi => not_lt.mp fun z => ?_⟩
    rw [due_iff.mpr ⟨serves_iff.mpr ⟨Or.inr b, c⟩, _, i, ky, hi, z⟩] at g; cases g
  -- one holder is not exposed
  obtain ⟨m, hm, mx⟩ : ∃ m ∈ holders s st old, (st.place (s.home old) m).exposed = false := by
    by_contra z
    obtain ⟨q, hq⟩ := Finset.card_pos.mp (show 0 < (holders s st old).card by omega)
    have bound := hr.2.2.2 old o (side.got _ q old (held0 q hq).2.2.2.1)
    have : holders s st old ⊆ exposed s st (s.home old) := fun p hp =>
      Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hp).1, by
        by_contra y; exact z ⟨p, hp, by simpa using y⟩⟩
    have := Finset.card_le_card this
    omega
  -- each new host takes a file and gives birth to its place
  obtain ⟨s1, l1, ⟨_, _, g1, x1⟩, b1, _⟩ := phase s
    (fun t => t.file shown = true ∧ AtHand s t shown ∧ (∀ p ∈ holders s st old, Holds s t old p) ∧
      (t.place (s.home old) m).exposed = false)
    (fun t p => p ∈ s.member (s.home new) ∧ t.retired p = false ∧
      (t.place (s.home new) p).word = .unborn ∧ (t.place (s.home new) p).exposed = false ∧
      (t.place (s.home new) p).faulty = false ∧ (t.place (s.home new) p).garbled = false ∧
      ∀ g, t.held p (s.key old) = some g → s.number g < s.number (s.home new))
    (fun t p => (t.place (s.home new) p).word = .open ∧ (t.place (s.home new) p).exposed = false ∧
      (t.place (s.home new) p).faulty = false ∧ (t.place (s.home new) p).garbled = false ∧
      (t.place (s.home new) p).secrets = true ∧
      ∀ g, t.held p (s.key old) = some g → s.number g < s.number (s.home new))
    (by
      intro t p ⟨f, ah, g, gx⟩ ⟨mem, rt, w, ex, fa, ga, b⟩
      obtain ⟨e, e1, _, e3, _⟩ := raise_spec (t.held p (s.key old)) (s.home shown)
      have e4 : s.number e < s.number (s.home new) :=
        e3.elim (fun z => z ▸ above shown shownFile hk) (b e)
      obtain ⟨t1, h1⟩ : ∃ t1, step s full t (.take shown p) = some t1 := by simp [step, f]
      have d1 := h1
      simp only [step, f, if_true, Option.some.injEq] at d1
      obtain ⟨t2, h2⟩ : ∃ t2, step s full t1 (.birth (s.home new) p) = some t2 := by
        subst d1; simp [step, mem, State.each, w, mayBeBorn, hp, set, hk, e1, e4, rt]
      have d2 := h2
      simp only [step] at d2
      split at d2 <;> cases d2
      refine ⟨_, (Leads.one (.take shown p) ah h1).trans
        (Leads.one (.birth (s.home new) p) trivial h2), ⟨?_, ?_, fun q hq => ?_, ?_⟩, ?_,
        fun q hq => ⟨?_, ?_⟩⟩ <;> subst d1
      · exact f
      · refine ah.imp id fun ⟨q, a, c, cl⟩ => ⟨q, set_true a, ?_, fun k => ?_⟩
        · by_cases z : q = p
          · subst z; simp [State.put, set, c, raise]
          · simpa [State.put, set, z] using c
        · have := cl k
          simp only [State.put, State.each, set]
          split
          · simp
          · split <;> exact this
      · have := g q hq
        by_cases c : q = p
        · subst c
          obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := this
          have a9 : e ≤ s.home old := e3.elim (fun z => z ▸ low) (a8 e)
          simp [Holds, State.put, State.each, set, ne, a1, a2, a3, a4, a5, a6, a7, hk, e1, a9]
        · simpa [Holds, State.put, State.each, set, ne, c] using this
      · by_cases c : m = p
        · subst c; simpa [State.put, State.each, set, ne] using gx
        · simpa [State.put, State.each, set, ne, c] using gx
      · simp [State.put, State.each, set, ex, fa, ga, hk, e1, e4]
      · simp [State.put, State.each, set, hq]
      · simp [State.put, State.each, set, hq])
    (s.member (s.home new)) st ⟨shownFile, hand, held0, mx⟩
    (fun p mem => by
      obtain ⟨a, b, c, d⟩ := blank p mem
      refine ⟨mem, a, b, c, d, Bool.eq_false_iff.mpr fun z => ?_, fun g e => ?_⟩
      · rw [(inv.loc _ o' p).gar z] at d; cases d
      · obtain ⟨r, a, b, c⟩ := inv.held p _ g e
        exact b ▸ above r (inv.took p r a) c)
  -- the old places deal
  have l2 : Leads s s1 { s1 with dealt := fun r' => decide (r' = new) || s1.dealt r' } := by
    refine Leads.one (.deal new old) ⟨hT.trans (Finset.card_le_card fun p hp => ?_),
      near, fun q hq => ⟨(b1 q hq).1, (b1 q hq).2.2.2.1⟩⟩ ?_
    · exact (g1 p hp).mem (Finset.mem_filter.mp hp).1
    · obtain ⟨_, a, b, c, _⟩ := g1 m hm
      simp only [step]
      rw [if_pos ⟨hn.symm, lt, Finset.card_pos.mpr ⟨m, Finset.mem_filter.mpr
        ⟨(Finset.mem_filter.mp hm).1, x1, c, Or.inr ⟨a, b⟩⟩⟩⟩]
  -- each new place stores and sends its echo
  obtain ⟨s3, l3, _, b3, _⟩ := phase s (fun t => t.dealt new = true)
    (fun t p => p ∈ s.member (s.home new) ∧ (t.place (s.home new) p).word = .open ∧
      (t.place (s.home new) p).exposed = false ∧
      (t.place (s.home new) p).faulty = false ∧ (t.place (s.home new) p).garbled = false ∧
      (t.place (s.home new) p).secrets = true ∧
      ∀ g, t.held p (s.key old) = some g → s.number g < s.number (s.home new))
    (fun t p => Holds s t new p ∧ (t.place (s.home new) p).exposed = false ∧ t.sent new p = true)
    (by
      intro t p g ⟨mem, w, ex, fa, ga, se, b⟩
      have fit : Fits s new := Or.inr (hn ▸ hp)
      have sn : Sent s t new := Or.inr g
      have rd : (t.place (s.home new) p).Reads .open := ⟨w, ga⟩
      obtain ⟨t1, h1⟩ : ∃ t1, step s full t (.store new p) = some t1 := by simp [step, rd, fit, sn]
      have d1 := h1
      simp only [step, rd, fit, sn, and_self, if_true, Option.some.injEq] at d1
      have hh : Holds s t1 new p := by
        subst d1
        simp only [Holds, State.put, set, and_self, if_true, fa, ga, se, true_and]
        exact fun i hi => (num _ _ (b i (hn ▸ hi))).le
      obtain ⟨t2, h2⟩ : ∃ t2, step s full t1 (.echo new p) = some t2 := by
        simp [step, hh.2.2.2.1]
      have d2 := h2
      simp only [step] at d2
      split at d2 <;> cases d2
      refine ⟨_, (Leads.one (.store new p) trivial h1).trans
        (Leads.one (.echo new p) (hh.mem mem) h2), ?_, ⟨hh, ?_, ?_⟩,
        fun q hq => ⟨?_, ?_⟩⟩ <;> subst d1
      · exact g
      · simp [State.put, set, ex]
      · simp [set]
      · simp [State.put, set, hq]
      · simp [Holds, State.put, set, hq])
    (s.member (s.home new)) { s1 with dealt := fun r' => decide (r' = new) || s1.dealt r' }
    (by simp) (fun p hp => ⟨hp, b1 p hp⟩)
  -- each new place writes its mark
  obtain ⟨s4, l4, g4, b4, _⟩ := phase s
    (fun t => ∀ q ∈ s.member (s.home new), Holds s t new q ∧
      (t.place (s.home new) q).exposed = false ∧ t.sent new q = true)
    (fun _ p => p ∈ s.member (s.home new))
    (fun t p => (t.place (s.home new) p).mark = true)
    (by
      intro t p g mem
      obtain ⟨⟨_, w, ga, n, _⟩, _⟩ := g p mem
      refine ⟨t.put (s.home new) p { t.place (s.home new) p with mark := true },
        Leads.one (.mark new p) (fun q hq => (g q hq).1.mem hq) ?_, fun q hq => ?_, ?_,
        fun q hq => ⟨id, ?_⟩⟩
      · simp only [step]
        rw [if_pos ⟨⟨w, ga⟩, n, fun q hq _ => (g q hq).2.2⟩]
      · have := g q hq
        by_cases c : q = p
        · subst c; simpa [Holds, State.put, set] using this
        · simpa [Holds, State.put, set, c] using this
      · simp [State.put, set]
      · simp [State.put, set, hq])
    (s.member (s.home new)) s3 b3 (fun _ hq => hq)
  -- the new committee signs its report
  have l5 : Leads s s4 (s4.fire s new) := by
    refine Leads.one (.certify new) (size.trans (Finset.card_le_card fun p hp =>
      Finset.mem_filter.mpr ⟨(g4 p hp).1.mem hp, b4 p hp⟩)) ?_
    obtain ⟨q, hq⟩ := Finset.card_pos.mp (pos.trans_le size)
    simp only [step]
    exact if_pos (Finset.card_pos.mpr ⟨q, Finset.mem_filter.mpr
      ⟨hq, (g4 q hq).2.1, (g4 q hq).1.2.2.2.1, fun _ => b4 q hq⟩⟩)
  exact ⟨_, l1.trans (l2.trans (l3.trans (l4.trans l5))), by simp [State.fire]⟩

end Reshare.KeyFiles
