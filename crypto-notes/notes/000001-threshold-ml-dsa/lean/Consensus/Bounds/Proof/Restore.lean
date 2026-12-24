import Consensus.Bounds.Proof.Runs
/-! # Restarts and silent restores: the two worlds -/
noncomputable section
namespace Consensus.Bounds
open Classical Finset

variable {P : Type} {C : Code P}

theorem times_append (a b : List (Event C)) : times (a ++ b) = times a ++ times b := by simp [times]
theorem times_map (l : List P) (ev : P → Event C) (h : ∀ q, ¬ (ev q).Plain) : times (l.map ev) = [] := by
  refine List.filterMap_eq_nil_iff.2 fun e he => ?_
  obtain ⟨q, -, rfl⟩ := List.mem_map.1 he
  have := h q
  cases hq : ev q <;> simp_all [Event.Plain]
theorem plains_append (a b : List (Event C)) : plains (a ++ b) = plains a ++ plains b := by simp [plains]
theorem plains_map (l : List P) (ev : P → Event C) (h : ∀ q, ¬ (ev q).Plain) : plains (l.map ev) = [] := by
  refine List.filter_eq_nil_iff.2 fun e he => ?_
  obtain ⟨q, -, rfl⟩ := List.mem_map.1 he
  simpa using h q
theorem plains_self {A : Finset P} {es : List (Event C)} (h : PlainOn A es) : plains es = es :=
  List.filter_eq_self.2 fun e he => by simpa using (h e he).1
theorem absent {A : Finset P} {es : List (Event C)} (h : PlainOn A es) {p : P} (hp : p ∉ A) :
    ∀ e ∈ es, p ≠ e.party := fun e he hpe => hp (hpe ▸ (h e he).2)

/-- The world w holds two runs at once. The parties of B have a copy for each run, and each other party takes part in
one run at most. -/
structure Both (B A A' : Finset P) (u u' w : World C) : Prop where
  left : ∀ p ∈ A, p ∉ B → w.state p = u.state p
  right : ∀ p ∈ A', p ∉ B → w.state p = u'.state p
  twins : ∀ p ∈ B, u.state p ∈ w.copies p ∧ u'.state p ∈ w.copies p
  sent : u.sent ⊆ w.sent ∧ u'.sent ⊆ w.sent
  only : w.sent ⊆ u.sent ∪ u'.sent

theorem Both.symm {B A A' : Finset P} {u u' w : World C} (h : Both B A A' u u' w) : Both B A' A u' u w :=
  ⟨h.right, h.left, fun p hp => (h.twins p hp).symm, h.sent.symm, Set.union_comm _ _ ▸ h.only⟩

/-- Events of honest code, and rewinds in B. -/
def Twinned (B : Finset P) (es : List (Event C)) : Prop := ∀ e ∈ es, e.Plain ∨ ∃ p ∈ B, ∃ s, e = .rewind p s

theorem Twinned.no_erase {B : Finset P} {es : List (Event C)} (h : Twinned B es) (p : P) : .erase p ∉ es := by
  intro he
  rcases h _ he with h | ⟨_, _, _, h⟩
  · exact h
  · cases h

/-- One step of the first run. -/
theorem Both.step {B A A' : Finset P} {u u' w : World C} (h : Both B A A' u u' w) (sep : ∀ p ∈ A, p ∈ A' → p ∈ B)
    (e : Event C) (hp : e.Plain) (hA : e.party ∈ A) (he : u.Enabled e) :
    ∃ es, Twinned B es ∧ times es = times [e] ∧ w.Runs es ∧ Both B A A' (u.next e) u' (w.after es) ∧
      plains es = [e] ∧ es.length ≤ 2 := by
  have core : ∀ w₁ : World C, w₁.state e.party = u.state e.party → Both B A A' u u' w₁ →
      w₁.Enabled e ∧ Both B A A' (u.next e) u' (w₁.next e) := by
    intro w₁ hs h₁
    obtain ⟨r1, c1⟩ := covers_plain (A := {e.party}) (es := [e]) (w := u) (w' := w₁)
      ⟨by simpa using hs.symm, h₁.sent.1⟩ (by simpa [PlainOn] using hp) ⟨he, trivial⟩
    have st : (u.next e).state e.party = (w₁.next e).state e.party := c1.1 _ (by simp)
    have ne : ∀ p, e ≠ .erase p := fun p hp' => by subst hp'; exact hp
    refine ⟨r1.1, fun p hp' hb => ?_, fun p hp' hb => ?_, fun p hb => ⟨?_, copies_next _ _ (ne p) (h₁.twins p hb).2⟩,
      ⟨c1.2, h₁.sent.2.trans (sent_next _ _)⟩, (sent_plain hp hs).trans (Set.union_subset
        (h₁.only.trans (Set.union_subset_union_left _ (sent_next _ _))) Set.subset_union_left)⟩
    · by_cases q : p = e.party
      · rw [q, st]
      · rw [state_next_ne _ _ q, state_next_ne _ _ q, h₁.left p hp' hb]
    · rw [state_next_ne w₁ e fun q : p = e.party => hb (sep p (q ▸ hA) hp'), h₁.right p hp' hb]
    · by_cases q : p = e.party
      · rw [q, st]; exact Set.mem_insert _ _
      · rw [state_next_ne _ _ q]; exact copies_next _ _ (ne p) (h₁.twins p hb).1
  by_cases hb : e.party ∈ B
  · have h₁ : Both B A A' u u' (w.next (.rewind e.party (u.state e.party))) :=
      ⟨fun p hp' hn => by rw [state_next_ne w (.rewind e.party _) fun q : p = e.party => hn (q ▸ hb), h.left p hp' hn],
        fun p hp' hn => by rw [state_next_ne w (.rewind e.party _) fun q : p = e.party => hn (q ▸ hb), h.right p hp' hn],
        fun p hp' => ⟨copies_next _ _ (by simp) (h.twins p hp').1, copies_next _ _ (by simp) (h.twins p hp').2⟩,
        ⟨h.sent.1.trans (sent_next _ _), h.sent.2.trans (sent_next _ _)⟩, by simpa [World.next, World.move] using h.only⟩
    obtain ⟨a, b⟩ := core _ (by simp [World.next, World.move]) h₁
    refine ⟨[.rewind e.party (u.state e.party), e], fun x hx => ?_, by simp [times, List.filterMap_cons],
      ⟨(h.twins _ hb).1, a, trivial⟩, b, by
        have : ¬ (Event.rewind e.party (u.state e.party)).Plain := id
        simp [plains, hp, this], by simp⟩
    rcases List.mem_cons.1 hx with rfl | hx
    · exact .inr ⟨_, hb, _, rfl⟩
    · exact .inl ((List.mem_singleton.1 hx) ▸ hp)
  · obtain ⟨a, b⟩ := core w (h.left _ hA hb) h
    exact ⟨[e], fun x hx => .inl ((List.mem_singleton.1 hx) ▸ hp), rfl, ⟨a, trivial⟩, b,
      by simp [plains, hp], by simp⟩

theorem times_cons (e : Event C) (es : List (Event C)) : times (e :: es) = times [e] ++ times es :=
  times_append [e] es

theorem times_one (x : Event C) {y z : ℕ} (hy : y ∈ times [x]) (hz : z ∈ times [x]) : y = z := by
  cases x <;> simp_all [times]

/-- Two runs side by side, in the order of the clock. -/
theorem merge {B : Finset P} : ∀ (n : ℕ) (A A' : Finset P) (a a' : List (Event C)) (u u' w : World C),
    a.length + a'.length = n → (∀ p ∈ A, p ∈ A' → p ∈ B) → Both B A A' u u' w → PlainOn A a → PlainOn A' a' →
    u.Runs a → u'.Runs a' → Forward a → Forward a' →
    ∃ es, Twinned B es ∧ w.Runs es ∧ Forward es ∧ (∀ t ∈ times es, t ∈ times a ∨ t ∈ times a') ∧
      Both B A A' (u.after a) (u'.after a') (w.after es) ∧ (plains es).Perm (a ++ a') ∧
      es.length ≤ 2 * (a.length + a'.length) := by
  intro n
  induction n with
  | zero =>
    intro A A' a a' u u' w hn _ h _ _ _ _ _ _
    obtain rfl : a = [] := List.eq_nil_of_length_eq_zero (by omega)
    obtain rfl : a' = [] := List.eq_nil_of_length_eq_zero (by omega)
    exact ⟨[], by simp [Twinned], trivial, by simp [Forward, times], by simp [times], h,
      by simp [plains], by simp⟩
  | succ n ih =>
    have take : ∀ (A A' : Finset P) (e : Event C) (a a' : List (Event C)) (u u' w : World C),
        a.length + a'.length = n → (∀ p ∈ A, p ∈ A' → p ∈ B) → Both B A A' u u' w → PlainOn A (e :: a) →
        PlainOn A' a' → u.Runs (e :: a) → u'.Runs a' → Forward (e :: a) → Forward a' →
        (∀ t ∈ times [e], ∀ t' ∈ times a', t ≤ t') →
        ∃ es, Twinned B es ∧ w.Runs es ∧ Forward es ∧ (∀ t ∈ times es, t ∈ times (e :: a) ∨ t ∈ times a') ∧
          Both B A A' (u.after (e :: a)) (u'.after a') (w.after es) ∧ (plains es).Perm (e :: a ++ a') ∧
          es.length ≤ 2 * ((e :: a).length + a'.length) := by
      intro A A' e a a' u u' w hn sep h p p' r r' f f' first
      obtain ⟨x, x1, x2, x3, x4, x5, x6⟩ := h.step sep e (p e (by simp)).1 (p e (by simp)).2 r.1
      rw [Forward, times_cons, List.pairwise_append] at f
      obtain ⟨y, y1, y2, y3, y4, y5, y6, y7⟩ := ih A A' a a' _ u' _ hn sep x4 (fun e' he => p e' (by simp [he])) p' r.2 r'
        f.2.1 f'
      refine ⟨x ++ y, fun e' he => (List.mem_append.1 he).elim (x1 e') (y1 e'), (runs_append _ _ _).2 ⟨x3, y2⟩, ?_,
        fun t ht => ?_, by rw [after_append]; exact y5, by rw [plains_append, x5]; exact y6.cons e,
        by simp only [List.length_append, List.length_cons]; omega⟩
      · rw [Forward, times_append, x2, List.pairwise_append]
        exact ⟨f.1, y3, fun t ht t' ht' => (y4 t' ht').elim (f.2.2 t ht t') (first t ht t')⟩
      · rw [times_append, x2, List.mem_append] at ht
        rw [times_cons, List.mem_append]
        rcases ht with ht | ht
        · exact .inl (.inl ht)
        · exact (y4 t ht).imp_left .inr
    intro A A' a a' u u' w hn sep h p p' r r' f f'
    have swap : ∀ e' b', a' = e' :: b' → (∀ t ∈ times [e'], ∀ t' ∈ times a, t ≤ t') →
        ∃ es, Twinned B es ∧ w.Runs es ∧ Forward es ∧ (∀ t ∈ times es, t ∈ times a ∨ t ∈ times a') ∧
          Both B A A' (u.after a) (u'.after a') (w.after es) ∧ (plains es).Perm (a ++ a') ∧
          es.length ≤ 2 * (a.length + a'.length) := by
      rintro e' b' rfl first
      obtain ⟨es, h1, h2, h3, h4, h5, h6, h7⟩ := take A' A e' b' a u' u w (by simp at hn; omega)
        (fun q hq hq' => sep q hq' hq) h.symm p' p r' r f' f first
      exact ⟨es, h1, h2, h3, fun t ht => (h4 t ht).symm, h5.symm, h6.trans List.perm_append_comm, by omega⟩
    rcases a with _ | ⟨e, a⟩
    · rcases a' with _ | ⟨e', b'⟩
      · simp at hn
      · exact swap e' b' rfl (by simp [times])
    · by_cases first : ∀ t ∈ times [e], ∀ t' ∈ times a', t ≤ t'
      · exact take A A' e a a' u u' w (by simp at hn; omega) sep h p p' r r' f f' first
      · push Not at first
        obtain ⟨t, ht, t', ht', lt⟩ := first
        rcases a' with _ | ⟨e', b'⟩
        · simp [times] at ht'
        · refine swap e' b' rfl fun s hs s' hs' => ?_
          rw [Forward, times_cons, List.pairwise_append] at f f'
          rw [times_cons, List.mem_append] at ht' hs'
          have h1 : s ≤ t' := ht'.elim (fun h => (times_one _ hs h).le) (f'.2.2 s hs t')
          have h2 : t ≤ s' := hs'.elim (fun h => (times_one _ ht h).le) (f.2.2 t ht s')
          omega

/-- Four groups: S restarts, Z is silent, U is cut off, and the rest is corrupt in the second world. -/
theorem groups [Fintype P] {f j : ℕ} (hN : Fintype.card P = 3 * f + 1) (hj : j ≤ f + 1) :
    ∃ S Z U : Finset P, Disjoint S Z ∧ Disjoint (S ∪ Z) U ∧ #S = j ∧ #S + #Z = f + 1 ∧ #U = f ∧
      #((S ∪ Z ∪ U)ᶜ) = f := by
  obtain ⟨X, -, hX⟩ := exists_subset_card_eq (s := (univ : Finset P)) (n := f + 1) (by simp; omega)
  obtain ⟨S, hS, cS⟩ := exists_subset_card_eq (s := X) (n := j) (by omega)
  obtain ⟨U, hU, cU⟩ := exists_subset_card_eq (s := Xᶜ) (n := f) (by rw [card_compl]; omega)
  have e : S ∪ X \ S = X := union_sdiff_of_subset hS
  have d : Disjoint X U := disjoint_left.2 fun a ha hu => by simpa [ha] using hU hu
  refine ⟨S, X \ S, U, disjoint_sdiff, e.symm ▸ d, cS, by rw [card_sdiff_of_subset hS]; omega, cU, ?_⟩
  rw [e, card_compl, card_union_of_disjoint d]; omega

theorem restoreRun_holds : RestoreRun := by
  intro P _ C w S Z U first down up second p1 r1 f1 p2 p3 r2 f2 late
  set B := (S ∪ Z ∪ U)ᶜ with hB
  have inB : ∀ p, p ∈ B ↔ p ∉ S ∧ p ∉ Z ∧ p ∉ U := by simp [hB]
  simp only [second] at r2 f2 ⊢
  rw [runs_append, runs_append] at r2
  simp only [after_append] at r2
  have t3 : times (S.toList.map (Event.restart (C := C))) = [] := times_map _ _ fun _ => id
  simp only [Forward, times_append, t3, List.append_nil, List.pairwise_append] at f2
  -- Both runs side by side, with two copies of each corrupt party.
  obtain ⟨side, m1, m2, m3, m4, m5, m6, m7⟩ := merge (B := B) _ Uᶜ (S ∪ Z)ᶜ first down w w w rfl
    (fun p hp hp' => (inB p).2 (by simp at hp hp'; exact ⟨hp'.1, hp'.2, hp⟩))
    ⟨fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ => ⟨Set.mem_insert _ _, Set.mem_insert _ _⟩,
      ⟨subset_rfl, subset_rfl⟩, Set.subset_union_left⟩
    p1 p2 r1 r2.1.1 f1 f2.1
  -- The corrupt parties go on with the copies that faced U.
  obtain ⟨a1, a2, a3⟩ := rewind_all B (w.after down).state (w.after side) fun p hp => (m5.twins p hp).2
  set rw := B.toList.map fun p => Event.rewind p ((w.after down).state p) with hrw
  have off : ∀ (A : Finset P) (ev : P → Event C), (∀ q, (ev q).party = q) → ∀ p ∉ A, ∀ e ∈ A.toList.map ev,
      p ≠ e.party := by
    intro A ev hev p hp e he
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 he
    rw [hev]; exact fun e => hp (e ▸ mem_toList.1 hq)
  -- The parties of S are restored from their disks of the start.
  obtain ⟨d1, d2, d3⟩ := restore_all S w.state ((w.after side).after rw) fun p _ =>
    copies_after _ rw (by simp [hrw]) (copies_after w side (m1.no_erase p) (Set.mem_insert _ _))
  set rs := S.toList.map fun p => Event.restore p (w.state p).2 with hrs
  obtain ⟨e2, e3⟩ := restart_all S (w.after down)
  have c2 : Covers Zᶜ ((w.after down).after (S.toList.map .restart)) (((w.after side).after rw).after rs) := by
    refine ⟨fun p hp => ?_, by rw [e3, d3, a3]; exact m5.sent.2⟩
    by_cases hs : p ∈ S
    · rw [e2 p hs, d2 p hs, state_after w down (absent p2 (by simp [hs]))]
    · rw [state_after _ _ (off S _ (fun _ => rfl) p hs), state_after _ rs (off S _ (fun _ => rfl) p hs)]
      by_cases hb : p ∈ B
      · exact (a2 p hb).symm
      · rw [state_after _ rw (off B _ (fun _ => rfl) p hb), m5.right p (by simpa [hs] using hp) hb]
  obtain ⟨g1, g2⟩ := covers_plain c2 p3 r2.2
  have g3 := covers_only c2 p3 r2.2
  refine ⟨side ++ rw ++ rs ++ up, by simp only [runs_append, after_append]; exact ⟨⟨⟨m2, a1⟩, d1⟩, g1⟩, ?_, ?_, ?_, ?_, ?_⟩
  · have t1 : times rw = [] := times_map _ _ fun _ => id
    have t2 : times rs = [] := times_map _ _ fun _ => id
    simp only [Forward, times_append, t1, t2, List.append_nil, List.pairwise_append]
    exact ⟨m3, f2.2.1, fun a ha b hb => (m4 a ha).elim (fun h => late a h b hb) fun h => f2.2.2 a h b hb⟩
  · intro e he
    simp only [List.mem_append] at he
    rcases he with ((he | he) | he) | he
    · exact (m1 e he).imp_right .inl
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 he
      exact .inr (.inl ⟨q, mem_toList.1 hq, _, rfl⟩)
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 he
      exact .inr (.inr ⟨q, mem_toList.1 hq, _, rfl⟩)
    · exact .inl (p3 e he).1
  · have t1 : plains rw = [] := plains_map _ _ fun _ => id
    have t2 : plains rs = [] := plains_map _ _ fun _ => id
    simp only [plains_append, t1, t2, List.append_nil, plains_self p3]
    exact m6.append_right up
  · have := card_le_univ B
    simp only [hrw, hrs, List.length_append, List.length_map, length_toList]
    omega
  · simp only [after_append]
    refine subset_antisymm (g3.trans (Set.union_subset ?_ Set.subset_union_right)) (Set.union_subset ?_ g2.2)
    · rw [d3, a3]
      exact m5.only.trans (Set.union_subset_union_right _ ((sent_after _ _).trans (sent_after _ _)))
    · exact m5.sent.1.trans ((sent_after _ _).trans ((sent_after _ _).trans (sent_after _ _)))

theorem restore_holds : Restore := by
  intro P _ C L w f j r hN hj live1 live2 safe
  obtain ⟨S, Z, U, dSZ, -, cS, cSZ, cU, cB⟩ := groups hN hj
  obtain ⟨first, h, x, p1, r1, f1, ⟨m, hm, hs⟩, hx⟩ := live1 U cU
  obtain ⟨down, up, y, p2, p3, r2, f2, late, ⟨m', hm', hs'⟩, hy⟩ := live2 S Z dSZ cS cSZ h (times first).sum
  obtain ⟨es, e1, e2, e3, -, -, e4⟩ := restoreRun_holds P C w S Z U first down up p1 r1 f1 p2 p3 r2 f2
    fun a ha b hb => (List.single_le_sum (by simp) a ha).trans (late b hb)
  exact hy (safe _ S es cB cS e1 e2 e3 h x y ⟨m, e4 ▸ .inl hm, hs⟩ ⟨m', e4 ▸ .inr hm', hs'⟩ ▸ hx)

end Consensus.Bounds
