-- Counterpart under static corruption: `MoulinMajority.Proof.Simulation.ShapeTidy`.
import MoulinMajority.Adaptive.Static.Proof.AlgSeats
import MoulinMajority.Adaptive.Static.Proof.Simulation.ShapeSent
noncomputable section
variable [MoulinMajority.Adaptive.Bad]
namespace MoulinMajority.Adaptive
open Classical Finset Function Shared.Games Moulin.Proof
variable {G : Setup} {g : Oracles} {s : State G} {cs : List (Crowd G)} {C C' : Crowd G} {d d' : Transcript G} {j j' : Party G}
  {a b : OnlineRun G} {n m τ : ℕ}

theorem Crowd.not_wave (h : ¬ C.t matches .batch ..) : ¬ C.Wave d := fun w => h w.1
theorem Crowd.echo_batch (h : C.t matches .batch ..) (h2 : n ≠ 2) (h7 : n ≤ 7) : C.echo n = C.t.parties := by
  unfold Crowd.echo; generalize C.t = t at h; cases t <;> simp_all
theorem exists_lead {t : Task G} (hG : G.Ok) (ht : t.Ok) : ∃ h ∈ t.parties \ G.corrupt, t.IsLeader h := by
  obtain ⟨h, e⟩ := min_of_nonempty (honest_nonempty hG ht)
  exact ⟨h, mem_of_min e, e⟩
def Apart (cs : List (Crowd G)) (a b : OnlineRun G) : Prop := a.party = b.party → a.own.1 = b.own.1 → ∀ C ∈ cs[a.own.1]?,
  (C.Wave a.transcript ∨ C.Wave b.transcript) ∧ (C.Wave a.transcript → C.Wave b.transcript → (C.ts a.transcript).Disjoint (C.ts b.transcript))
theorem Apart.symm (r : Apart cs a b) : Apart cs b a := fun e e' C h =>
  have := r e.symm e'.symm C (e' ▸ h)
  ⟨this.1.symm, fun p q => (this.2 q p).symm⟩
namespace State.Tidy
variable (T : s.Tidy g cs)
include T
theorem no_eq (h : cs[n]? = some C) : C.no = n := (T.crowds.2 n C h).1
theorem at_no (h : cs[n]? = some C) : cs[C.no]? = some C := by rw [T.no_eq h, h]
theorem ok (h : cs[n]? = some C) : C.t.Ok := (T.crowds.2 n C h).2.1
theorem crowd_eq (h : cs[n]? = some C) (h' : cs[m]? = some C') (u : C.Under d) (u' : C'.Under d) : n = m ∧ C = C' := by
  have e : n = m := (List.getElem?_inj (by rw [List.length_map]; exact (List.getElem?_eq_some_iff.1 h).1) T.crowds.1).1 (by
    rw [List.getElem?_map, List.getElem?_map, h, h', Option.map_some, Option.map_some,
      ← u.rid (T.crowds.2 n C h).2.2.1, ← u'.rid (T.crowds.2 m C' h').2.2.1])
  subst e; exact ⟨rfl, Option.some.inj (h.symm.trans h')⟩
theorem fine (hC : cs[C.no]? = some C) (ha : a ∈ s.runs) (e : a.own.1 = C.no) : s.Fine g C a := by
  obtain ⟨C', h, F⟩ := T.runs a ha
  rw [e, hC] at h; cases h; exact F
theorem tag (hC : cs[C.no]? = some C) {x : Tag G} (hx : x ∈ s.tags) (u : C.Under x.2.1) :
    ∃ b ∈ s.runs, b.own.1 = C.no ∧ b.party = x.1 ∧ C.Had b x.2.1 ∧ s.Reached C x.1 x.2.1 ∧
      (∃ f k, (C.flow g x.1 x.2.1).head g = .send f k ∧ x.1 ∈ f.echo ∧ x.2.2 = (f.body (C.E x.1)).entry) ∧
      ∀ key share, .store key share ∈ (C.flow g x.1 x.2.1).asks g → (x.1, key, share (C.E x.1)) ∈ s.stored := by
  obtain ⟨b, hb, C', h, e, had, re, rest⟩ := T.tags x hx
  obtain ⟨e', rfl⟩ := T.crowd_eq h hC re.under u
  exact ⟨b, hb, e', e, had, re, rest⟩
theorem has_run (hC : cs[C.no]? = some C) (h : s.Tagged j d) (u : C.Under d) :
    ∃ b ∈ s.runs, b.party = j ∧ b.own.1 = C.no ∧ C.Had b d := by
  obtain ⟨x, hx, rfl, rfl⟩ := h
  obtain ⟨b, hb, e, e', had, -⟩ := T.tag hC hx u
  exact ⟨b, hb, e', e, had⟩
theorem run_eq (hC : cs[C.no]? = some C) (ha : a ∈ s.runs) (hb : b ∈ s.runs) (e : a.party = b.party) (na : a.own.1 = C.no)
    (nb : b.own.1 = C.no) (h : ¬ C.Wave a.transcript ∧ ¬ C.Wave b.transcript ∨ C.Wave a.transcript ∧ C.Wave b.transcript ∧ ∃ τ ∈ C.ts a.transcript, τ ∈ C.ts b.transcript) :
    a = b := by
  by_contra ne
  have := @List.Pairwise.forall _ _ _ ⟨fun _ _ => Apart.symm⟩ T.apart _ ha _ hb ne e (na.trans nb.symm) C (na ▸ hC)
  rcases h with h | ⟨p, q, τ, h, h'⟩
  · exact this.1.elim h.1 h.2
  · exact this.2 p q h h'
theorem behind (hC : cs[C.no]? = some C) (hb : b ∈ s.runs) (nb : b.own.1 = C.no) (w : C.Wave b.transcript) (t : s.Tagged b.party d')
    (u : C.Under d') (w' : C.Wave d') (h : τ ∈ C.ts b.transcript) (h' : τ ∈ C.ts d') : d'.Pre b.transcript := by
  obtain ⟨a, ha, e, na, had⟩ := T.has_run hC t u
  obtain rfl := T.run_eq hC ha hb e na nb (.inr ⟨w'.of_pre had.pre, w, τ, Crowd.ts_pre had.pre w'.2 ▸ h', h⟩)
  exact had.pre
theorem wave_run (hC : cs[C.no]? = some C) (hb : C.t matches .batch ..) (re : s.Reached C j d) (h4 : 4 ≤ C.at d)
    (hj : j' ∈ C.t.parties \ G.corrupt) : s.Tagged j' (d.upto (C.len + 3)) ∧ ∃ b ∈ s.runs, b.party = j' ∧ b.own.1 = C.no ∧
      (d.upto (C.len + 3)).Pre b.transcript ∧ C.Wave b.transcript ∧ C.rep b.transcript 3 = C.rep d 3 := by
  have t := re.vouched 3 (by omega) j' (by rw [Crowd.echo_batch hb (by omega) (by omega)]; exact hj)
  obtain ⟨b, hb', e, nb, had⟩ := T.has_run hC t (re.under.upto 3)
  have h3 : C.at (d.upto (C.len + 3)) = 3 := Crowd.at_upto (by omega)
  exact ⟨t, b, hb', e, nb, had.pre, Crowd.Wave.of_pre ⟨hb, h3.ge⟩ had.pre, by
    rw [← Crowd.rep_pre had.pre h3.ge (by omega), Crowd.rep_pre (d.pre_upto _) h3.ge (by omega)]⟩
theorem same_first (hG : G.Ok) (hC : cs[C.no]? = some C) (hb : C.t matches .batch ..) (re : s.Reached C j d)
    (re' : s.Reached C j' d') (h4 : 4 ≤ C.at d) (h4' : 4 ≤ C.at d') (h : τ ∈ C.ts d) (h' : τ ∈ C.ts d') :
    d.upto (C.len + 3) = d'.upto (C.len + 3) := by
  obtain ⟨i, hi⟩ := honest_nonempty hG (T.ok hC)
  obtain ⟨-, a, ha, e, na, p, w, r⟩ := T.wave_run hC hb re h4 hi
  obtain ⟨-, b, hb', e', nb, p', w', r'⟩ := T.wave_run hC hb re' h4' hi
  obtain rfl := T.run_eq hC ha hb' (e.trans e'.symm) na nb
    (.inr ⟨w, w', τ, Crowd.ts_congr r ▸ h, Crowd.ts_congr r' ▸ h'⟩)
  refine p.eq p' ?_
  rw [(re.under.upto 3).length, (re'.under.upto 3).length, Crowd.at_upto (by omega), Crowd.at_upto (by omega)]
theorem same_wave (hG : G.Ok) (hC : cs[C.no]? = some C) (hb : C.t matches .batch ..) (re : s.Reached C j d)
    (re' : s.Reached C j' d') (h4 : 4 ≤ C.at d) (h4' : 4 ≤ C.at d') (h : τ ∈ C.ts d) (h' : τ ∈ C.ts d') :
    C.rep d 3 = C.rep d' 3 := by
  rw [← Crowd.rep_pre (d.pre_upto (C.len + 3)) (Crowd.at_upto (by omega)).ge (by omega),
    ← Crowd.rep_pre (d'.pre_upto (C.len + 3)) (Crowd.at_upto (by omega)).ge (by omega),
    T.same_first hG hC hb re re' h4 h4' h h']
theorem spent_card (hG : G.Ok) (O : Finset (ℕ × ℕ)) (h : ∀ x ∈ O, ∃ C ∈ cs[x.1]?, C.t matches .batch .. ∧
    ∃ j d, s.Reached C j d ∧ C.at d = 4 ∧ x.2 ∈ C.ts d) : #O ≤ G.maxAttempts := by
  let F (b : OnlineRun G) : List (ℕ × ℕ) :=
    cs[b.own.1]?.elim [] fun C => if C.t.IsLeader b.party ∧ C.Wave b.transcript then (C.ts b.transcript).map (b.own.1, ·) else []
  have len : (s.runs.flatMap F).length = (s.runs.map (spends cs)).sum := by
    rw [List.length_flatMap]; congr 2; funext b
    simp only [F, spends]; cases cs[b.own.1]? with
    | none => rfl
    | some C => simp only [Option.elim]; split_ifs <;> simp
  refine (card_le_card fun x hx => ?_).trans ((List.toFinset_card_le _).trans (len.trans_le (T.met.1.trans T.met.2)))
  obtain ⟨C, hC, hb, j, d, re, h4, hτ⟩ := h x hx
  obtain ⟨i, hi, lead⟩ := exists_lead hG (T.ok hC)
  obtain ⟨-, b, hb', e, nb, -, w, r⟩ := T.wave_run (T.at_no hC) hb re h4.ge hi
  refine List.mem_toFinset.2 (List.mem_flatMap.2 ⟨b, hb', ?_⟩)
  simp only [F, nb, T.at_no hC, Option.elim, if_pos (And.intro (e ▸ lead) w), List.mem_map]
  exact ⟨x.2, Crowd.ts_congr r ▸ hτ, by rw [T.no_eq hC]⟩
theorem stored {x : Party G × KeyInfo × Vals} (hx : x ∈ s.stored) : ∃ C, cs[x.2.1.runNo]? = some C ∧ C.no = x.2.1.runNo ∧
    ¬ C.t matches .batch .. ∧ ∃ a ∈ s.runs, ∃ d share, a.party = x.1 ∧ a.own.1 = C.no ∧ C.Had a d ∧ s.Reached C x.1 d ∧
      .store x.2.1 share ∈ (C.flow g x.1 d).asks g ∧ x.2.2 = share (C.E x.1) := by
  obtain ⟨a, ha, C, hC, d, share, e, had, re, st, v⟩ := T.recs x hx
  refine ⟨C, Crowd.store_no st ▸ T.at_no hC, (Crowd.store_no st).symm, ?_, a, ha, d, share, e, (T.no_eq hC).symm, had, re, st, v⟩
  rcases Crowd.store_mem st with ⟨_, h, _⟩ | ⟨_, _, _, h, _⟩ <;> simp [h]
theorem share_eq {key : KeyInfo} {x y : Vals} (hx : (j, key, x) ∈ s.stored) (hy : (j, key, y) ∈ s.stored) : x = y := by
  obtain ⟨C, hC, n, nb, a, ha, d, sh, e, na, had, re, st, v⟩ := T.stored hx
  obtain ⟨C', hC', -, -, b, hb, d', sh', e', na', had', re', st', v'⟩ := T.stored hy
  obtain rfl : C = C' := Option.some.inj (hC.symm.trans hC')
  obtain rfl := T.run_eq (T.at_no hC) ha hb (e.trans e'.symm) na na' (.inl ⟨Crowd.not_wave nb, Crowd.not_wave nb⟩)
  obtain rfl : d = d' := had.pre.eq had'.pre (by
    rw [re.under.length, re'.under.length]
    rcases Crowd.store_mem st with ⟨_, h, h1, _⟩ | ⟨_, _, _, h, h1, _⟩ <;>
      rcases Crowd.store_mem st' with ⟨_, h', h2, _⟩ | ⟨_, _, _, h', h2, _⟩ <;> simp_all)
  have := (Crowd.store_head st).1.symm.trans (Crowd.store_head st').1
  simp only [List.cons.injEq, Ask.store.injEq] at this
  exact v.trans (this.1.2 ▸ v'.symm)
theorem lt_of_stored {x : Party G × KeyInfo × Vals} (hx : x ∈ s.stored) : x.2.1.runNo < cs.length := by
  obtain ⟨C, hC, -⟩ := T.stored hx; exact (List.getElem?_eq_some_iff.1 hC).1
end State.Tidy
end MoulinMajority.Adaptive
