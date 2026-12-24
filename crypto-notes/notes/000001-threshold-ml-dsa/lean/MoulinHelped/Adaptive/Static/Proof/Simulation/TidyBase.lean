-- Counterpart under static corruption: `MoulinHelped.Proof.Simulation.TidyBase`.
import MoulinHelped.Adaptive.Static.Proof.Simulation.Moves
import MoulinHelped.Adaptive.Static.Proof.Simulation.ShapeTidy
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
namespace MoulinHelped.Adaptive
open Classical Finset Function Shared.Games Moulin.Proof
variable {G : Setup} {g : Oracles} {s s' : State G} {cs : List (Crowd G)} {C : Crowd G} {i : Party G} {d : Transcript G}
  {a a' b : OnlineRun G} {c : ℕ}

theorem State.Tagged.mono (h : s.Tagged i d) (e : s.tags ⊆ s'.tags) : s'.Tagged i d := h.imp fun _ h => ⟨e h.1, h.2⟩
theorem State.Reached.mono (h : s.Reached C i d) (e : s.tags ⊆ s'.tags) : s'.Reached C i d :=
  ⟨h.under, h.seat, h.tries, fun n hn j hj => (h.vouched n hn j hj).mono e, h.rows, h.long⟩
structure RunAfter (cs : List (Crowd G)) (a a' : OnlineRun G) : Prop where
  seat : a'.party = a.party
  own : a'.own.1 = a.own.1
  pre : a.transcript.Pre a'.transcript
  wave : ∀ C ∈ cs[a.own.1]?, C.Wave a'.transcript → C.Wave a.transcript
  ready : (∃ p, a.result = some (some p)) → ∃ p, a'.result = some (some p)
theorem RunAfter.refl (a : OnlineRun G) : RunAfter cs a a := ⟨rfl, rfl, .refl _, fun _ _ => id, id⟩
theorem RunAfter.had (h : RunAfter cs a a') (hC : cs[a.own.1]? = some C) (had : C.Had a d) : C.Had a' d :=
  ⟨(had.pre.trans h.pre).1, (had.pre.trans h.pre).2, fun w => had.2.2 (h.wave C hC w)⟩
theorem RunAfter.ts (h : RunAfter cs a a') (hC : cs[a.own.1]? = some C) (w : C.Wave a'.transcript) : C.ts a'.transcript = C.ts a.transcript :=
  (Crowd.ts_pre h.pre (h.wave C hC w).2).symm
theorem RunAfter.spends (h : RunAfter cs a a') : MoulinHelped.Adaptive.spends cs a' = MoulinHelped.Adaptive.spends cs a := by
  unfold MoulinHelped.Adaptive.spends; rw [h.own, h.seat]
  cases hC : cs[a.own.1]? with
  | none => rfl
  | some C =>
    simp only [Option.elim]
    by_cases w : C.Wave a'.transcript
    · simp only [w, h.wave C hC w, h.ts hC w]
    · simp only [w, show ¬ C.Wave a.transcript from fun w' => w (w'.of_pre h.pre), and_false, if_false]
theorem RunAfter.apart {b' : OnlineRun G} (h : RunAfter cs a a') (h' : RunAfter cs b b') (r : Apart cs a b) : Apart cs a' b' := by
  intro e e' C hC
  rw [h.seat, h'.seat] at e; rw [h.own, h'.own] at e'; rw [h.own] at hC
  have := r e e' C hC
  exact ⟨this.1.imp (·.of_pre h.pre) (·.of_pre h'.pre), fun p q => by
    rw [h.ts hC p, h'.ts (e' ▸ hC) q]; exact this.2 (h.wave C hC p) (h'.wave C (e' ▸ hC) q)⟩
theorem State.Fine.mono (F : s.Fine g C a) (tags : s.tags ⊆ s'.tags) (waves : s.sessions ⊆ s'.sessions)
    (old : ∀ b ∈ s.runs, ∃ b' ∈ s'.runs, RunAfter cs b b')
    (new : ∀ p, a.result = some (some p) → ∀ b ∈ s'.runs, b.party = a.party → b.own.1 = a.own.1 → C.Wave b.transcript →
      ∀ τ ∈ C.ts b.transcript, p.image τ = none) : s'.Fine g C a where
  under := F.under
  own := F.own
  wait k hk := let ⟨re, f, h1, h2, h3⟩ := F.wait k hk; ⟨re.mono tags, f, h1, h2, fun h => (h3 h).mono tags⟩
  kept p hp := let ⟨re, h1, h2, S, key, K, h3, h4, h5, h6, h7, _⟩ := F.kept p hp
    ⟨re.mono tags, h1, h2, S, key, K, h3, h4, h5, h6, h7, new p hp⟩
  spent S key K h w := waves (F.spent S key K h w)
  born w := let ⟨b, hb, e, e', r⟩ := F.born w; let ⟨b', hb', l⟩ := old b hb
    ⟨b', hb', l.seat.trans e, l.own ▸ e', l.ready r⟩
theorem State.Fine.new (F : s.Fine g C a) : ∀ p, a.result = some (some p) → ∀ b ∈ s.runs, b.party = a.party → b.own.1 = a.own.1 →
    C.Wave b.transcript → ∀ τ ∈ C.ts b.transcript, p.image τ = none := fun p hp =>
  let ⟨_, _, _, _, _, _, _, _, _, _, _, h⟩ := F.kept p hp; h

namespace State.Tidy
variable (T : s.Tidy g cs)
include T
theorem grow (tags : s.tags ⊆ s'.tags) (recs : s.stored ⊆ s'.stored) (old : ∀ b ∈ s.runs, ∃ b' ∈ s'.runs, RunAfter cs b b')
    (runs : ∀ a ∈ s'.runs, ∃ C ∈ cs[a.own.1]?, s'.Fine g C a) (apart : s'.runs.Pairwise (Apart cs))
    (met : (s'.runs.map (spends cs)).sum ≤ s'.attemptsSpent ∧ s'.attemptsSpent ≤ G.maxAttempts)
    (tags' : ∀ τ ∈ s'.tags, τ ∈ s.tags ∨ ∃ a ∈ s'.runs, ∃ C ∈ cs[a.own.1]?, a.party = τ.1 ∧ C.Had a τ.2.1 ∧
      s'.Reached C τ.1 τ.2.1 ∧ (∃ f k, (C.flow g τ.1 τ.2.1).head g = .send f k ∧ τ.1 ∈ f.echo ∧ τ.2.2 = (f.body (C.E τ.1)).entry) ∧
      ∀ key share, .store key share ∈ (C.flow g τ.1 τ.2.1).asks g → (τ.1, key, share (C.E τ.1)) ∈ s'.stored)
    (recs' : ∀ x ∈ s'.stored, x ∈ s.stored ∨ ∃ a ∈ s'.runs, ∃ C ∈ cs[a.own.1]?, ∃ d share, a.party = x.1 ∧ C.Had a d ∧
      s'.Reached C x.1 d ∧ .store x.2.1 share ∈ (C.flow g x.1 d).asks g ∧ x.2.2 = share (C.E x.1))
    (reports' : ∀ x ∈ s'.reports, x ∈ s.reports ∨
      ∃ C ∈ cs, ∃ d, s'.Reached C x.1 d ∧ .report x.2 ∈ (C.flow g x.1 d).asks g) : s'.Tidy g cs where
  crowds := T.crowds
  runs := runs
  apart := apart
  met := met
  tags τ hτ := (tags' τ hτ).elim (fun h => by
    obtain ⟨a, ha, C, hC, e, had, re, h1, h2⟩ := T.tags τ h
    obtain ⟨a', ha', l⟩ := old a ha
    exact ⟨a', ha', C, l.own ▸ hC, l.seat.trans e, l.had hC had, re.mono tags, h1, fun k sh h => recs (h2 k sh h)⟩) id
  recs x hx := (recs' x hx).elim (fun h => by
    obtain ⟨a, ha, C, hC, d, sh, e, had, re, h1⟩ := T.recs x h
    obtain ⟨a', ha', l⟩ := old a ha
    exact ⟨a', ha', C, l.own ▸ hC, d, sh, l.seat.trans e, l.had hC had, re.mono tags, h1⟩) id
  reports x hx := (reports' x hx).elim (fun h => by
    obtain ⟨C, hC, d, re, h1⟩ := T.reports x h
    exact ⟨C, hC, d, re.mono tags, h1⟩) id
theorem same_runs (e : s'.runs = s.runs) (tags : s.tags ⊆ s'.tags) (waves : s.sessions ⊆ s'.sessions) :
    ∀ a ∈ s'.runs, ∃ C ∈ cs[a.own.1]?, s'.Fine g C a := fun a ha => by
  obtain ⟨C, hC, F⟩ := T.runs a (e ▸ ha)
  exact ⟨C, hC, F.mono (cs := cs) tags waves (fun b hb => ⟨b, e ▸ hb, .refl b⟩) (e ▸ F.new)⟩
theorem did (ha : a ∈ s.runs) (hC : cs[a.own.1]? = some C) (re : s.Reached C a.party a.transcript) {x : Ask}
    (hx : x ∈ (C.flow g a.party a.transcript).asks g) : (s.did g a x).Tidy g cs := by
  have old : ∀ b ∈ s.runs, ∃ b' ∈ s.runs, RunAfter cs b b' := fun b hb => ⟨b, hb, .refl b⟩
  have had : C.Had a a.transcript := ⟨le_rfl, (Transcript.Pre.refl _).2, id⟩
  cases x with
  | spend key A m =>
    exact T.grow (fun _ => id) (fun _ => id) old (T.same_runs rfl (fun _ => id) (List.subset_cons_self ..)) T.apart T.met
      (fun _ => .inl) (fun _ => .inl) fun _ => .inl
  | store key share =>
    refine T.grow (fun _ => id) (List.subset_cons_self ..) old (T.same_runs rfl (fun _ => id) fun _ => id) T.apart T.met
      (fun _ => .inl) (fun x h => (List.mem_cons.1 h).symm.imp_right ?_) fun _ => .inl
    rintro rfl
    exact ⟨a, ha, C, hC, a.transcript, share, rfl, had, re.mono fun _ => id, hx,
      Crowd.store_congr hx (T.fine (T.at_no hC) ha (T.no_eq hC).symm).alike⟩
  | report key =>
    refine T.grow (fun _ => id) (fun _ => id) old (T.same_runs rfl (fun _ => id) fun _ => id) T.apart T.met
      (fun _ => .inl) (fun _ => .inl) fun x h => (List.mem_cons.1 h).symm.imp_right ?_
    rintro rfl
    exact ⟨C, List.mem_of_getElem? hC, a.transcript, re.mono fun _ => id, hx⟩
  | _ => exact T
theorem tagged (ha : a ∈ s.runs) (hC : cs[a.own.1]? = some C) (re : s.Reached C a.party a.transcript) {f k}
    (hd : (C.flow g a.party a.transcript).head g = .send f k) (he : a.party ∈ f.echo)
    (st : ∀ key share, .store key share ∈ (C.flow g a.party a.transcript).asks g → (a.party, key, share (C.E a.party)) ∈ s.stored) :
    State.Tidy g { s with tags := (a.party, a.transcript, (f.body a.own.2).entry) :: s.tags } cs := by
  refine T.grow (List.subset_cons_self ..) (fun _ => id) (fun b hb => ⟨b, hb, .refl b⟩)
    (T.same_runs rfl (List.subset_cons_self ..) fun _ => id) T.apart T.met
    (fun x h => (List.mem_cons.1 h).symm.imp_right ?_) (fun _ => .inl) fun _ => .inl
  rintro rfl
  exact ⟨a, ha, C, hC, rfl, ⟨le_rfl, (Transcript.Pre.refl _).2, id⟩, re.mono (List.subset_cons_self ..),
    ⟨f, k, hd, he, by rw [Crowd.sent_of_head hd, Crowd.entry_congr (T.fine (T.at_no hC) ha (T.no_eq hC).symm).alike]⟩, st⟩
theorem same (runs : s'.runs = s.runs) (tags : s'.tags = s.tags) (recs : s'.stored = s.stored) (reports : s'.reports = s.reports)
    (met : s'.attemptsSpent = s.attemptsSpent) (waves : s.sessions ⊆ s'.sessions) : s'.Tidy g cs :=
  T.grow (tags ▸ fun _ => id) (recs ▸ fun _ => id) (fun b hb => ⟨b, runs ▸ hb, .refl b⟩) (T.same_runs runs (tags ▸ fun _ => id) waves)
    (runs ▸ T.apart) (runs ▸ met ▸ T.met) (fun _ h => .inl (tags ▸ h)) (fun _ h => .inl (recs ▸ h)) fun _ h => .inl (reports ▸ h)
omit T in
theorem later_set (h : s.runs[c]? = some a) (l : RunAfter cs a a') : List.Forall₂ (RunAfter cs) s.runs (s.runs.set c a') := by
  refine List.forall₂_of_length_eq_of_get List.length_set.symm fun n h1 h2 => ?_
  simp only [List.get_eq_getElem, List.getElem_set]
  split_ifs with e
  · subst e; rw [(List.getElem?_eq_some_iff.1 h).2]; exact l
  · exact .refl _
theorem put (h : s.runs[c]? = some a) (l : RunAfter cs a a') (hC : cs[a.own.1]? = some C) (F : (s.put c a').Fine g C a') :
    (s.put c a').Tidy g cs := by
  have f2 := later_set h l
  have old : ∀ b ∈ s.runs, ∃ b' ∈ (s.put c a').runs, RunAfter cs b b' := fun b hb => by
    obtain ⟨n, hn, rfl⟩ := List.getElem_of_mem hb
    exact ⟨_, List.getElem_mem (f2.length_eq ▸ hn), f2.get hn _⟩
  refine T.grow (fun _ => id) (fun _ => id) old (fun b hb => ?_) ?_ ?_ (fun _ => .inl) (fun _ => .inl) fun _ => .inl
  · rcases List.mem_or_eq_of_mem_set hb with hb | rfl
    · obtain ⟨C', hC', F'⟩ := T.runs b hb
      refine ⟨C', hC', F'.mono (fun _ => id) (fun _ => id) old fun p hp x hx e e' w => ?_⟩
      rcases List.mem_or_eq_of_mem_set hx with hx | rfl
      · exact F'.new p hp x hx e e' w
      · rw [l.own] at e'
        rw [l.ts (e' ▸ hC') w]
        exact F'.new p hp a (List.mem_of_getElem? h) (l.seat ▸ e) e' (l.wave _ (e' ▸ hC') w)
    · exact ⟨C, l.own ▸ hC, F⟩
  · exact List.pairwise_iff_getElem.2 fun n m hn hm lt => (f2.get (f2.length_eq ▸ hn) hn).apart (f2.get (f2.length_eq ▸ hm) hm)
      (List.pairwise_iff_getElem.1 T.apart n m _ _ lt)
  · have : (s.runs.set c a').map (spends cs) = s.runs.map (spends cs) := List.ext_getElem (by simp) fun n h1 h2 => by
      simp only [List.getElem_map]
      exact (f2.get (by simpa using h2) (by simpa using h1)).spends
    exact ⟨this.symm ▸ T.met.1, T.met.2⟩
theorem add {n : ℕ} (hC : cs[b.own.1]? = some C) (F : State.Fine g { s.add b with attemptsSpent := n } C b)
    (apart : ∀ a ∈ s.runs, Apart cs a b) (met : s.attemptsSpent + spends cs b ≤ n ∧ n ≤ G.maxAttempts)
    (ready : ∀ a ∈ s.runs, ∀ p, a.result = some (some p) → b.party = a.party → b.own.1 = a.own.1 → C.Wave b.transcript →
      ∀ τ ∈ C.ts b.transcript, p.image τ = none) : State.Tidy g { s.add b with attemptsSpent := n } cs := by
  have old : ∀ a ∈ s.runs, ∃ a' ∈ s.runs ++ [b], RunAfter cs a a' := fun a ha => ⟨a, List.mem_append_left _ ha, .refl a⟩
  refine T.grow (fun _ => id) (fun _ => id) old (fun a ha => ?_) ?_ ⟨?_, met.2⟩ (fun _ => .inl) (fun _ => .inl) fun _ => .inl
  · rcases List.mem_append.1 ha with ha' | ha'
    · obtain ⟨C', hC', F'⟩ := T.runs a ha'
      refine ⟨C', hC', F'.mono (fun _ => id) (fun _ => id) old fun p hp x hx e e' w => ?_⟩
      rcases List.mem_append.1 hx with hx | hx
      · exact F'.new p hp x hx e e' w
      · obtain rfl := List.mem_singleton.1 hx
        obtain rfl : C = C' := Option.some.inj (hC.symm.trans (e' ▸ hC'))
        exact ready a ha' p hp e e' w
    · obtain rfl := List.mem_singleton.1 ha'; exact ⟨C, hC, F⟩
  · exact List.pairwise_append.2 ⟨T.apart, List.pairwise_singleton .., fun a ha _ h => List.mem_singleton.1 h ▸ apart a ha⟩
  · have := T.met.1
    show ((s.runs ++ [b]).map (spends cs)).sum ≤ n
    simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega
end State.Tidy
end MoulinHelped.Adaptive
