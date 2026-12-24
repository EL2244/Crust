import Refine.SeedEngineFirm.Proof.Safe.Prepare
/-! # Firm parties: send finds what it reads, and keeps the invariant -/
noncomputable section
namespace Refine.SeedEngineFirm.Proof.Safe
open Aeneas Aeneas.Std Rust seed_engine Classical Function
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Proof Refine.SeedEngine.Batch.Proof.Safe
open seed_engine.program hiding Ring Unit
open Common (Bytes)
variable {P : Plan} {x : Member} {aes : Cipher} {k : keys.Keys}

/-! ## The vectors -/
theorem star_wires {ring c a b} (h : StarOk P ring c a b) : ∀ w ∈ [a, b], (node P w).ring = ring := by
  obtain ⟨p, s, ⟨-, -, x⟩ | ⟨-, -, -, x⟩⟩ := h <;> simp [s.2.1, x.2.1]
theorem kept_star (h : FirmOk P) {p} (hp : p < P.steps.val.length) (u) :
    ∀ a ∈ keptStar u (step P p), StarAt P (step P p).round.val u a := by
  unfold keptStar
  split
  swap
  · simp
  rename_i n a r e
  obtain ⟨f, hf, e⟩ := Option.bind_eq_some_iff.1 e
  have ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, S, _⟩ := h.steps p hp
  have ok := (S _ hf).1.1 a e
  simp only [List.mem_singleton, forall_eq]
  refine ⟨n, _, r ▸ ok, fun w hw => ?_, by rw [r]⟩
  obtain ⟨a1, a2, a3⟩ := free_form h hp hf (w := w)
    (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (by simpa [starWires, e] using hw))))
  exact ⟨a1, a3 (by simp [e]), ⟨n, (star_wires ok w hw).trans r⟩, a2⟩
theorem stars_le (u) (l : List ℕ) : (l.flatMap fun p => keptStar u (step P p)).length ≤ l.length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have : (keptStar u (step P a)).length ≤ 1 := by unfold keptStar; split <;> simp
    rw [List.flatMap_cons, List.length_append, List.length_cons]; omega
theorem word_small {j : ℕ} (h : j < 32) : (Build.word j).val = j := by
  have : j < 2 ^ System.Platform.numBits := by rcases System.Platform.numBits_eq with e | e <;> rw [e] <;> omega
  exact Nat.mod_eq_of_lt this
/-- The note of bits that a party sends is the note of its lock. -/
theorem own_lock (C : Core x.toParty) {p} (hp : p < x.plan.steps.val.length) (se : Sends (step x.plan p) x.me) (l : IsLock (step x.plan p)) :
    x.plan.run = false ∧ (step x.plan p).round.val = 1 ∧ p = (locks x.plan)[(listed (preparers x.plan)).idxOf x.me]! := by
  obtain ⟨r, j, e⟩ := l
  have b : x.plan.run = false := by
    by_contra n
    have := ((online_of C.1 (by simpa using n)).places p hp).1.1
    simp [e] at this
  have B := batch_of C.1 b
  obtain ⟨n, all⟩ := List.forall₂_iff_get.1 B.locks.1
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (B.locks.2 p hp j e r)
  obtain ⟨⟨-, q, -⟩, ro⟩ := all i hi (n ▸ hi)
  have S := (C.1.steps _ hp).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  simp only [List.get_eq_getElem] at q ro
  rw [e] at S q
  rw [Sends, S.2.1, Nat.testBit_two_pow, Kind.Note.inj q, word_small (mem_listed.1 (List.getElem_mem _)).1] at se
  rw [← of_decide_eq_true se, (listed_nodup _).idxOf_getElem, bang hi]
  exact ⟨b, ro, rfl⟩
theorem vectors_fine (C : Core x.toParty) (A : At x (x.done + 1) x.done) (hd : x.done < rounds x.plan) (w) : Fine (x.vectors w) fun b =>
    ∃ m l, b.2 = { x with mem := m, lists := l } ∧ ∀ u, b.1 = .ok u →
      Mems x.plan x.me m x.done (x.done + 1) (x.done + 1) ∧ Waits x.plan x.me m x.waiting x.done (x.done + 1) := by
  have h := C.1
  have M := A.mems
  have mem {p : ℕ} := h.mem_places (r := x.done + 1) (by omega) hd (p := p)
  have few := M.few
  have := h.kind.2.2.2.2.2
  unfold Member.vectors
  refine .need ⟨fun p hp se => ⟨fun l => ?_, fun f hf a ha => ?_⟩, by omega⟩ ?_
  · obtain ⟨b, r, e⟩ := own_lock C (mem.1 hp).1 se l
    exact e ▸ A.lock b (by have := (mem.1 hp).2; omega)
  · obtain ⟨a1, a2, -⟩ := free_form h (mem.1 hp).1 hf ha
    rw [(mem.1 hp).2] at a2
    exact there M A.waits a1 (by omega) fun _ => a2
  dsimp only
  split
  · exact .pure ⟨_, _, rfl, nofun⟩
  rename_i ow
  refine .pure ⟨_, _, rfl, fun _ _ => ⟨⟨M.points, fun b w hw l du kn => ?_, M.publics, ⟨M.shaped.points, M.shaped.values, M.shaped.publics⟩,
    fun a ha => ?_, ?_⟩, A.waits⟩⟩
  rotate_left
  · simp only [List.mem_append, List.mem_flatMap] at ha
    rcases ha with (ha | ⟨p, hp, ha⟩) | ⟨p, hp, ha⟩
    · exact (M.stars a ha).keep (Nat.le_succ _) fun _ _ _ _ _ => rfl
    all_goals
      have := mem.1 (List.mem_of_mem_filter hp)
      exact this.2 ▸ kept_star h this.1 _ a ha
  · have a := stars_le (P := x.plan) x.mem.points ((places x.plan (x.done + 1)).filter fun p => (step x.plan p).packed.isSome)
    have b := stars_le (P := x.plan) x.mem.points x.parted
    have c : x.parted.length ≤ _ := List.length_filter_le ..
    have d := List.length_filter_le (fun p => (step x.plan p).packed.isSome) (places x.plan (x.done + 1))
    have := h.places_le (r := x.done + 1) (by omega) hd
    have := cap_eq ▸ h.lengths.2.1
    simp only [List.length_append]
    omega
  by_cases c : (node x.plan w).op = .Shown ∧ (node x.plan w).ready.val = x.done + 1
  swap
  · refine M.values b w hw l (du.imp_right (.imp_left fun du => ⟨du.1, ?_⟩)) kn
    have := du.2; have : _ ≠ _ := fun t => c ⟨du.1, t⟩; omega
  obtain ⟨p, hp, a, ha, rfl, kn'⟩ := (flows h).shown w hw c.1
  obtain ⟨i, ki, ei⟩ := kn' b _ C.me_lt kn
  have ⟨_, _, _, _, _, _, _, _, _, _, _, al, _, _, _, _, pk, _, S⟩ := h.steps p hp
  have ho : (step x.plan p).out = some a.2 := ((mem_moves.1 ha).resolve_right fun t => by simpa [ki] using (al.2 a t.2.2).1).2
  have pl : p ∈ places x.plan (x.done + 1) := mem.2 ⟨hp, ((flows h).wires p hp a ha).2.2.2.1 ▸ c.2⟩
  rw [ki] at S
  have := (not_not.1 fun t => ow ⟨p, pl, t⟩).2 (List.mem_filter.2 ⟨pl, decide_eq_true ⟨by rw [Sends, S.2.1, ei]; simp,
    Option.eq_none_iff_forall_not_mem.2 fun a ha => by simpa [ki] using (pk a ha).2.2.2.2.2, by simp [IsList, IsLock, ki]⟩⟩)
  simp only [ki] at this
  exact this a.2 (by simp [ho])

/-! ## The tail -/
theorem reveal_keeps (x : Member) : ∃ t, x.reveal.2 = { x with tally := t } := by
  unfold Member.reveal
  split
  · split <;> exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩
section
variable (C : Core x.toParty) (M : Mems x.plan x.me x.mem x.done (x.done + 1) (x.done + 1))
  (A : Waits x.plan x.me x.mem x.waiting x.done (x.done + 1)) (L : Links x.plan x.link x.done (x.done + 1))
  (D : Works x.plan x.works x.done (Open x.plan (x.done + 1) x.done))
  (N : x.plan.run = true → ∀ r < x.plan.regions.val.length, (region x.plan r).«name».1.val < x.names.length)
include C M A L D N
theorem sums_fine {c} (e : commitIn x.plan (x.done + 1) = some c) (w) : Fine (x.sums aes k c w) fun s =>
    ∃ m l, s.2 = { x with mem := m, works := l } ∧ At s.2 (x.done + 1) (x.done + 1) := by
  have h := C.1
  obtain ⟨hc, ev⟩ := commit_some e
  have T := tally_ok h hc
  unfold Member.sums
  dsimp only
  generalize hm : (if x.plan.run = true then _ else _ : Mem) = m
  have g : Grows x.plan (x.done + 1) x.mem m := by
    rw [← hm]
    split <;> exact grows_drawn ..
  have blind {a s} (b : IsBlind x.plan (tallies x.plan)[c]! a s) : (m.points a.val).There := by
    obtain ⟨-, G, i, e, u⟩ := b
    rw [← hm]
    split <;> rename_i r <;> simp only [r, if_true] at u
    exacts [drawn_at _ _ _ (.inl e) u, drawn_at _ _ _ (.inl e) u.2.2.1]
  refine .need ⟨fun r => ?_, fun i hi => ?_⟩ (.pure ⟨_, _, rfl, M.grows g, A.grows g, L, ⟨?_, fun z => ?_,
    fun a ha => D.level a (List.mem_of_mem_filter ha)⟩, N, nofun⟩)
  · obtain ⟨t, ht⟩ := List.exists_mem_of_ne_nil _ T.rings.1
    have I := T.tests t ht
    obtain ⟨a, s, -, G, i, -, -, u, -, q⟩ := has_blind h I (I.blinds.2.2.resolve_right fun n => n (I.blinds.2.1.1.2 fun s ⟨i, ⟨t, _⟩, _⟩ => by
      simp [(online_of h r).unlinked.2.1] at t))
    exact q ▸ N r _ (u.trans_le T.ranges.2.1)
  · have z : IsRing x.plan (c, i) := ⟨hc, hi⟩
    have I := z.test h
    have := I.weighed.1
    obtain ⟨u, e, lv⟩ := D.one z ⟨by dsimp only at *; omega, by dsimp only; omega⟩
    refine ⟨⟨u, e, by simp only [levelAt] at *; omega⟩, ⟨fun a ha => ?_, fun a ha => (is_blind I ha).elim fun _ => blind⟩, fun _ y hy => ?_⟩
    · obtain ⟨p, -, ro, -, -, -, b⟩ := I.lasts a ha
      exact ⟨(M.grows g).reply h p.1.1 (by dsimp only at ro; omega), blind b⟩
    · obtain ⟨l, hl⟩ := Option.isSome_iff_exists.1 (L.there (by simp [show x.link = some y from hy]))
      have := ((batch_of h (in_batch h hl)).flow.link l hl).1
      have := congrArg (·.val) (I.weighed.2 (in_batch h hl))
      dsimp only at *
      exact ⟨L.weights y hy l hl (by omega), (M.grows g).gap h hl (A.grows g) (by omega) (by omega)⟩
  · exact D.nodup.sublist (List.filter_sublist.map _)
  · have q : z ∈ (x.works.filter (·.check ≠ c)).map key ↔ z ∈ x.works.map key ∧ z.1 ≠ c := by
      simp only [List.mem_map, List.mem_filter, decide_eq_true_eq]
      exact ⟨fun ⟨a, h, e⟩ => ⟨⟨a, h.1, e⟩, e ▸ h.2⟩, fun ⟨⟨a, h, e⟩, n⟩ => ⟨a, ⟨h, by rwa [← e] at n⟩, e⟩⟩
    rw [q, D.keys, and_assoc]
    refine and_congr_right fun hz => ?_
    have := commit_once h hz.1 hc
    have : z.1 = c → (tallies x.plan)[z.1]!.commit.val = x.done + 1 := fun e => e ▸ ev
    simp only [Open]
    omega
theorem tail_fine (w) : Fine (x.tail aes k (x.done + 1) w) fun b =>
    ∃ m l t, b.2 = { x with mem := m, works := l, tally := t } ∧ At b.2 (x.done + 1) (x.done + 1) := by
  unfold Member.tail
  refine Fine.bind (Q := fun a => ∃ m l t, a.2 = { x with mem := m, works := l, tally := t } ∧ At a.2 (x.done + 1) (x.done + 1)) ?_ ?_
  · cases e : commitIn x.plan (x.done + 1) with
    | none =>
      refine .pure ⟨_, _, _, rfl, M, A, L, D.congr fun z hz => and_congr_right fun _ => ?_, N, nofun⟩
      have := commit_none e hz.1
      dsimp only at *
      omega
    | some c =>
      refine (sums_fine C M A L D N e _).bind ?_
      rintro ⟨s, _⟩ ⟨m, l, rfl, B⟩
      exact .pure ⟨m, l, _, rfl, B.mems, B.waits, B.links, B.works, B.names, B.lock⟩
  · rintro ⟨s, y⟩ ⟨m, l, t, e, B⟩
    refine .pure ?_
    split
    swap
    · exact ⟨m, l, t, e, B⟩
    obtain ⟨t', e'⟩ := reveal_keeps y
    dsimp only at e ⊢
    rw [e']
    subst e
    exact ⟨m, l, t', rfl, B.mems, B.waits, B.links, B.works, B.names, B.lock⟩
end

/-! ## The message -/
theorem good_close (G : Good x) : Good x.close := by
  unfold Member.close
  split
  exacts [good_idle G.1 nofun nofun nofun, G]
theorem round_fine (G : Good x) (n : x.now = .Working) :
    Soft (Served x) (x.round aes k) fun a => Core a.2.toParty ∧ ∀ u, a.1 = .ok u → Good a.2 := by
  obtain ⟨ns, ph⟩ := now_eq n nofun
  obtain ⟨C, G⟩ := G
  obtain ⟨np, G, -⟩ := (G ns).2.2 ph
  unfold Member.round
  dsimp only
  split
  · exact .pure ⟨C, nofun⟩
  rename_i hd
  refine (prepare_fine C G).bind ?_
  rintro ⟨_ | u, y⟩ ⟨⟨C, e1, e2, e3⟩, A⟩
  · exact .pure ⟨C, nofun⟩
  replace A := A rfl
  dsimp only at A C e1 e2 e3 ⊢
  rw [← e3] at ph
  rw [← e2] at A
  rw [← e1, ← e2] at hd
  refine .of ((vectors_fine C A (by omega) _).bind ?_)
  rintro ⟨_ | out, _⟩ ⟨m, l, rfl, q⟩
  · exact .pure ⟨C, nofun⟩
  obtain ⟨M, W⟩ := q _ rfl
  dsimp only
  rw [← e2]
  refine (tail_fine (x := { y with mem := m, lists := l }) C M W A.links A.works A.names _).bind ?_
  rintro ⟨_ | rest, _⟩ ⟨m', l', t, rfl, B⟩
  · exact .pure ⟨C, nofun⟩
  have Z (o) : Good { y with mem := m', lists := l, works := l', tally := t, stage := .Sent, sent := o } :=
    ⟨C, fun _ => ⟨by simp [ph], by simp [ph], fun _ => ⟨nofun, nofun, fun _ => ⟨by dsimp only; omega, B.mems, B.waits, B.links, B.works,
      B.names, B.lock⟩⟩⟩⟩
  refine .pure ?_
  dsimp only
  split
  exacts [⟨(good_close (Z _)).1, fun _ _ => good_close (Z _)⟩, ⟨C, fun _ _ => Z _⟩]
theorem send_fine (G : Good x) : Soft (Served x) (x.send aes k) fun a => Good a.2 := by
  unfold Member.send
  split
  · exact .pure G
  split
  · rename_i c
    obtain ⟨ns, ph⟩ := now_eq c.1 nofun
    exact .pure ⟨G.1, fun _ => ⟨by simp [ph], fun _ => (G.2 ns).2.1 ph, by simp [ph]⟩⟩
  split
  · rename_i c
    obtain ⟨ns, ph⟩ := now_eq c nofun
    obtain ⟨t, e⟩ := reveal_keeps x
    have Z (o) : Good { x with tally := t, sent := o } := ⟨G.1, fun _ => ⟨fun _ => (G.2 ns).1 ph, by simp [ph], by simp [ph]⟩⟩
    generalize x.reveal = a at e
    obtain ⟨_ | out, y⟩ := a <;> dsimp only at e <;> subst e
    exacts [.pure (good_stop G.1), .pure (Z _)]
  split
  · exact .map ((round_fine G ‹_›).mono fun a t => good_ends t.1 t.2)
  · exact .pure G

end Refine.SeedEngineFirm.Proof.Safe
