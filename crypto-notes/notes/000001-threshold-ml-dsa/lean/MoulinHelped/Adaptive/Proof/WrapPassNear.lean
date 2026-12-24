import MoulinHelped.Adaptive.Proof.WrapPassBase
/-! # A pass of the commit point: the relation before the entry -/
noncomputable section
open MoulinMajority
namespace MoulinHelped.Adaptive.Wrap
open Classical Finset Function Shared.Games Moulin.Proof Common Common.Hop
open Moulin.Engine (nth)
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
variable {G : Setup} {τ : Type} {K : Kit G τ} {g : Oracles} {C F : Finset (Party G)}
variable {z : Stand G} {c : ℕ} {r : Broadcast G} {p : Private G} {a : PrepRun G} {κ : PrepResult G} {I : SessionId G}
  {w' : World G} {slots : List ℕ} {h : Held G}

/-- The session of an entry has passed. -/
theorem Slot.old {i n : ℕ} {x x' κ' J} (hz : z.Sane) (S : Slot C z.w w' h i n x x' κ' J) : J ∈ z.w.committed.map (·.1) := by
  let _ := Bad.of z.fallen
  obtain ⟨b, hb, k, e, -⟩ := S.mate
  exact (hz.tidy.passed.2 J).2 ⟨b, hb, e, by simp [k]⟩
/-- A run that has an entry lies in a session that has passed. -/
theorem slot_old (P : Passing z c r p a κ I) (N : Near C z.fallen z.w w' slots) (B : Buffer C z.w w' slots h) {c' : ℕ} {b : PrepRun G}
    (hb : z.w.runs[c']? = some b) (e : b.transcript.sid = some I) (hc : c' ∈ slots) : (z.w.committed.lookup I).isSome := by
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hc
  obtain ⟨x, x', κ', J, S⟩ := B.slot i c' hi
  obtain rfl : x = b := Option.some.inj (S.run.1.symm.trans hb)
  obtain rfl : J = I := Option.some.inj (S.kept.2.symm.trans ((N.like S.run.1 S.run.2.1 S.run.2.2).2.2.1.trans e))
  exact lookup_some.2 (S.old P.sane)
/-- An entry that lies in the buffer stays there. -/
theorem Slot.stays {i n : ℕ} {x x' κ' J} {v' : World G} {h' : Held G} {L} (P : Passing z c r p a κ I) (S : Slot C z.w w' h i n x x' κ' J)
    (N : Near C z.fallen z.w w' slots) (run : v'.runs[n]? = w'.runs[n]?) (ht : v'.tables = w'.tables) (hc : v'.committed = w'.committed ++ L)
    (hb : h'.buf[i]? = h.buf[i]?) (hu : h'.used = h.used) :
    ∃ y, Slot C (marked z.w c (passed z.fallen a r p κ) I) v' h' i n y x' κ' J := by
  have en : h'.buf[i]? = some (@World.entryAt (Bad.of C) G v' J x' κ').trim := by
    rw [hb, S.entry, entry_grow ht hc (N.committed ▸ S.old P.sane)]
  have mt : ∃ b ∈ (marked z.w c (passed z.fallen a r p κ) I).runs, b.result = some κ' ∧ b.transcript.sid = some J ∧
      b.transcript.past.tail = x'.transcript.past.tail := S.mate.imp fun b u => ⟨P.keeps u.1 (by simp [u.2.1]), u.2⟩
  by_cases e : c = n
  · subst e
    obtain rfl : x = a := Option.some.inj (S.run.1.symm.trans P.run)
    exact ⟨_, ⟨P.now, run.trans S.run.2.1, S.run.2.2⟩, S.kept, en, fun _ => rfl, mt⟩
  · exact ⟨x, ⟨(List.getElem?_set_ne e).trans S.run.1, run.trans S.run.2.1, S.run.2.2⟩, S.kept, en, fun u => S.used (hu ▸ u), mt⟩
/-- What does not read the runs place by place. -/
theorem Near.swap {v' : World G} {slots' : List ℕ} (P : Passing z c r p a κ I) (N : Near C z.fallen z.w w' slots) (len : v'.runs.length = w'.runs.length)
    (tags : v'.tags = w'.tags) (ht : v'.tables = w'.tables) (hc : v'.committed = (marked z.w c (passed z.fallen a r p κ) I).committed)
    (runs : ∀ n, ∀ x ∈ (marked z.w c (passed z.fallen a r p κ) I).runs[n]?, ∀ x' ∈ v'.runs[n]?,
      if x.party ∈ C then x'.transcript.past = [] ∧ ¬ leads C x'.transcript.task x'.party
      else if n ∈ slots' then Early (z.w.freeze z.fallen C x) x' else Twin (z.w.freeze z.fallen C x) x') :
    Near C z.fallen (marked z.w c (passed z.fallen a r p κ) I) v' slots' where
  len := len.trans (N.len.trans List.length_set.symm)
  tags := tags.trans N.tags
  committed := hc
  read J u := ht ▸ N.read J ((read_set₂ P.run passed_party (passed_sid P.ne) rfl J).1 u)
  unread J u := ht ▸ N.unread J fun q => u ((read_set₂ P.run passed_party (passed_sid P.ne) rfl J).2 q)
  runs := runs
theorem Early.onward {a' : PrepRun G} (P : Passing z c r p a κ I) (E : Early (z.w.freeze z.fallen C a) a') :
    Early (z.w.freeze z.fallen C (passed z.fallen a r p κ)) a' where
  party := ⟨E.party.1, E.party.2.1, E.party.2.2.trans (passed_sid (F := z.fallen) (p := p) (κ := κ) P.ne).symm⟩
  named := E.named.trans (freeze_named passed_party (passed_sid P.ne) (passed_named P.ne) P.ne (List.cons_ne_nil _ _)).symm
  own u := nomatch u
theorem own_passed (fit : G.Fit) (P : Passing z c r p a κ I) :
    ownAt z.fallen (marked z.w c (passed z.fallen a r p κ) I) (passed z.fallen a r p κ) = ownAt z.fallen z.w a :=
  (own_tables₂ rfl).trans (own_parts passed_party (passed_sid P.ne) (passed_named P.ne) (passed_received (P.late fit)) passed_dither)
/-- The static game makes no move. -/
theorem ready_old (fit : G.Fit) (s : z.fallen ⊆ C) (P : Passing z c r p a κ I) (N : Near C z.fallen z.w w' slots) (B : Buffer C z.w w' slots h)
    (old : (z.w.committed.lookup I).isSome) (hc : a.party ∈ C ∨ c ∈ slots) :
    Ready C z.fallen (marked z.w c (passed z.fallen a r p κ) I) w' slots h c (passed z.fallen a r p κ) := by
  have com : (marked z.w c (passed z.fallen a r p κ) I).committed = z.w.committed := if_pos old
  refine ⟨N.swap P rfl rfl rfl (N.committed.trans com.symm) fun n x hx x' hx' => ?_, ⟨B.len, fun i n hi => ?_, fun J hJ => ?_⟩, fun ha => ?_⟩
  · by_cases e : c = n
    · subst e
      obtain rfl := Option.some.inj (P.now.symm.trans hx)
      by_cases ha : a.party ∈ C
      · exact (if_pos ha).mpr (N.dummy P.run hx' ha)
      · have hs := hc.resolve_left ha
        exact (if_neg ha).mpr ((if_pos hs).mpr ((N.early P.run hx' ha hs).onward P))
    · exact N.runs n x ((List.getElem?_set_ne e).symm.trans hx) x' hx'
  · obtain ⟨x, x', κ', J, S⟩ := B.slot i n hi
    obtain ⟨y, S'⟩ := S.stays (v' := w') (h' := h) P N rfl rfl (List.append_nil _).symm rfl rfl
    exact ⟨y, x', κ', J, S'⟩
  · obtain ⟨n, hn, e⟩ := B.cover J (com ▸ hJ)
    exact ⟨n, hn, (P.sids n).trans e⟩
  · have hs := hc.resolve_left ha
    refine ⟨hs, fun u => ?_, fun a' ha' => ?_⟩
    · obtain ⟨x, x', κ', J, S⟩ := B.slot _ c (List.getElem?_idxOf hs)
      obtain rfl : x = a := Option.some.inj (S.run.1.symm.trans P.run)
      have := P.waits
      rw [S.used u] at this; cases this
    · have E := N.early P.run ha' ha hs
      rw [own_passed fit P]
      exact N.parts s ha (fun J hJ => ⟨a, List.mem_of_getElem? P.run, ha, hJ⟩) P.ne E.party.1 E.party.2.2 E.named (E.own P.waits).1 (E.own P.waits).2
section
variable {c' : ℕ} {b b' : PrepRun G} {p' : Private G} (fit : G.Fit) (s : z.fallen ⊆ C) (P : Passing z c r p a κ I)
  (N : Near C z.fallen z.w w' slots) (B : Buffer C z.w w' slots h) (hb : z.w.runs[c']? = some b) (hb' : w'.runs[c']? = some b')
  (out : b.party ∉ C) (free : c' ∉ slots) (same : b.transcript = a.transcript) (hc : c' = c ∨ a.party ∈ C)
include fit P N hb hb' out free same in
theorem early_new : Early (z.w.freeze z.fallen C b) (passed C b' r p' κ) ∧ (passed C b' r p' κ).own.1.received = b.own.1.received ∧
    (passed C b' r p' κ).own.2 = b.own.2 := by
  have tw := N.twin hb hb' out free
  have e : b'.transcript = a.transcript := tw.transcript.trans same
  have l : Late b'.transcript := e ▸ P.late fit
  have e2 : (passed C b' r p' κ).own.1.received = b.own.1.received := (passed_received l).trans (congrArg (·.1.received) tw.own)
  have e3 : (passed C b' r p' κ).own.2 = b.own.2 := congrArg (·.2) tw.own
  exact ⟨⟨⟨tw.party, congrArg (·.task) tw.transcript, (passed_sid l.ne).trans (congrArg (·.sid) tw.transcript)⟩,
    (passed_named l.ne).trans (congrArg (·.1.named) tw.own), fun _ => ⟨e2, e3⟩⟩, e2, e3⟩
include fit s P N hb hb' out free same in
theorem own_new : ownAt C w' (passed C b' r p' κ) = ownAt z.fallen z.w b := by
  obtain ⟨E, e2, e3⟩ := early_new (p' := p') fit P N hb hb' out free same
  exact N.parts s out (fun J hJ => ⟨b, List.mem_of_getElem? hb, out, hJ⟩) (same ▸ P.ne) E.party.1 E.party.2.2 E.named e2 e3
include fit P N hb hb' out free same hc in
theorem near_new : Near C z.fallen (marked z.w c (passed z.fallen a r p κ) I) (marked w' c' (passed C b' r p' κ) I) (slots ++ [c']) := by
  refine N.swap P List.length_set rfl rfl (by simp only [marked, N.committed]) fun n x hx x' hx' => ?_
  have E := (early_new (p' := p') fit P N hb hb' out free same).1
  by_cases e' : c' = n
  · subst e'
    obtain rfl := Option.some.inj ((get_set_self hb').symm.trans hx')
    have m : c' ∈ slots ++ [c'] := by simp
    by_cases e : c = c'
    · subst e
      obtain rfl := Option.some.inj (P.now.symm.trans hx)
      obtain rfl : b = a := Option.some.inj (hb.symm.trans P.run)
      exact (if_neg out).mpr ((if_pos m).mpr (E.onward P))
    · obtain rfl : b = x := Option.some.inj (hb.symm.trans ((List.getElem?_set_ne e).symm.trans hx))
      exact (if_neg out).mpr ((if_pos m).mpr E)
  · have hx'' : w'.runs[n]? = some x' := (List.getElem?_set_ne e').symm.trans hx'
    by_cases e : c = n
    · subst e
      obtain rfl := Option.some.inj (P.now.symm.trans hx)
      have ha := hc.resolve_left e'
      exact (if_pos ha).mpr (N.dummy P.run hx'' ha)
    · have m : n ∈ slots ++ [c'] ↔ n ∈ slots := by simp [Ne.symm e']
      simp only [m]
      exact N.runs n x ((List.getElem?_set_ne e).symm.trans hx) x' hx''
include fit s P N B hb hb' out free same hc
/-- Run c' passes in the static game. -/
theorem ready_new (lost : Bool) : let w'' := marked w' c' (passed C b' r p' κ) I
    Ready C z.fallen (marked z.w c (passed z.fallen a r p κ) I) w'' (slots ++ [c'])
      { h with buf := h.buf ++ [(@World.entryAt (Bad.of C) G w'' I (passed C b' r p' κ) κ).trim], lost := lost } c (passed z.fallen a r p κ) := by
  intro w''
  have e : b'.transcript = a.transcript := (N.twin hb hb' out free).transcript.trans same
  have sid : z.w.runs[c']?.bind (·.transcript.sid) = some I := by rw [hb, ← P.sid, ← same]; rfl
  have unused : slots.length ∉ h.used := fun u => lt_irrefl _ (B.len.2.2 _ u)
  refine ⟨near_new fit P N hb hb' out free same hc, ⟨⟨?_, ?_, fun i u => ?_⟩, fun i n hi => ?_, fun J hJ => ?_⟩, fun ha => ?_⟩
  · simp [B.len.1]
  · exact List.nodup_append.2 ⟨B.len.2.1, List.nodup_singleton _, fun x u y v => by
      rw [List.mem_singleton.1 v]; exact fun q => free (q ▸ u)⟩
  · rw [List.length_append]; exact Nat.lt_add_right _ (B.len.2.2 i u)
  · by_cases lt : i < slots.length
    · rw [List.getElem?_append_left lt] at hi
      obtain ⟨x, x', κ', J, S⟩ := B.slot i n hi
      obtain ⟨L, hL⟩ := marked_grows (w := w') (c := c') (a := passed C b' r p' κ) (I := I)
      obtain ⟨y, S'⟩ := S.stays (v' := w'') P N (List.getElem?_set_ne fun q : c' = n => free (q ▸ List.mem_of_getElem? hi)) rfl hL
        (h' := { h with buf := h.buf ++ [(@World.entryAt (Bad.of C) G w'' I (passed C b' r p' κ) κ).trim], lost := lost })
        (List.getElem?_append_left (B.len.1 ▸ lt)) rfl
      exact ⟨y, x', κ', J, S'⟩
    · have hl := (List.getElem?_eq_some_iff.1 hi).1
      rw [List.length_append, List.length_singleton] at hl
      obtain rfl : i = slots.length := by omega
      rw [List.getElem?_concat_length] at hi
      obtain rfl := Option.some.inj hi
      have run : ∃ y ∈ (marked z.w c (passed z.fallen a r p κ) I).runs[c']?, y.party ∉ C := by
        by_cases q : c = c'
        · subst q
          obtain rfl : b = a := Option.some.inj (hb.symm.trans P.run)
          exact ⟨_, P.now, out⟩
        · exact ⟨b, (List.getElem?_set_ne q).trans hb, out⟩
      obtain ⟨y, hy, oy⟩ := run
      refine ⟨y, passed C b' r p' κ, κ, I, ⟨hy, get_set_self hb', oy⟩, ⟨rfl, (passed_sid (e ▸ P.ne)).trans (e ▸ P.sid)⟩, ?_,
        fun u => (unused u).elim, _, List.mem_of_getElem? P.now, rfl, (passed_sid P.ne).trans P.sid, (congrArg (·.past) e).symm⟩
      rw [← B.len.1]; exact List.getElem?_concat_length
  · rcases mem_marked hJ with m | rfl
    · obtain ⟨n, hn, u⟩ := B.cover J m
      exact ⟨n, List.mem_append_left _ hn, (P.sids n).trans u⟩
    · exact ⟨c', by simp, (P.sids c').trans sid⟩
  · obtain rfl := hc.resolve_right ha
    obtain rfl : b = a := Option.some.inj (hb.symm.trans P.run)
    refine ⟨by simp, ?_, fun a' ha' => ?_⟩
    · rw [List.idxOf_append_of_notMem free]; simpa using unused
    · obtain rfl := Option.some.inj ((get_set_self hb').symm.trans ha')
      rw [own_passed fit P]
      exact (own_tables₂ (w := w') rfl).trans (own_new fit s P N hb hb' out free same)
/-- At a first pass the parties outside C hold the same in both games. -/
theorem mates_new (new : z.w.committed.lookup I = none) (j) (hj : j ∉ C) :
    let w₁ := World.frozen { z.w with runs := z.w.runs.set c (passed z.fallen a r p κ) } z.fallen C
    let w₂ : World G := { w' with runs := w'.runs.set c' (passed C b' r p' κ) }
    (w₂.peerRun (passed z.fallen a r p κ).transcript j).map (ownAt C w₂) = (w₁.peerRun (passed z.fallen a r p κ).transcript j).map (ownAt C w₁) := by
  intro w₁ w₂
  let _ := Bad.of z.fallen
  have N' := near_new (p' := p') fit P N hb hb' out free same hc
  have m1 : w₁.peerRun (passed z.fallen a r p κ).transcript j =
      ((marked z.w c (passed z.fallen a r p κ) I).peerRun (passed z.fallen a r p κ).transcript j).map (z.w.freeze z.fallen C) := frozen_mate
  have m2 : w₂.peerRun (passed z.fallen a r p κ).transcript j = (marked w' c' (passed C b' r p' κ) I).peerRun (passed z.fallen a r p κ).transcript j := rfl
  rw [m1, m2]
  rcases N'.mate hj (passed z.fallen a r p κ).transcript with ⟨u, v⟩ | ⟨n, x, x', hx, hx', u, v⟩
  · rw [u, v]; rfl
  rw [u, v, Option.map_some, Option.map_some, Option.map_some]
  have fr : ownAt C w₁ (z.w.freeze z.fallen C x) = ownAt z.fallen z.w x := (own_tables₂ rfl).trans (frozen_own s)
  have ox : x.party ∉ C := (mate_spec u).2.1 ▸ hj
  have sx : x.transcript.sid = some I := (mate_spec u).2.2.2.trans ((passed_sid P.ne).trans P.sid)
  rw [fr]
  congr 1
  by_cases e' : c' = n
  · subst e'
    obtain rfl := Option.some.inj ((get_set_self hb').symm.trans hx')
    refine (own_tables₂ rfl).trans ((own_new fit s P N hb hb' out free same).trans ?_)
    by_cases e : c = c'
    · subst e
      obtain rfl := Option.some.inj (P.now.symm.trans hx)
      obtain rfl : b = a := Option.some.inj (hb.symm.trans P.run)
      exact ((own_tables₂ rfl).trans (own_passed fit P)).symm
    · rw [Option.some.inj (hb.symm.trans ((List.getElem?_set_ne e).symm.trans hx))]
  · have e : c ≠ n := fun q => by
      subst q
      obtain rfl := Option.some.inj (P.now.symm.trans hx)
      exact ox (hc.resolve_left e')
    have hx₀ : z.w.runs[n]? = some x := (List.getElem?_set_ne e).symm.trans hx
    have hx₀' : w'.runs[n]? = some x' := (List.getElem?_set_ne e').symm.trans hx'
    have hs : n ∉ slots := fun q => by simpa [new] using slot_old P N B hx₀ sx q
    have tw := N.twin hx₀ hx₀' ox hs
    refine (own_tables₂ rfl).trans (N.own s ox (fun J hJ => ⟨x, List.mem_of_getElem? hx₀, ox, hJ⟩) (fun q => ?_) tw.party
      (congrArg (·.sid) tw.transcript) tw.own)
    simp [Transcript.sid, q] at sx
end
end MoulinHelped.Adaptive.Wrap
