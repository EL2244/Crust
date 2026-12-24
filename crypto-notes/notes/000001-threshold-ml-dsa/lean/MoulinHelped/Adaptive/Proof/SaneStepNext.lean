import MoulinHelped.Adaptive.Proof.SaneStepRun
import MoulinHelped.Adaptive.Static.Proof.Invariants.Grow
/-! # Each step keeps the invariants of the state before the commit point -/
open Common MoulinHelped.Adaptive.Packed
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
open MoulinMajority
namespace MoulinHelped.Adaptive.Fallen
open Classical Finset Shared.Games
variable {G : Setup} {ρ : Task G → Plan} {w : World G} {c : ℕ} {a : PrepRun G} {r : Broadcast G} {p : Private G}
  {q : PreCommit G (PrepResult G)}

theorem tidy_next (hw : w.TidyF ρ) (T : Takes ρ w c a r p q) (up : a.party ∉ G.corrupt) (pl : w.Plain c p) {W1 : World G} (e1 : W1.runs = w.runs) (e2 : W1.tags = w.tags)
    (e3 : W1.committed = w.committed) (hT : TablesGrow w W1)
    (hIt : ∃ I, (⟨a.transcript.task, r :: a.transcript.past⟩ : Transcript G).sid = some I ∧ (W1.tables.lookup I).isSome)
    (hdr : ∀ J ∈ W1.tables.map (·.1), J ∈ w.tables.map (·.1) ∨ (⟨a.transcript.task, r :: a.transcript.past⟩ : Transcript G).sid = some J)
    (hnew : W1.tables ≠ w.tables → a.transcript.past = []) {v : ℕ → Pair} (hv : ¬ Draws a → v = a.own.2) (μ : Mode G Id) :
    (W1.settle μ c (heard a r p v) q).2.TidyF ρ := by
  obtain ⟨sf1, sf2, sf3, sf4⟩ := settle_form μ (W := W1) (c := c) (b := heard a r p v) q
  obtain ⟨fs, fd, fo⟩ := finish_fields W1 (heard a r p v) q
  have f := hw.runs c a T.get
  obtain ⟨s, k, bd, hk, h0, hl, hq, hc⟩ := T.step
  have hll := log_length hw T.get h0
  have akept : a.result = none := by
    rcases e : a.result with _ | κ
    · rfl
    · have := (f.kept κ).1 e; rw [h0] at this; cases this
  have hT2 : TablesGrow w (W1.settle μ c (heard a r p v) q).2 := by unfold TablesGrow; rw [sf2]; exact hT
  have hS : Swap w (W1.settle μ c (heard a r p v) q).2 c a (finish W1 (heard a r p v) q) :=
    ⟨T.get, by rw [sf1, e1], fs, by rw [fd]; rfl, fun hp => by rw [fd]; exact Transcript.rid_cons hp, hT2⟩
  have hd : (finish W1 (heard a r p v) q).transcript = ⟨a.transcript.task, r :: a.transcript.past⟩ := fd
  have hN' := named_next hw T hS hd
  have htags : w.tags <:+ (W1.settle μ c (heard a r p v) q).2.tags := by rw [sf3, e2]; exact List.suffix_append _ _
  have hI : ((W1.settle μ c (heard a r p v) q).2.index (finish W1 (heard a r p v) q).transcript).isSome := by
    obtain ⟨I, hI1, hI2⟩ := hIt; exact World.index_isSome_iff.2 ⟨I, by rw [hd]; exact hI1, by rw [sf2]; exact hI2⟩
  have hnamed : a.transcript.past ≠ [] → (finish W1 (heard a r p v) q).own.1.named = a.own.1.named := fun hp => by
    rw [fo]; simp only [heard, if_neg (fun e => hp (List.length_eq_zero_iff.1 e))]
  have fnew := fine_new hw T up pl hS hN' htags hv hd fo (finish_log W1 _ q) (fun n hn => finish_get W1 _ q hn)
    (finish_wait W1 _ q rfl) (fun κ => finish_kept W1 _ q (by simp only [heard]; exact akept)) (finish_length W1 (heard a r p v) q) hI
  have hac : w.runs[c]'hS.lt = a := Option.some.inj ((List.getElem?_eq_getElem hS.lt).symm.trans T.get)
  have hpos : decide (a.transcript.past ≠ []) = true → 0 < List.countP (fun x : PrepRun G => decide (x.transcript.past ≠ [])) w.runs :=
    fun h => List.countP_pos_iff.2 ⟨a, List.mem_of_getElem? T.get, h⟩
  have fs' : (finish W1 (heard a r p v) q).party = a.party := fs
  have hlg : (heard a r p v).log = a.log := rfl
  have hPb : ∀ τ : Tag G, (∃ n yy, (finish W1 (heard a r p v) q).log.reverse[n]? = some yy ∧
      (finish W1 (heard a r p v) q).party ∈ yy.1.echo ∧
      τ = ((finish W1 (heard a r p v) q).party, (finish W1 (heard a r p v) q).transcript.upto n, yy.2.entry)) ↔
      (∃ n yy, a.log.reverse[n]? = some yy ∧ a.party ∈ yy.1.echo ∧ τ = (a.party, a.transcript.upto n, yy.2.entry)) ∨
        τ ∈ addedTags W1 (heard a r p v) q := by
    intro τ
    constructor
    · rintro ⟨n, yy, hy, hs, rfl⟩
      by_cases hn : n < a.log.length
      · rw [finish_get W1 (heard a r p v) q hn] at hy
        left; refine ⟨n, yy, hy, by rw [fs'] at hs; exact hs, ?_⟩
        rw [fs', hd, Transcript.upto_cons (by omega)]
      · right
        cases q with
        | send s' k' =>
          simp only [finish, hlg, List.reverse_cons] at hy
          have hn' : n = a.log.length := by
            have := (List.getElem?_eq_some_iff.1 hy).1; simp at this; omega
          subst hn'
          rw [List.getElem?_append_right (by simp), List.length_reverse, Nat.sub_self] at hy
          simp at hy; subst hy
          have hs' : (heard a r p v).party ∈ s'.echo := by simpa [finish] using hs
          simp only [addedTags, if_pos hs', List.mem_singleton, Prod.mk.injEq]
          refine ⟨fs, ?_, trivial⟩
          rw [fd, show a.log.length = (heard a r p v).transcript.past.length by simp [heard, hll]]
          exact Transcript.upto_length
        | done κ => simp only [finish, hlg] at hy; exact absurd (List.getElem?_eq_some_iff.1 hy).1 (by simpa using hn)
        | fail => simp only [finish, hlg] at hy; exact absurd (List.getElem?_eq_some_iff.1 hy).1 (by simpa using hn)
        | ask x _ => exact x.elim
    · rintro (⟨n, yy, hy, hs, rfl⟩ | hτ)
      · have hn : n < a.log.length := by simpa using (List.getElem?_eq_some_iff.1 hy).1
        refine ⟨n, yy, by rw [finish_get W1 (heard a r p v) q hn]; exact hy, by rw [fs']; exact hs, ?_⟩
        rw [fs', hd, Transcript.upto_cons (by omega)]
      · cases q with
        | send s' k' =>
          simp only [addedTags] at hτ
          split_ifs at hτ with hs
          · simp only [List.mem_singleton] at hτ; subst hτ
            refine ⟨a.log.length, (s', s'.body (W1.own (heard a r p v))), ?_, by rw [fs]; exact hs, ?_⟩
            · simp only [finish, hlg, List.reverse_cons]; rw [List.getElem?_append_right (by simp)]; simp
            · rw [fs, fd, show a.log.length = (heard a r p v).transcript.past.length by simp [heard, hll], Transcript.upto_length]
          · simp at hτ
        | done κ => simp [addedTags] at hτ
        | fail => simp [addedTags] at hτ
        | ask x _ => exact x.elim
  have hQ : ∀ I' : SessionId G, (∃ x ∈ (W1.settle μ c (heard a r p v) q).2.runs, x.transcript.sid = some I' ∧ x.result.isSome) ↔
      (∃ x ∈ w.runs, x.transcript.sid = some I' ∧ x.result.isSome) ∨
        ((finish W1 (heard a r p v) q).transcript.sid = some I' ∧ (finish W1 (heard a r p v) q).result.isSome) := by
    intro I'
    constructor
    · rintro ⟨x, hx, P⟩
      obtain ⟨c'', hc''⟩ := List.mem_iff_getElem?.1 hx
      rcases hS.get_iff.1 hc'' with ⟨-, rfl⟩ | ⟨-, hx'⟩
      · exact .inr P
      · exact .inl ⟨x, List.mem_of_getElem? hx', P⟩
    · rintro (⟨x, hx, P⟩ | P)
      · obtain ⟨c'', hc''⟩ := List.mem_iff_getElem?.1 hx
        by_cases e : c'' = c
        · subst e; rw [T.get] at hc''; cases hc''; simp [akept] at P
        · exact ⟨x, List.mem_of_getElem? (by rw [hS.get_ne e]; exact hc''), P⟩
      · exact ⟨_, List.mem_of_getElem? hS.get_self, P⟩
  have hfk := fun κ => finish_kept W1 (heard a r p v) q (by simp only [heard]; exact akept) (κ := κ)
  refine ⟨fun c' x hx => ?_, ⟨by rw [hS.length]; exact hw.count.1, ?_⟩, hT2.nodup hw.tables, fun J hJ => ?_, fun τ => ?_,
    ⟨?_, fun I' => ?_⟩⟩
  · rcases hS.get_iff.1 hx with ⟨rfl, rfl⟩ | ⟨hc', hx'⟩
    · exact fnew
    · exact fine_other hw hS hN' hnamed htags hc' hx'
  · have hce := countP_set_eq T.get (fun x : PrepRun G => decide (x.transcript.past ≠ [])) (finish W1 (heard a r p v) q)
    have hb : decide ((finish W1 (heard a r p v) q).transcript.past ≠ []) = true := by simp [hd]
    rw [if_pos hb] at hce
    rw [hS.runs]
    have := hw.count.2
    rcases hT2 with e | ⟨I, T0, hI0, e⟩
    · rw [e]; split_ifs at hce <;> omega
    · have hp : a.transcript.past = [] := hnew (fun e' => by rw [← sf2, e] at e'; simpa using congrArg List.length e')
      have h1 : ¬ decide (a.transcript.past ≠ []) = true := by simp [hp]
      rw [if_neg h1] at hce; rw [e, List.length_cons]; omega
  · rw [sf2] at hJ
    rcases hdr J hJ with hJ | hJ
    · obtain ⟨x, hx, e⟩ := hw.drawn J hJ
      obtain ⟨c'', hc''⟩ := List.mem_iff_getElem?.1 hx
      by_cases e' : c'' = c
      · subst e'; rw [T.get] at hc''; cases hc''
        exact ⟨_, List.mem_of_getElem? hS.get_self, (hS.rid (Transcript.rid_isSome.1 (by rw [e]; rfl))).trans e⟩
      · exact ⟨x, List.mem_of_getElem? (by rw [hS.get_ne e']; exact hc''), e⟩
    · exact ⟨_, List.mem_of_getElem? hS.get_self, by rw [hd]; exact hJ⟩
  · show τ ∈ (W1.settle μ c (heard a r p v) q).2.tags ↔ _
    rw [sf3, e2, List.mem_append, hw.tags τ]
    constructor
    · rintro (h | ⟨x, hx, P⟩)
      · exact ⟨_, List.mem_of_getElem? hS.get_self, (hPb τ).2 (.inr h)⟩
      · obtain ⟨c'', hc''⟩ := List.mem_iff_getElem?.1 hx
        by_cases e : c'' = c
        · subst e; rw [T.get] at hc''; cases hc''; exact ⟨_, List.mem_of_getElem? hS.get_self, (hPb τ).2 (.inl P)⟩
        · exact ⟨x, List.mem_of_getElem? (by rw [hS.get_ne e]; exact hc''), P⟩
    · rintro ⟨x, hx, P⟩
      obtain ⟨c'', hc''⟩ := List.mem_iff_getElem?.1 hx
      rcases hS.get_iff.1 hc'' with ⟨-, rfl⟩ | ⟨-, hx'⟩
      · rcases (hPb τ).1 P with P | h
        · exact .inr ⟨a, List.mem_of_getElem? T.get, P⟩
        · exact .inl h
      · exact .inr ⟨x, List.mem_of_getElem? hx', P⟩
  · rcases sf4 with ⟨hp, -⟩ | ⟨κ, I, v', -, -, hnone, hp⟩
    · rw [hp, e3]; exact hw.passed.1
    · rw [hp, e3, List.map_append, List.nodup_append]
      refine ⟨hw.passed.1, List.nodup_singleton _, ?_⟩
      intro x hx y hy e; simp at hy; subst hy; subst e
      have := lookup_isSome_iff.2 hx; rw [← e3, hnone] at this; simp at this
  · rw [hQ I']
    rcases sf4 with ⟨hp, hsome⟩ | ⟨κ, I, v', hq', hrid, hnone, hp⟩
    · rw [hp, e3, hw.passed.2 I']
      constructor
      · exact .inl
      · rintro (h | ⟨h1, h2⟩)
        · exact h
        · obtain ⟨κ, hκ⟩ := Option.isSome_iff_exists.1 h2
          have := hsome κ I' ((hfk κ).1 hκ) (by rw [← fd]; exact h1)
          rw [e3] at this
          exact (hw.passed.2 I').1 (lookup_isSome_iff.1 this)
    · rw [hp, e3, List.map_append, List.mem_append, hw.passed.2 I']
      have hb'' : (finish W1 (heard a r p v) q).result = some κ := (hfk κ).2 hq'
      have hr'' : (finish W1 (heard a r p v) q).transcript.sid = some I := by rw [fd]; exact hrid
      rw [hb'', hr'']
      simp only [Option.isSome_some, and_true, List.map_cons, List.map_nil, List.mem_singleton, Option.some.injEq]
      constructor
      · rintro (h | h)
        · exact .inl h
        · exact .inr h.symm
      · rintro (h | h)
        · exact .inl h
        · exact .inr h.symm
theorem seen_next (hG : G.Ok) (hw : w.TidyF ρ) (hs : w.Seen) (T : Takes ρ w c a r p q) {W1 : World G} (e1 : W1.runs = w.runs)
    (hT : TablesGrow w W1) {v : ℕ → Pair} (hv : ¬ Draws a → v = a.own.2) (μ : Mode G Id) : (W1.settle μ c (heard a r p v) q).2.Seen := by
  obtain ⟨sf1, sf2, sf3, sf4⟩ := settle_form μ (W := W1) (c := c) (b := heard a r p v) q
  obtain ⟨fs, fd, fo⟩ := finish_fields W1 (heard a r p v) q
  have f := hw.runs c a T.get
  obtain ⟨s, k, bd, hk, h0, hl, hq, hc⟩ := T.step
  have hll := log_length hw T.get h0
  have akept : a.result = none := by
    rcases e : a.result with _ | κ
    · rfl
    · have := (f.kept κ).1 e; rw [h0] at this; cases this
  have hT2 : TablesGrow w (W1.settle μ c (heard a r p v) q).2 := by unfold TablesGrow; rw [sf2]; exact hT
  have hS : Swap w (W1.settle μ c (heard a r p v) q).2 c a (finish W1 (heard a r p v) q) :=
    ⟨T.get, by rw [sf1, e1], fs, by rw [fd]; rfl, fun hp => by rw [fd]; exact Transcript.rid_cons hp, hT2⟩
  have hd : (finish W1 (heard a r p v) q).transcript = ⟨a.transcript.task, r :: a.transcript.past⟩ := fd
  have hnamed : a.transcript.past ≠ [] → (finish W1 (heard a r p v) q).own.1.named = a.own.1.named := fun hp => by
    rw [fo]; simp only [heard, if_neg (fun e => hp (List.length_eq_zero_iff.1 e))]
  have fs' : (finish W1 (heard a r p v) q).party = a.party := fs
  intro x hx yy hy
  obtain ⟨c'', hc''⟩ := List.mem_iff_getElem?.1 hx
  rcases hS.get_iff.1 hc'' with ⟨-, rfl⟩ | ⟨hc', hx'⟩
  · have hown2 : (W1.settle μ c (heard a r p v) q).2.own (finish W1 (heard a r p v) q) = W1.own (heard a r p v) := by
      simp only [World.own, sf2, fd, fo, fs]
    have hyy : yy ∈ a.log ∨ ∃ s' : Outgoing G (PartyState G), yy = (s', s'.body (W1.own (heard a r p v))) := by
      cases q with
      | send s' k' =>
        simp only [finish, List.mem_cons] at hy
        rcases hy with h | h
        · exact .inr ⟨s', h⟩
        · exact .inl h
      | done κ => exact .inl hy
      | fail => exact .inl hy
      | ask x _ => exact x.elim
    rcases hyy with hy | ⟨s', rfl⟩
    · obtain ⟨m, hm⟩ := List.mem_iff_getElem?.1 (List.mem_reverse.2 hy)
      rw [hs a (List.mem_of_getElem? T.get) yy hy]
      have hml : m < a.log.length := by simpa using (List.getElem?_eq_some_iff.1 hm).1
      refine body_sight hG hw T.get hm (fun h1 => ?_) (fun h2 => ?_) fun h0 d x hx => ?_
      · have hp : a.transcript.past ≠ [] := by intro e; rw [e] at hll; simp at hll; omega
        obtain ⟨I0, e0, hl0⟩ := World.index_isSome_iff.1 (f.mate hp).2
        simp only [World.own, hnamed hp, hS.rid hp, e0, Option.bind_some, hT2.lookup hl0, fs']
      · have hp2 : 2 ≤ a.transcript.past.length := by omega
        have hv' : v = a.own.2 := hv (fun hd' => by unfold Draws at hd'; omega)
        refine ⟨?_, fun h0 => ?_⟩
        · show a.own.2 = (finish W1 (heard a r p v) q).own.2
          rw [fo, ← hv']; rfl
        · show a.own.1.received = (finish W1 (heard a r p v) q).own.1.received
          rw [fo]; simp only [heard, Task.hands_plain h0, if_neg (show a.transcript.past.length ≠ 1 by omega)]
      · show a.own.1.received d a.party x = (finish W1 (heard a r p v) q).own.1.received d a.party x
        rw [fo]
        exact (hands_keep h0 (.inl (hx.trans_le (place_le_of (by omega)))) _ _ _).symm
    · rw [hown2]
  · have f' := hw.runs c'' x hx'
    rw [hT2.own (fun I hI => ?_)]
    · exact hs x (List.mem_of_getElem? hx') yy hy
    · have hp : x.transcript.past ≠ [] := Transcript.rid_isSome.1 (by rw [hI]; rfl)
      obtain ⟨I0, e0, hl0⟩ := World.index_isSome_iff.1 (f'.mate hp).2
      rw [hI] at e0; cases e0; exact hl0
theorem grows_next (hw : w.TidyF ρ) {r : Broadcast G} {p : Private G} {q : PreCommit G (PrepResult G)} (T : Takes ρ w c a r p q)
    {W1 : World G} (e1 : W1.runs = w.runs) (e2 : W1.tags = w.tags) (e3 : W1.committed = w.committed) (hT : TablesGrow w W1)
    {v : ℕ → Pair} (hv : ¬ Draws a → v = a.own.2) (μ : Mode G Id) : w.Grows (W1.settle μ c (heard a r p v) q).2 := by
  obtain ⟨sf1, sf2, sf3, sf4⟩ := settle_form μ (W := W1) (c := c) (b := heard a r p v) q
  obtain ⟨fs, fd, fo⟩ := finish_fields W1 (heard a r p v) q
  have f := hw.runs c a T.get
  obtain ⟨s, k, bd, hk, h0, hl, hq, hc⟩ := T.step
  have hpre : w.committed <+: (W1.settle μ c (heard a r p v) q).2.committed := by
    rcases sf4 with ⟨hp, -⟩ | ⟨κ, I, v', -, -, -, hp⟩
    · rw [hp, e3]
    · rw [hp, e3]; exact List.prefix_append _ _
  refine grows_set T.get (by rw [sf1, e1]) (by rw [sf2]; exact hT.suffix) (by rw [sf3, e2]; exact List.suffix_append _ _)
    hpre ⟨fs, by rw [fd]; rfl,
      by rw [fd]; exact List.suffix_cons _ _, ?_, fun hp => ?_, fun h2 => ?_, fun hk' => ?_, fun hw' => by rw [hk] at hw'; cases hw'⟩
    fun h0 d j x hx => by rw [fo]; exact hands_keep h0 hx _ _ _
  · cases q with
    | send s' k' => exact List.suffix_cons _ _
    | _ => exact List.suffix_refl _
  · rw [fo]; simp only [heard, if_neg (fun e => hp (List.length_eq_zero_iff.1 e))]
  · have hv' : v = a.own.2 := hv (fun hd' => by unfold Draws at hd'; omega)
    rw [fo]
    exact ⟨fun h0 => by simp only [heard, Task.hands_plain h0, if_neg (show a.transcript.past.length ≠ 1 by omega)], hv'⟩
  · rcases e : a.result with _ | κ
    · rw [e] at hk'; simp at hk'
    · have := (f.kept κ).1 e; rw [h0] at this; cases this
theorem idle_next (hw : w.Idle) (T : Takes ρ w c a r p q) {W1 : World G} (e1 : W1.runs = w.runs) {v : ℕ → Pair} (μ : Mode G Id) :
    a.party ∉ G.corrupt ∧ (W1.settle μ c (heard a r p v) q).2.Idle := by
  obtain ⟨s, k, bd, hk, -⟩ := T.step
  have up : a.party ∉ G.corrupt := fun h => by rw [hw a (List.mem_of_getElem? T.get) h] at hk; cases hk
  refine ⟨up, fun x hx h => ?_⟩
  rw [(settle_form μ (W := W1) (c := c) (b := heard a r p v) q).1, e1] at hx
  rcases List.mem_or_eq_of_mem_set hx with hx | rfl
  · exact hw x hx h
  · exact absurd ((finish_fields W1 (heard a r p v) q).1 ▸ h) up
/-- A reply changes nothing, ends the run, or is taken. -/
theorem reply_cases (hw : w.TidyF ρ) (μ : Mode G Id) (c : ℕ) (r : Broadcast G) (p : Private G) : let w' := (answer ρ μ (.reply c r p) w).2
    w' = w ∨ (∃ a, w.runs[c]? = some a ∧ w' = { w with runs := w.runs.set c { a with wait := none } }) ∨
    ∃ a q, ∃ W1 : World G, ∃ v I, Takes ρ w c a r p q ∧ W1.runs = w.runs ∧ W1.tags = w.tags ∧ W1.committed = w.committed ∧
      (⟨a.transcript.task, r :: a.transcript.past⟩ : Transcript G).sid = some I ∧
      (W1.tables = w.tables ∧ (w.tables.lookup I).isSome ∨ w.tables.lookup I = none ∧ ∃ T, W1.tables = (I, T) :: w.tables) ∧
      (¬ Draws a → v = a.own.2) ∧ w' = (W1.settle μ c (heard a r p v) q).2 := by
  intro w'
  rcases hh : w.hears c r p with _ | (x | q)
  · exact .inl (congrArg (·.2) (answer_reply_none ρ μ w hh))
  · obtain ⟨a, ha⟩ := hears_inl hh
    exact .inr (.inl ⟨a, ha, congrArg (·.2) (answer_reply_word ρ μ w ha hh)⟩)
  · obtain ⟨a, T⟩ := takes_of_hears hw hh
    obtain ⟨I, hI⟩ : ∃ I, (⟨a.transcript.task, r :: a.transcript.past⟩ : Transcript G).sid = some I :=
      Option.isSome_iff_exists.1 (Transcript.rid_isSome.2 (List.cons_ne_nil _ _))
    obtain ⟨d1, d2, d3, d4⟩ := drawn_form μ (w := w) ⟨a.transcript.task, r :: a.transcript.past⟩ I hI
    exact .inr (.inr ⟨a, q, _, _, I, T, d1, d2, d3, hI, d4, fun hd => if_neg hd, congrArg (·.2) (answer_reply_id μ T.get hh)⟩)
theorem tablesGrow_of {W1 : World G} {I : SessionId G}
    (d4 : W1.tables = w.tables ∧ (w.tables.lookup I).isSome ∨ w.tables.lookup I = none ∧ ∃ T, W1.tables = (I, T) :: w.tables) : TablesGrow w W1 := by
  rcases d4 with ⟨e, -⟩ | ⟨hn, T0, e⟩
  exacts [.inl e, .inr ⟨I, T0, hn, e⟩]
variable {w' : World G}
theorem tidy_step (hw : w.TidyF ρ) (hi : w.Idle) (s : w.StepF ρ w') : w'.TidyF ρ ∧ w'.Idle := by
  cases s with
  | same => exact ⟨hw, hi⟩
  | begun ht hj hn => exact ⟨tidy_begun hw ht hj hn, idle_begun hi (mem_sdiff.1 hj).2⟩
  | quiet ha => exact ⟨tidy_quiet hw ha, idle_quiet hi⟩
  | @reply μ c r p pl =>
    rcases reply_cases hw μ c r p with e | ⟨a, ha, e⟩ | ⟨a, q, W1, v, I, T, d1, d2, d3, hI, d4, hv, e⟩ <;> rw [e]
    · exact ⟨hw, hi⟩
    · exact ⟨tidy_quiet hw ha, idle_quiet hi⟩
    obtain ⟨up, idle⟩ := idle_next hi T d1 (v := v) μ
    refine ⟨tidy_next hw T up pl d1 d2 d3 (tablesGrow_of d4) ⟨I, hI, ?_⟩ (fun J hJ => ?_) (fun hne => ?_) hv μ, idle⟩
    · rcases d4 with ⟨e, hl⟩ | ⟨hn, T0, e⟩
      · rw [e]; exact hl
      · rw [e]; simp [List.lookup]
    · rcases d4 with ⟨e, hl⟩ | ⟨hn, T0, e⟩ <;> rw [e] at hJ
      · exact .inl hJ
      · rcases List.mem_cons.1 hJ with rfl | hJ
        exacts [.inr hI, .inl hJ]
    · rcases d4 with ⟨e, -⟩ | ⟨hn, T0, e⟩
      · exact absurd e hne
      · by_contra hp
        obtain ⟨I0, e0, hl0⟩ := World.index_isSome_iff.1 ((hw.runs c a T.get).mate hp).2
        rw [Transcript.rid_cons hp] at hI
        obtain rfl : I0 = I := Option.some.inj (e0.symm.trans hI)
        rw [hn] at hl0; simp at hl0
theorem seen_step (hG : G.Ok) (hw : w.TidyF ρ) (hs : w.Seen) (s : w.StepF ρ w') : w'.Seen := by
  cases s with
  | same => exact hs
  | begun => exact seen_begun hs
  | quiet ha => exact seen_quiet hs ha
  | @reply μ c r p pl =>
    rcases reply_cases hw μ c r p with e | ⟨a, ha, e⟩ | ⟨a, q, W1, v, I, T, d1, d2, d3, hI, d4, hv, e⟩ <;> rw [e]
    exacts [hs, seen_quiet hs ha, seen_next hG hw hs T d1 (tablesGrow_of d4) hv μ]
theorem grows_step (hw : w.TidyF ρ) (s : w.StepF ρ w') : w.Grows w' := by
  cases s with
  | same => exact .refl w
  | begun => exact grows_begun
  | quiet ha => exact grows_quiet ha
  | @reply μ c r p pl =>
    rcases reply_cases hw μ c r p with e | ⟨a, ha, e⟩ | ⟨a, q, W1, v, I, T, d1, d2, d3, hI, d4, hv, e⟩ <;> rw [e]
    exacts [.refl w, grows_quiet ha, grows_next hw T d1 d2 d3 (tablesGrow_of d4) hv μ]
end MoulinHelped.Adaptive.Fallen
