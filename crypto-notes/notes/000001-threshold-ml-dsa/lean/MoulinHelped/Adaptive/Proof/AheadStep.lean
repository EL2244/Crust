import MoulinHelped.Adaptive.Proof.AheadRules
/-! # Late draws against one draw for each session: the moves -/
open Moulin.Proof.Box MoulinMajority.IdealSigner
noncomputable section
open MoulinMajority
namespace MoulinHelped.Adaptive
open Classical Finset Function Shared.Games Moulin.Proof Common Common.Hop
open MoulinMajority.Check (back back_none)
open scoped ENNReal
variable {G : Setup} {g : Oracles} [Bad] (F D : Finset (Party G)) {w : World G} {I : SessionId G} {k c : ℕ} {a b : PrepRun G}
  {γ : Traces G}

omit [Bad] in
theorem ahead_after_last (d : Transcript G) : d.afterCommit.past.getLast? = d.past.getLast? ∨ d.past = [] := by
  unfold Transcript.afterCommit
  split_ifs
  · exact .inl rfl
  · rw [List.getLast?_reverse, ← List.head?_reverse (l := d.past), ← List.reverse_eq_nil_iff]
    cases d.past.reverse with
    | nil => exact .inr rfl
    | cons x l => exact .inl rfl
theorem late_leads_commit (κ₀ : PrepResult G) (ok : a.transcript.task.Ok) (hI : a.transcript.sid = some I) (hk : back w.tables I = some k)
    (ha : a ∈ w.runs) (res : a.result.isSome) (low : κ₀.Low) : LateLeads g (fun s n ν κ => LateUnread γ w s n ν κ ∧ PartRedrawn ν k (.wide a.party) ∧
        ∀ b ∈ s.runs, b.party = a.party → ∃ y, w.committed[b.own.1]? = some y ∧ y.1 ≠ I)
      (w.commit (Sim.lateMode F D) a κ₀) (w.commit (Sim.modeAt F D) a κ₀) fun y => LateUnread γ y.2 := by
  rw [pass_eq (h := hI), pass_eq (h := hI)]
  refine LateLeads.bind (mid := fun w' s n ν κ => (w'.tables = w.tables ∧ w'.runs = w.runs ∧ I ∈ w'.committed.map (·.1) ∧ w.committed <+: w'.committed) ∧
    LateUnread γ w' s n ν κ ∧ PartRedrawn ν k (.wide a.party) ∧ ∀ b ∈ s.runs, b.party = a.party → ∃ y, w.committed[b.own.1]? = some y ∧ y.1 ≠ I) ?_
      fun w' => LateLeads.given (fun _ _ _ _ h => h.1) fun ⟨h1, h2, h3, h4⟩ => ?_
  · unfold World.firstAt
    split_ifs with q
    · exact .pure fun _ _ _ _ h => ⟨⟨rfl, rfl, (ahead_lookup _ _).1 q, List.prefix_rfl⟩, h⟩
    · refine LateLeads.map _ fun s n l ν κ h Φ Φ' H => late_leads_first F D κ₀ hI hk (fun z => q ((ahead_lookup _ _).2 z)) a.party _ s n l ν κ h Φ Φ'
        fun v s n l ν κ h => H v s n l ν κ ⟨⟨rfl, rfl, by simp, List.prefix_append ..⟩, h⟩
  · have lt : (w'.committed.map (·.1)).idxOf I < w'.committed.length := by simpa using List.idxOf_lt_length_of_mem h3
    have hy : w'.committed[(w'.entryAt I a κ₀).runNo]? = some (I, (w'.committed[(w'.committed.map (·.1)).idxOf I]'lt).2) := by
      have := List.getElem_idxOf (List.idxOf_lt_length_of_mem h3)
      rw [List.getElem_map] at this
      exact (List.getElem?_eq_getElem lt).trans (congrArg some (Prod.ext this rfl))
    refine LateLeads.map _ ((late_leads_enter F D hy (h1 ▸ hk) ⟨a, h2 ▸ ha, rfl, hI, res⟩ (ahead_kind ok)
      ⟨a, h2 ▸ ha, rfl, res, ?_, _, hy, hI⟩ low).weaken fun _ _ _ _ h => ⟨h.2.1, h.2.2.1, fun b hb e z => ?_⟩)
    · exact ((ahead_after_last a.transcript).resolve_right fun z => by simp [Transcript.sid, z] at hI).symm
    · obtain ⟨y, q, ne⟩ := h.2.2.2 b hb e
      obtain ⟨t, h4⟩ := h4
      have q' : w'.committed[b.own.1]? = some y := by rw [← h4, List.getElem?_append_left (List.getElem?_eq_some_iff.1 q).1, q]
      exact ne (congrArg (·.1) (Option.some.inj (q'.symm.trans (z ▸ hy))))
theorem late_leads_settle (hb : w.runs[c]? = some b) (res : b.result = none) (hw : b.wait = none) (hI : b.transcript.sid = some I)
    (p : PreCommit G (PrepResult G)) (low : p.Results PrepResult.Low) :
    LateLeads g (LateUnread γ w) (w.settle (Sim.lateMode F D) c b p) (w.settle (Sim.modeAt F D) c b p) fun y => LateUnread γ y.2 := by
  refine LateLeads.given (fun _ _ _ _ h => h.fair) fun fair => ?_
  have f := fair c b hb
  cases p with
  | ask x _ => exact x.elim
  | fail => exact .pure fun _ _ _ _ h => h.set hb ⟨rfl, rfl, List.suffix_rfl, id⟩ f _
  | send s k =>
    refine .pure fun _ _ _ _ h => ?_
    refine LateUnread.set h hb ?_ ?_ _
    exacts [⟨rfl, rfl, List.suffix_rfl, id⟩, ⟨f.1, f.2, f.3, fun _ => res, fun _ z => Option.some.inj z ▸ low⟩]
  | done κ₀ =>
    obtain ⟨k, hk⟩ := Option.ne_none_iff_exists'.1 fun z => back_none.1 z (f.3 I hI)
    rw [settle_done, settle_done]
    have hc : c < w.runs.length := (List.getElem?_eq_some_iff.1 hb).1
    refine LateLeads.weaken (late_leads_commit F D (w := { w with runs := w.runs.set c { b with result := some κ₀ } })
      (a := { b with result := some κ₀ }) κ₀ f.1.1 hI hk (List.mem_of_getElem? (i := c) (by simp [hc])) rfl low) fun _ _ _ _ h => ?_
    have new : ¬ w.HasRead γ.R I (.wide b.party) := by
      rintro ⟨x, hx, e, s, r⟩
      obtain ⟨i, hi⟩ := List.getElem?_of_mem hx
      rw [fair.one hb hi e hI s, res] at r
      cases r
    refine ⟨?_, h.fresh I k _ hk new, fun x hx e => ?_⟩
    · refine LateUnread.set h hb ?_ ?_ _
      exacts [⟨rfl, rfl, List.suffix_rfl, fun _ => rfl⟩, ⟨f.1, f.2, f.3, fun z => by simp [hw] at z, f.5⟩]
    · obtain ⟨z, hz, e', r, -, y, hy, s⟩ := h.spare.ticket x hx
      exact ⟨y, hy, fun q => new ⟨z, hz, e'.trans e, q ▸ s, r⟩⟩
theorem ahead_settle_set {m : Type → Type 1} [Monad m] (μ : Mode G m) (p : PreCommit G (PrepResult G)) :
    w.settle μ c b p = World.settle { w with runs := w.runs.set c b } μ c b p := by
  cases p <;> simp only [World.settle, List.set_set]
theorem ahead_hears {r p f} (ha : w.runs[c]? = some a) (h : w.hears c r p = some (.inr f)) :
    (∃ k l, a.wait = some k ∧ f = k r l) ∧ (a.transcript.past = [] → r.nonces a.party = .inl c) := by
  simp only [World.hears, ha, Option.bind_eq_bind, Option.bind_some] at h
  obtain ⟨y, hy, h⟩ := Option.bind_eq_some_iff.1 h
  refine ⟨?_, fun z => ?_⟩
  · obtain rfl : y = .inr f := by
      split_ifs at h
      · cases h
      · exact Option.some.inj h
    simp only [Run.take, Option.bind_eq_bind] at hy
    obtain ⟨k, hk, hy⟩ := Option.bind_eq_some_iff.1 hy
    obtain ⟨z, -, hy⟩ := Option.bind_eq_some_iff.1 hy
    have hy := Option.some.inj hy
    refine ⟨k, if z.1.spread then p.received false else r.list, hk, ?_⟩
    have elim {o : Option (Party G)} {x : PreCommit G (PrepResult G)}
        (e : o.elim (.inr x) (fun j => .inl (Response.complaint j)) = (.inr f : Response G ⊕ _)) : f = x := by
      cases o <;> cases e; rfl
    split_ifs at hy ⊢ <;> exact elim hy
  · by_contra q
    rw [if_pos ⟨by rw [z]; rfl, fun t => q t.1⟩] at h
    cases h
theorem late_leads_answer (x : Move G) (hx : ∀ j t, x ≠ .start j t) (h₁ : ∀ c ts m, x ≠ .online (.sign c ts m))
    (h₂ : ∀ c ts m y, x ≠ .online (.fastSign c ts m y)) (h₃ : ∀ c r y, x ≠ .online (.fastNext c r y)) :
    LateLeads g (LateUnread γ w) (answer Task.plan (Sim.lateMode F D) x w) (answer Task.plan (Sim.modeAt F D) x w) fun y => LateUnread γ y.2 := by
  refine LateLeads.given (fun _ _ _ _ h => h.fair) fun fair => ?_
  have stop {a : PrepRun G} {c} (ha : w.runs[c]? = some a) (s n ν κ) (h : LateUnread γ w s n ν κ) :
      LateUnread γ { w with runs := w.runs.set c { a with wait := none } } s n ν κ := by
    have f := fair c a ha
    refine LateUnread.set h ha ?_ ?_ _
    exacts [⟨rfl, rfl, List.suffix_rfl, id⟩, ⟨f.1, f.2, f.3, nofun, nofun⟩]
  cases x with
  | start j t => exact absurd rfl (hx j t)
  | look => exact .pure fun _ _ _ _ => id
  | online x =>
    have h₂ (c ts m y) : x ≠ .fastSign c ts m y := fun e => h₂ c ts m y (by rw [e])
    have h₃ (c r y) : x ≠ .fastNext c r y := fun e => h₃ c r y (by rw [e])
    exact LateLeads.map _ (LateLeads.par (@notesPar_answer G g (Bad.of F) D x h₂ h₃) fun s n l _ _ h r hr e =>
      h.alike e (@Unspent.answer G _ _ _ g (Bad.of F) D n l h.spare x (fun c ts m e => h₁ c ts m (by rw [e])) h₂ h₃ r hr))
  | abort c =>
    rw [answer_stop, answer_stop]
    rcases ha : w.runs[c]? with _ | a
    · exact .pure fun _ _ _ _ => id
    · exact .pure (stop ha)
  | reply c r p =>
    rcases hh : w.hears c r p with _ | (z | f)
    · rw [answer_reply_none _ _ w hh, answer_reply_none _ _ w hh]; exact .pure fun _ _ _ _ => id
    · obtain ⟨a, ha⟩ := hears_run hh
      rw [answer_reply_word _ _ w ha hh, answer_reply_word _ _ w ha hh]; exact .pure (stop ha)
    obtain ⟨a, ha⟩ := hears_run hh
    obtain ⟨⟨k₀, l₀, hw, rfl⟩, hn⟩ := ahead_hears ha hh
    have fa := fair c a ha
    rw [answer_reply _ _ w ha hh, answer_reply _ _ w ha hh]
    obtain ⟨I, hI⟩ : ∃ I, (⟨a.transcript.task, r :: a.transcript.past⟩ : Transcript G).sid = some I := by
      simp [Transcript.sid, List.getLast?_cons]
    refine LateLeads.bind (mid := fun w₁ s n ν κ => (w₁.runs = w.runs ∧ I ∈ w₁.tables.map (·.1)) ∧ LateUnread γ w₁ s n ν κ) ?_
      fun w₁ => LateLeads.given (P := (w₁.runs = w.runs ∧ I ∈ w₁.tables.map (·.1)) ∧ w₁.Nonced) (fun _ _ _ _ h => ⟨h.1, h.2.fair⟩) fun ⟨⟨h1, h2⟩, fair₁⟩ => ?_
    · simp only [World.drawn, hI]
      split_ifs with q
      · exact .pure fun _ _ _ _ h => ⟨⟨rfl, (ahead_lookup _ _).1 q⟩, h⟩
      · exact LateLeads.map _ fun s n l ν κ h Φ Φ' H => late_leads_table F D (I := I) w s n l ν κ h Φ Φ'
          fun v s n l ν κ h => H v s n l ν κ ⟨⟨rfl, by simp⟩, h⟩
    have ha₁ : w₁.runs[c]? = some a := h1 ▸ ha
    have hc : c < w₁.runs.length := (List.getElem?_eq_some_iff.1 ha₁).1
    have go (v s n ν κ) (h : LateUnread γ w₁ s n ν κ) : LateUnread γ { w₁ with runs := w₁.runs.set c (heard a r p v) } s n ν κ := by
      refine LateUnread.set (b := heard a r p v) h ha₁ ⟨rfl, rfl, List.suffix_cons _ _, id⟩ ⟨fa.1, fun r' hr' => ?_, fun J hJ => ?_, nofun, nofun⟩ _
      · by_cases z : a.transcript.past = []
        · obtain rfl : r = r' := by simpa [heard, z] using hr'
          exact hn z
        · exact fa.2 r' (by rwa [show (heard a r p v).transcript.past = [r] ++ a.transcript.past from rfl, List.getLast?_append_of_ne_nil _ z] at hr')
      · obtain rfl : I = J := Option.some.inj (hI.symm.trans hJ)
        exact h2
    refine LateLeads.bind (mid := fun v => LateUnread γ { w₁ with runs := w₁.runs.set c (heard a r p v) }) ?_ fun v => ?_
    · split_ifs with dr
      · obtain ⟨k, hk⟩ := Option.ne_none_iff_exists'.1 fun z => back_none.1 z h2
        have n0 : a.transcript.past ≠ [] := fun z => by simp [Draws, z] at dr
        have sa : a.transcript.sid = some I := (rid_stays (d := a.transcript) (d' := ⟨a.transcript.task, r :: a.transcript.past⟩) rfl (List.suffix_cons _ _) n0).symm.trans hI
        refine (late_leads_dither F D (a := took a r) fa.1.1 dr.2.1 hI hk ?_ go (fun _ => rfl) fun v =>
          ⟨heard a r p v, List.mem_of_getElem? (i := c) (by simp [hc]), rfl, hI, by simp [heard, dr.1]⟩).weaken fun _ _ _ _ h => h.2
        rintro ⟨x, hx, e, s, l⟩
        obtain ⟨i, hi⟩ := List.getElem?_of_mem hx
        rw [fair₁.one ha₁ hi e sa s, dr.1] at l
        omega
      · exact .pure fun s n ν κ h => go _ s n ν κ h.2
    · rw [ahead_settle_set (Sim.lateMode F D), ahead_settle_set (Sim.modeAt F D)]
      exact late_leads_settle F D (b := heard a r p v) (by simp [hc]) (fa.4 (by rw [hw]; rfl)) rfl hI _ (fa.5 k₀ hw r l₀)
theorem late_leads_begin (j : Party G) (t : Task G) :
    LateLeads g (LateUnread γ w) (begin (Sim.lateMode F D) j t w) (begin (Sim.modeAt F D) j t w) fun y => LateUnread γ y.2 := by
  unfold begin
  refine LateLeads.bind (mid := fun _ => LateUnread γ w) (LateLeads.par (fun s => NotesPar.pure _) fun _ _ _ _ _ h r hr _ => ?_) fun b => ?_
  · obtain rfl := (PMF.mem_support_pure_iff _ _).1 hr
    exact h
  split_ifs with q
  · have more (s n ν κ) (h : LateUnread γ w s n ν κ) :
        LateUnread γ { w with runs := w.runs ++ [⟨j, ⟨t, []⟩, (⟨fun _ => none, 0, ∅⟩, 0), [], none, none⟩] } s n ν κ := by
      refine h.goes (fun i x hx => ?_) rfl rfl fun x hx => ⟨x, List.mem_append_left _ hx, rfl, rfl, List.suffix_rfl, id⟩
      by_cases lt : i < w.runs.length
      · have f := h.fair i x (by rwa [List.getElem?_append_left lt] at hx)
        exact ⟨f.1, f.2, f.3, f.4, f.5⟩
      · have := List.mem_of_getElem? (by rwa [List.getElem?_append_right (not_lt.1 lt)] at hx : ([_] : List (PrepRun G))[i - w.runs.length]? = some x)
        obtain rfl := List.mem_singleton.1 this
        exact ⟨⟨q.1, (mem_sdiff.1 q.2.1).1⟩, nofun, nofun, nofun, nofun⟩
    refine .pure fun s n ν κ h => ?_
    refine LateUnread.set (more s n ν κ h) List.getElem?_concat_length ?_ ?_ _
    exacts [⟨rfl, rfl, List.suffix_rfl, id⟩, ⟨⟨q.1, (mem_sdiff.1 q.2.1).1⟩, nofun, nofun, fun _ => rfl,
      fun _ z => Option.some.inj z ▸ low_party q.1 j⟩]
  · exact .pure fun _ _ _ _ => id
end MoulinHelped.Adaptive
