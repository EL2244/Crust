import Nunatak.Proof.Protocol.Keys.Count
/-! # A new record is fresh and blocked, and the invariant of the counts -/
noncomputable section
namespace Nunatak.Protocol
variable [EarlyRule]
set_option linter.unusedSectionVars false
open Classical Finset Function Common
open scoped BigOperators ENNReal

variable {M : EtaMac}

section NewRec
variable (W : World) (c : Corruption) (a : Rho × Mat) (s : Pair) (piece : Party → ModPair)

theorem put_get {st : State M} {j : ℕ} {t : AttemptRec M} {n : NonceRec} (hf : st.find j = some (t, n))
    (t' : AttemptRec M) (n' : NonceRec) (more : Log) (h1 : t'.nonce = t.nonce) :
    (st.put j t' n' more).attempts[j]? = some t' ∧ (st.put j t' n' more).nonces[t'.nonce]? = some n' := by
  obtain ⟨ht, hn⟩ := find_parts hf
  have hlen : t.nonce < st.nonces.length := (List.getElem?_eq_some_iff.1 hn).1
  have hjlen : j < st.attempts.length := (List.getElem?_eq_some_iff.1 ht).1
  simp [State.put, hjlen, h1, hlen]

theorem endSession_get_of {st : State M} {k : ℕ} {n : NonceRec} (h : st.nonces[k]? = some n) (p : Party) :
    (st.endSession p).nonces[k]? = some (n.endBy p) := by
  simp only [State.endSession, List.getElem?_map, h, Option.map_some]

theorem endBy_spent_of {n : NonceRec} {p : Party} {i : Signer} (hp : n.roles (roleOf i) = p) (hl : n.live i ≠ none) :
    (n.endBy p).spent i = true := by
  show (if n.roles (roleOf i) = p ∧ n.live i ≠ none then true else n.spent i) = true
  rw [if_pos ⟨hp, hl⟩]

theorem endBy_live_self {n : NonceRec} {p : Party} {i : Signer} (hp : n.roles (roleOf i) = p) :
    (n.endBy p).live i = none := by
  show (if n.roles (roleOf i) = p then none else n.live i) = none
  rw [if_pos hp]

theorem hidden_of {st : State M} {e : Extra M} (hw : Wf (st, e)) {j : ℕ} {t : AttemptRec M} {n : NonceRec}
    (hf : st.find j = some (t, n)) : n.roles = t.batch.roles := hw.roles j t n hf

theorem partiesI_of_false {x : Ask M} {st : State M} {rec : Rec M} (hfr : falseRec c a.2 piece x st = some rec)
    {r0 : Ask.Reply x × State M} (hr0 : refuse x st = some r0) : partiesI W c a s piece (.inr x) st = pure r0 := by
  simp [partiesI, hfr, hr0]

/-- The new record's attempt is named by no earlier record of its kind. -/
def RecFresh (l : List (Rec M)) : Rec M → Prop
  | .eta j _ _ _ => j ∉ etaJs l
  | .vec j _ _ _ _ => j ∉ vecJs l

theorem mem_etaJs {l : List (Rec M)} {j : ℕ} (h : j ∈ etaJs l) : ∃ i e τ, Rec.eta j i e τ ∈ l := by
  simp only [etaJs, List.mem_filterMap] at h
  obtain ⟨r, hr, hj⟩ := h
  cases r with
  | eta j' i e τ => simp at hj; subst hj; exact ⟨i, e, τ, hr⟩
  | vec _ _ _ _ _ => exact absurd hj (by simp)

theorem mem_vecJs {l : List (Rec M)} {j : ℕ} (h : j ∈ vecJs l) : ∃ i ch v τ, Rec.vec j i ch v τ ∈ l := by
  simp only [vecJs, List.mem_filterMap] at h
  obtain ⟨r, hr, hj⟩ := h
  cases r with
  | vec j' i ch v τ => simp at hj; subst hj; exact ⟨i, ch, v, τ, hr⟩
  | eta _ _ _ _ => exact absurd hj (by simp)

theorem hiddenAt_inj {roles : Roles} {i i' : Signer} (h : hiddenAt c roles = some i) (h' : hiddenAt c roles = some i') :
    i = i' := by rw [h] at h'; exact Option.some.inj h'

/-- What a false value leaves: the step refuses it, and its record is sound, blocked and fresh. -/
theorem false_step {x : Ask M} {st : State M} {e e' : Extra M} (hw : Wf (st, e)) (he : e'.batchOf = e.batchOf)
    {rec : Rec M} (hfr : falseRec c a.2 piece x st = some rec)
    (hold : ∀ r ∈ e.records, RecOK c a.2 piece (st, e) r ∧ Block (st, e) r) :
    ∃ r0, refuse x st = some r0 ∧ RecOK c a.2 piece (r0.2, e') rec ∧ Block (r0.2, e') rec ∧ RecFresh e.records rec := by
  have hw1 : e.batchOf.length = st.attempts.length := hw.2.1
  cases x with
  | step2 j msg m =>
    simp only [falseRec] at hfr
    cases hf : st.find j with
    | none => simp [hf] at hfr
    | some tn =>
      obtain ⟨t, n⟩ := tn
      simp only [hf] at hfr
      split_ifs at hfr with hc
      cases hfr
      have hr := hidden_of hw hf
      have hh : hiddenAt c t.batch.roles = some 0 := (hiddenAt_eq_some0 _).2 (hr ▸ hc.1)
      obtain ⟨hg1, hg2⟩ := put_get hf { t with message := update t.message 1 (some msg) } (n.spend 1) [(msg, none)] rfl
      have hg2' := endSession_get_of hg2 (n.roles 2)
      refine ⟨(none, (st.put j { t with message := update t.message 1 (some msg) } (n.spend 1) [(msg, none)]).endSession
        (n.roles 2)), by simp [refuse, hf], ⟨_, _, hg1, hg2', hh, hc.2.2.2⟩, ⟨_, _, hg1, hg2', by simp⟩, ?_⟩
      intro hm
      obtain ⟨i', e'', τ', hin⟩ := mem_etaJs hm
      obtain ⟨⟨t0, n0, ht0, -, hi0, -⟩, ⟨t1, n1, ht1, -, hb⟩⟩ := hold _ hin
      obtain ⟨ht, -⟩ := find_parts hf
      rw [ht] at ht0 ht1; cases ht0; cases ht1
      have := hiddenAt_inj c hh hi0; subst this
      simp only [if_true] at hb
      exact hb hc.2.1
  | step3 j m =>
    simp only [falseRec] at hfr
    cases hf : st.find j with
    | none => simp [hf] at hfr
    | some tn =>
      obtain ⟨t, n⟩ := tn
      simp only [hf] at hfr
      split_ifs at hfr with hc
      cases hfr
      have hr := hidden_of hw hf
      have hh : hiddenAt c t.batch.roles = some 1 := (hiddenAt_eq_some1 _).2 (hr ▸ hc.1)
      obtain ⟨hg1, hg2⟩ := find_parts hf
      have hg2' := endSession_get_of hg2 (n.roles 1)
      refine ⟨(none, st.endSession (n.roles 1)), by simp [refuse, hf],
        ⟨_, _, hg1, hg2', hh, hc.2.2.2.2⟩, ⟨_, _, hg1, hg2', ?_⟩, ?_⟩
      · simp only [show (1 : Signer) ≠ 0 by decide, if_false]
        exact ⟨endBy_spent_of rfl (by rw [hc.2.2.1]; simp), hc.2.1⟩
      · intro hm
        obtain ⟨i', e'', τ', hin⟩ := mem_etaJs hm
        obtain ⟨⟨t0, n0, ht0, -, hi0, -⟩, ⟨t1, n1, ht1, hn1, hb⟩⟩ := hold _ hin
        obtain ⟨ht, hn⟩ := find_parts hf
        rw [ht] at ht0 ht1; cases ht0; cases ht1
        rw [hn] at hn1; cases hn1
        have := hiddenAt_inj c hh hi0; subst this
        simp only [show (1 : Signer) ≠ 0 by decide, if_false] at hb
        rw [hb.1] at hc; exact absurd hc.2.2.2.1 (by decide)
  | step4 j m =>
    simp only [falseRec] at hfr
    cases hf : st.find j with
    | none => simp [hf] at hfr
    | some tn =>
      obtain ⟨t, n⟩ := tn
      simp only [hf] at hfr
      cases hmsg : t.message 1 with
      | none => simp [hmsg] at hfr
      | some msg =>
        cases hch : t.challenge 1 with
        | none => simp [hmsg, hch] at hfr
        | some ch =>
          simp only [hmsg, hch] at hfr
          split_ifs at hfr with hc
          cases hfr
          have hr := hidden_of hw hf
          have hh : hiddenAt c t.batch.roles = some 0 := (hiddenAt_eq_some0 _).2 (hr ▸ hc.1)
          obtain ⟨ht, hn⟩ := find_parts hf
          have hj : j < e.batchOf.length := by rw [hw1]; exact (List.getElem?_eq_some_iff.1 ht).1
          have hbo : e.batchOf.getD j 0 < st.batches.length :=
            hw.2.2 j _ (by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj])
          have hg2' := endSession_get_of hn (n.roles 2)
          refine ⟨(none, st.endSession (n.roles 2)), by simp [refuse, hf],
            ⟨_, _, ht, hg2', hr, hh, ?_, ?_⟩, ⟨_, _, ht, hg2', ?_⟩, ?_⟩
          · simpa [responseAt, responsePiece, xi', NonceRec.endBy] using hc.2.2.2
          · rw [he]; exact hbo
          · simp only [if_true]
            exact ⟨endBy_spent_of rfl (by rw [hc.2.1]; simp), by simp [hmsg]⟩
          · intro hm
            obtain ⟨i', ch', v', τ', hin⟩ := mem_vecJs hm
            obtain ⟨⟨t0, n0, ht0, -, -, hi0, -⟩, ⟨t1, n1, ht1, hn1, hb⟩⟩ := hold _ hin
            rw [ht] at ht0 ht1; cases ht0; cases ht1
            rw [hn] at hn1; cases hn1
            have := hiddenAt_inj c hh hi0; subst this
            simp only [if_true] at hb
            rw [hb.1] at hc; exact absurd hc.2.2.1 (by decide)
  | step5 j m =>
    simp only [falseRec] at hfr
    cases hf : st.find j with
    | none => simp [hf] at hfr
    | some tn =>
      obtain ⟨t, n⟩ := tn
      simp only [hf] at hfr
      rcases m with _ | ⟨lo, psi, tag, u, mask⟩
      · simp at hfr
      cases hmsg : t.message 0 with
      | none => simp [hmsg] at hfr
      | some msg =>
        cases hch : t.challenge 0 with
        | none => simp [hmsg, hch] at hfr
        | some ch =>
          cases hhi : t.topHeard with
          | none => simp [hmsg, hch, hhi] at hfr
          | some hi =>
            simp only [hmsg, hch, hhi] at hfr
            split_ifs at hfr with hc
            cases hfr
            have hr := hidden_of hw hf
            have hh : hiddenAt c t.batch.roles = some 1 := (hiddenAt_eq_some1 _).2 (hr ▸ hc.1)
            obtain ⟨ht, hn⟩ := find_parts hf
            have hj : j < e.batchOf.length := by rw [hw1]; exact (List.getElem?_eq_some_iff.1 ht).1
            have hbo : e.batchOf.getD j 0 < st.batches.length :=
              hw.2.2 j _ (by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj])
            have hg2' := endSession_get_of hn (n.roles 1)
            refine ⟨(none, st.endSession (n.roles 1)), by simp [refuse, hf],
              ⟨_, _, ht, hg2', hr, hh, ?_, ?_⟩, ⟨_, _, ht, hg2', ?_⟩, ?_⟩
            · simpa [responseAt, responsePiece, xi', NonceRec.endBy] using hc.2.2.2
            · rw [he]; exact hbo
            · simp only [show (1 : Signer) ≠ 0 by decide, if_false]
              exact ⟨endBy_spent_of rfl (by rw [hc.2.1]; simp), by rw [endBy_live_self (n := n) (p := n.roles 1) (i := 0) rfl]; simp, by simp [hmsg]⟩
            · intro hm
              obtain ⟨i', ch', v', τ', hin⟩ := mem_vecJs hm
              obtain ⟨⟨t0, n0, ht0, -, -, hi0, -⟩, ⟨t1, n1, ht1, hn1, hb⟩⟩ := hold _ hin
              rw [ht] at ht0 ht1; cases ht0; cases ht1
              rw [hn] at hn1; cases hn1
              have := hiddenAt_inj c hh hi0; subst this
              simp only [show (1 : Signer) ≠ 0 by decide, if_false] at hb
              exact hb.2.1 hc.2.1
  | _ => simp [falseRec] at hfr
end NewRec
section Counts
variable (c : Corruption) (A : Mat) (piece : Party → ModPair)

/-- The invariant of the records. -/
def CInv (u : State M × Extra M) : Prop :=
  Wf u ∧ (∀ r ∈ u.2.records, RecOK c A piece u r ∧ Block u r) ∧ (etaJs u.2.records).Nodup ∧ (vecJs u.2.records).Nodup

theorem sum_recChance (l : List (Rec M)) :
    (l.map (recChance M)).sum = (etaJs l).length * (M.blocks / Fintype.card M.F) +
      (vecJs l).length * (1 / (q : ℝ≥0∞)) ^ 9 := by
  induction l with
  | nil => simp [etaJs, vecJs]
  | cons r l ih =>
    cases r with
    | eta j i e τ =>
      simp only [List.map_cons, List.sum_cons, ih, recChance, etaJs, vecJs, List.filterMap_cons, List.length_cons]
      push_cast; ring
    | vec j i ch v τ =>
      simp only [List.map_cons, List.sum_cons, ih, recChance, etaJs, vecJs, List.filterMap_cons, List.length_cons]
      push_cast; ring

theorem etaJs_le {u : State M × Extra M} (h : CInv c A piece u) : (etaJs u.2.records).length ≤ reqCount u.1 := by
  rw [← List.toFinset_card_of_nodup h.2.2.1]
  refine Finset.card_le_card fun j hj => ?_
  rw [List.mem_toFinset] at hj
  obtain ⟨i, e, τ, hin⟩ := mem_etaJs hj
  obtain ⟨-, ⟨t, n, ht, -, hb⟩⟩ := h.2.1 _ hin
  rw [Finset.mem_filter, Finset.mem_range]
  refine ⟨(List.getElem?_eq_some_iff.1 ht).1, t, ht, ?_⟩
  split_ifs at hb
  · exact Or.inr hb
  · exact Or.inl hb.2

theorem vecJs_le {u : State M × Extra M} (h : CInv c A piece u) : (vecJs u.2.records).length ≤ reqCount u.1 := by
  rw [← List.toFinset_card_of_nodup h.2.2.2]
  refine Finset.card_le_card fun j hj => ?_
  rw [List.mem_toFinset] at hj
  obtain ⟨i, ch, v, τ, hin⟩ := mem_vecJs hj
  obtain ⟨-, ⟨t, n, ht, -, hb⟩⟩ := h.2.1 _ hin
  rw [Finset.mem_filter, Finset.mem_range]
  refine ⟨(List.getElem?_eq_some_iff.1 ht).1, t, ht, ?_⟩
  split_ifs at hb
  · exact Or.inr hb.2
  · exact Or.inl hb.2.2
end Counts
section Step
variable (W : World) (c : Corruption) (a : Rho × Mat) (s : Pair) (piece : Party → ModPair)

theorem partiesI_mono (x : Ask M) (st : State M) :
    Leaves (fun r : Two W.R Ask.Reply (.inr x) × State M =>
      SMono st r.2 ∧ reqCount r.2 ≤ reqCount st + (Sum.elim (fun _ => false) Ask.isRequest (Sum.inr x : W.Q ⊕ Ask M)).toNat)
      (partiesI W c a s piece (.inr x) st) := by
  by_cases hx : x.Keeps
  · exact partiesI_mono_keeps W c a s piece x hx st
  cases x with
  | batch roles keys tags =>
    simp only [partiesI, falseRec, refuse, parties]
    exact keys_leaves_bind _ fun K => keys_leaves_pure ⟨smono_addBatch _ _, by simp [reqCount_addBatch]⟩
  | prepare b k P eta keys tags =>
    simp only [partiesI, falseRec, refuse, parties]
    cases hb : st.batches[b]? with
    | none => exact keys_leaves_pure ⟨smono_refl _, by simp⟩
    | some bb =>
      cases hn : st.nonces[k]? with
      | none => exact keys_leaves_pure ⟨smono_refl _, by simp⟩
      | some n =>
        simp only
        split_ifs
        · refine keys_leaves_bind _ fun p => keys_leaves_bind _ fun eu => keys_leaves_bind _ fun K => keys_leaves_pure ⟨smono_addAttempt _ _, ?_⟩
          rw [reqCount_addAttempt _ _ rfl]; simp
        · exact keys_leaves_pure ⟨smono_refl _, by simp⟩
  | _ => exact absurd trivial hx

variable (H : Bytes → Out) (E : Rho → Mat)

theorem mem_hostIX {x : Ask M} {u : State M × Extra M} {r : PReply M (.inr x) × State M × Extra M}
    (hr : r ∈ (hostIX H E c a s piece (.inr x) u).support) :
    ∃ r0 ∈ (LowerBounds.Exact.law (partiesI (PW H E) c a s piece (.inr x) u.1)).support,
      r = (r0.1, r0.2, book c a.2 piece x u.1 u.2) := by
  simp only [hostIX, partiesIX] at hr
  erw [LowerBounds.Exact.law_map, PMF.mem_support_map_iff] at hr
  obtain ⟨r0, h0, rfl⟩ := hr
  exact ⟨r0, h0, rfl⟩

theorem batchOf_book (x : Ask M) (st : State M) (e : Extra M) :
    ∀ j, j < e.batchOf.length → (book c a.2 piece x st e).batchOf.getD j 0 = e.batchOf.getD j 0 := by
  intro j hj
  cases x <;> try rfl
  rename_i b k _ _ _ _
  simp only [book]
  cases st.batches[b]? <;> cases st.nonces[k]? <;> simp only
  split_ifs
  · simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hj]
  · rfl

/-- **The records keep their invariant along a run, and there are at most as many of each kind as attempts with a
request.** -/
theorem cinv_step (N : ℕ) (x : Empty ⊕ Ask M) (u : State M × Extra M) (m : ℕ)
    (hm : (Sum.elim (fun _ => false) Ask.isRequest x).toNat ≤ m)
    (h : CInv c a.2 piece u ∧ reqCount u.1 + m ≤ N) :
    ∀ r ∈ (hostIX H E c a s piece x u).support,
      CInv c a.2 piece r.2 ∧ reqCount r.2.1 + (m - (Sum.elim (fun _ => false) Ask.isRequest x).toNat) ≤ N := by
  intro r hr
  rcases x with y | x
  · exact y.elim
  obtain ⟨st, e⟩ := u
  obtain ⟨⟨hw, hrec, hne, hnv⟩, hN⟩ := h
  have hwr := hostIX_wf c a s piece H E (.inr x) (st, e) hw r hr
  obtain ⟨r0, h0, rfl⟩ := mem_hostIX c a s piece H E hr
  obtain ⟨hsm, hreq⟩ := mem_law_of_leaves (partiesI_mono (PW H E) c a s piece x st) r0 h0
  have hpre := batchOf_book c a piece x st e
  have hl : e.batchOf.length = st.attempts.length := hw.2.1
  refine ⟨⟨hwr, ?_, ?_, ?_⟩, ?_⟩
  rotate_left 3
  · have hN' : reqCount st + m ≤ N := hN
    simp only [Sum.elim_inr] at hm hreq ⊢; omega
  all_goals
    have hbook : (book c a.2 piece x st e).records = (falseRec c a.2 piece x st).toList ++ e.records := rfl
  · intro r hr'
    rw [hbook] at hr'
    rcases List.mem_append.1 hr' with hnew | hold
    · cases hfr : falseRec c a.2 piece x st with
      | none => simp [hfr] at hnew
      | some rec =>
        simp only [hfr, Option.toList_some, List.mem_singleton] at hnew; subst hnew
        obtain ⟨r1, hr1, hok, hbl, -⟩ := false_step c a piece hw (e' := book c a.2 piece x st e)
          (by cases x <;> simp [falseRec] at hfr <;> rfl) hfr fun r hr => hrec r hr
        rw [partiesI_of_false (PW H E) c a s piece hfr hr1] at h0
        erw [LowerBounds.Exact.law_pure, PMF.support_pure, Set.mem_singleton_iff] at h0
        subst h0
        exact ⟨hok, hbl⟩
    · exact ⟨recOK_mono c a.2 piece (u := (st, e)) hsm hpre hl (hrec r hold).1, block_mono (u := (st, e)) hsm (hrec r hold).2⟩
  all_goals
    rw [hbook]
    cases hfr : falseRec c a.2 piece x st with
    | none => simpa using (by assumption)
    | some rec =>
      obtain ⟨r1, -, -, -, hfresh⟩ := false_step c a piece hw (e' := book c a.2 piece x st e)
        (by cases x <;> simp [falseRec] at hfr <;> rfl) hfr fun r hr => hrec r hr
      simp only [Option.toList_some, List.singleton_append]
      cases rec with
      | eta j i e' τ =>
        first
          | exact (show etaJs (Rec.eta j i e' τ :: e.records) = j :: etaJs e.records from rfl) ▸
              List.nodup_cons.2 ⟨hfresh, hne⟩
          | exact (show vecJs (Rec.eta j i e' τ :: e.records) = vecJs e.records from rfl) ▸ hnv
      | vec j i ch v τ =>
        first
          | exact (show vecJs (Rec.vec j i ch v τ :: e.records) = j :: vecJs e.records from rfl) ▸
              List.nodup_cons.2 ⟨hfresh, hnv⟩
          | exact (show etaJs (Rec.vec j i ch v τ :: e.records) = etaJs e.records from rfl) ▸ hne
end Step
end Nunatak.Protocol
