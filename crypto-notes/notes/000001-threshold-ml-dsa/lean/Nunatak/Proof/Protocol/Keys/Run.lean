import Nunatak.Proof.Protocol.Keys.Prepare
/-! # The redraw commutes with every step, and the run keeps its law under the redraw -/
noncomputable section
namespace Nunatak.Protocol
variable [EarlyRule]
set_option linter.unusedSectionVars false
open Classical Finset Function Common
open LowerBounds.Exact (law)
open scoped BigOperators ENNReal

variable {M : EtaMac}

section Wf
theorem find_parts {st : State M} {j : ℕ} {t : AttemptRec M} {n : NonceRec} (hf : st.find j = some (t, n)) :
    st.attempts[j]? = some t ∧ st.nonces[t.nonce]? = some n := by
  simp only [State.find] at hf
  cases ht : st.attempts[j]? with
  | none => simp [ht] at hf
  | some t' =>
    cases hn : st.nonces[t'.nonce]? with
    | none => simp [ht, hn] at hf
    | some n' => simp [ht, hn] at hf; obtain ⟨rfl, rfl⟩ := hf; exact ⟨rfl, hn⟩

theorem wf_same {st : State M} {e e' : Extra M} (hw : Wf (st, e)) (he : e'.batchOf = e.batchOf) : Wf (st, e') :=
  ⟨hw.1, he ▸ hw.2.1, he ▸ hw.2.2⟩

theorem wf_put {st : State M} {e e' : Extra M} (hw : Wf (st, e)) {j : ℕ} {t : AttemptRec M} {n : NonceRec}
    (hf : st.find j = some (t, n)) (t' : AttemptRec M) (n' : NonceRec) (more : Log) (h1 : t'.nonce = t.nonce)
    (h2 : t'.batch = t.batch) (h3 : n'.roles = n.roles) (he : e'.batchOf = e.batchOf) :
    Wf (st.put j t' n' more, e') := by
  obtain ⟨ht, hn⟩ := find_parts hf
  have hlen : t.nonce < st.nonces.length := (List.getElem?_eq_some_iff.1 hn).1
  have hw1 : e.batchOf.length = st.attempts.length := hw.2.1
  refine ⟨fun i ti hi => ?_, ?_, ?_⟩
  · simp only [State.put, List.getElem?_set] at hi ⊢
    split_ifs at hi with hji
    · cases hi
      refine ⟨n', ?_, ?_⟩
      · rw [h1, if_pos rfl, if_pos hlen]
      · rw [h3, h2]; obtain ⟨n0, h0, hr⟩ := hw.1 j t ht; rw [hn] at h0; cases h0; exact hr
    · obtain ⟨n0, h0, hr⟩ := hw.1 i ti hi
      by_cases hti : t'.nonce = ti.nonce
      · rw [if_pos hti, if_pos (by rw [h1]; exact hlen)]
        refine ⟨n', rfl, ?_⟩
        rw [h1] at hti; rw [← hti, hn] at h0; cases h0; rw [h3, hr]
      · rw [if_neg hti]; exact ⟨n0, h0, hr⟩
  · simp only [State.put, List.length_set, he]; exact hw1
  · intro i b hb; rw [he] at hb; simpa [State.put] using hw.2.2 i b hb

theorem wf_addNonce {st : State M} {e e' : Extra M} (hw : Wf (st, e)) (nn : NonceRec) (he : e'.batchOf = e.batchOf) :
    Wf ({ st with nonces := st.nonces ++ [nn] }, e') := by
  refine ⟨fun i ti hi => ?_, he ▸ hw.2.1, he ▸ hw.2.2⟩
  obtain ⟨n0, h0, hr⟩ := hw.1 i ti hi
  exact ⟨n0, by simp [List.getElem?_append_left (List.getElem?_eq_some_iff.1 h0).1, h0], hr⟩

theorem wf_endSession {st : State M} {e e' : Extra M} (hw : Wf (st, e)) (p : Party) (he : e'.batchOf = e.batchOf) :
    Wf (st.endSession p, e') := by
  refine ⟨fun j t ht => ?_, he ▸ hw.2.1, he ▸ hw.2.2⟩
  obtain ⟨n, hn, hr⟩ := hw.1 j t ht
  exact ⟨n.endBy p, by simp only [State.endSession, List.getElem?_map, hn, Option.map_some], hr⟩

theorem wf_abort {st : State M} {e : Extra M} (hw : Wf (st, e)) (c' : Corruption) (roles : Roles) (i : Signer) :
    Wf (st.abort c' roles i, e) := by
  unfold State.abort
  split
  · exact hw
  · exact wf_endSession hw _ rfl

variable (W : World) (c : Corruption) (a : Rho × Mat) (s : Pair) (piece : Party → ModPair)

theorem parties_wf_keeps (x : Ask M) (hx : x.Keeps) (st : State M) (e e' : Extra M) (hw : Wf (st, e))
    (he : e'.batchOf = e.batchOf) :
    Leaves (fun r : Two W.R Ask.Reply (.inr x) × State M => Wf (r.2, e')) (parties W c a s piece (.inr x) st) := by
  cases x <;> try exact absurd hx id
  all_goals simp only [parties]
  all_goals repeat' (first
    | split
    | exact keys_leaves_pure (wf_same hw he)
    | exact keys_leaves_pure (wf_put hw (by assumption) _ _ _ (by rfl) (by rfl) (by rfl) he)
    | exact keys_leaves_pure (wf_addNonce hw _ he)
    | refine keys_leaves_bind _ fun _ => ?_
    | exact keys_leaves_map _ fun _ => wf_same hw he
    | exact keys_leaves_pure (wf_abort (wf_same hw he) _ _ _)
    | exact keys_leaves_pure (wf_abort (wf_put hw (by assumption) _ _ _ (by rfl) (by rfl) (by rfl) he) _ _ _)
    | exact keys_leaves_pure (wf_endSession hw _ he))

theorem partiesI_wf_keeps (x : Ask M) (hx : x.Keeps) (st : State M) (e e' : Extra M) (hw : Wf (st, e))
    (he : e'.batchOf = e.batchOf) :
    Leaves (fun r : Two W.R Ask.Reply (.inr x) × State M => Wf (r.2, e')) (partiesI W c a s piece (.inr x) st) := by
  simp only [partiesI]
  split
  · rename_i h
    cases x <;> simp only [refuse, Option.map_eq_some_iff, reduceCtorEq] at h
    all_goals (obtain ⟨⟨t, n⟩, hf, rfl⟩ := h
               first
                | exact keys_leaves_pure (wf_endSession hw _ he)
                | (refine keys_leaves_pure (wf_endSession (wf_put hw hf _ _ _ ?_ ?_ ?_ rfl) _ he) <;> rfl))
  · exact parties_wf_keeps W c a s piece x hx st e e' hw he
theorem wf_addBatch {st : State M} {e e' : Extra M} (hw : Wf (st, e)) (bb : BatchRec) (he : e'.batchOf = e.batchOf) :
    Wf ({ st with batches := st.batches ++ [bb] }, e') := by
  refine ⟨hw.1, he ▸ hw.2.1, fun j b hb => ?_⟩
  rw [he] at hb
  have : b < st.batches.length := hw.2.2 j b hb
  simp only [List.length_append, List.length_singleton]; omega

theorem wf_addAttempt {st : State M} {e : Extra M} (hw : Wf (st, e)) {b k : ℕ} {bb : BatchRec} {n : NonceRec}
    (hb : st.batches[b]? = some bb) (hn : st.nonces[k]? = some n) (hr : bb.roles = n.roles) (t : AttemptRec M)
    (h1 : t.nonce = k) (h2 : t.batch = bb) (recs : List (Rec M)) :
    Wf ({ st with attempts := st.attempts ++ [t] }, ⟨e.batchOf ++ [b], recs⟩) := by
  have hw1 : e.batchOf.length = st.attempts.length := hw.2.1
  refine ⟨fun i ti hi => ?_, ?_, fun i b' hb' => ?_⟩
  · simp only [List.getElem?_append] at hi
    split_ifs at hi with hlt
    · exact hw.1 i ti hi
    · have : i - st.attempts.length = 0 := by
        by_contra h; simp [h] at hi
      simp only [this, List.getElem?_cons_zero, Option.some.injEq] at hi
      subst hi
      exact ⟨n, by rw [h1]; exact hn, by rw [h2, hr]⟩
  · simp [hw1]
  · simp only [List.getElem?_append] at hb'
    split_ifs at hb' with hlt
    · exact hw.2.2 i b' hb'
    · have : i - e.batchOf.length = 0 := by
        by_contra h; simp [h] at hb'
      simp only [this, List.getElem?_cons_zero, Option.some.injEq] at hb'
      subst hb'
      exact (List.getElem?_eq_some_iff.1 hb).1

variable (H : Bytes → Out) (E : Rho → Mat)

theorem hostIX_wf (x : Empty ⊕ Ask M) (u : State M × Extra M) (hw : Wf u) :
    ∀ r ∈ (hostIX H E c a s piece x u).support, Wf r.2 := by
  obtain ⟨st, e⟩ := u
  rcases x with y | x
  · exact y.elim
  refine mem_law_of_leaves (leaves_of_map ?_)
  by_cases hx : x.Keeps
  · exact partiesI_wf_keeps (PW H E) c a s piece x hx st e _ hw (book_batchOf hx st e)
  cases x with
  | batch roles keys tags =>
    simp only [partiesI, falseRec, refuse, parties]
    exact keys_leaves_bind _ fun K => keys_leaves_pure (wf_addBatch hw _ rfl)
  | prepare b k P eta keys tags =>
    simp only [partiesI, falseRec, refuse, parties]
    cases hb : st.batches[b]? with
    | none => exact keys_leaves_pure (wf_same hw (by simp [book, hb]))
    | some bb =>
      cases hn : st.nonces[k]? with
      | none => exact keys_leaves_pure (wf_same hw (by simp [book, hb, hn]))
      | some n =>
        simp only
        by_cases hr : bb.roles = n.roles
        · simp only [hr, if_true]
          refine keys_leaves_bind _ fun p => keys_leaves_bind _ fun eu => keys_leaves_bind _ fun K => keys_leaves_pure ?_
          have hbook : book c a.2 piece (.prepare b k P eta keys tags) st e = ⟨e.batchOf ++ [b], [] ++ e.records⟩ := by
            simp [book, falseRec, hb, hn, hr]
          simp only [hbook]
          exact wf_addAttempt hw hb hn hr _ rfl rfl _
        · simp only [hr, if_false]
          exact keys_leaves_pure (wf_same hw (by simp [book, hb, hn, hr]))
  | _ => exact absurd trivial hx
end Wf
section Defer
variable (H : Bytes → Out) (E : Rho → Mat) (c : Corruption) (a : Rho × Mat) (s : Pair) (piece : Party → ModPair)

theorem redraw_step (x : Empty ⊕ Ask M) (u : State M × Extra M) (hw : Wf u) :
    (redraw c a.2 piece u).bind (hostIX H E c a s piece x) =
      (hostIX H E c a s piece x u).bind fun r => (redraw c a.2 piece r.2).map fun t => (r.1, t) := by
  rcases x with y | x
  · exact y.elim
  by_cases hx : x.Keeps
  · exact redraw_keeps H E c a s piece x hx u hw
  cases x with
  | batch roles keys tags => exact redraw_batch H E c a s piece roles keys tags u hw
  | prepare b k P eta keys tags => exact redraw_prepare H E c a s piece b k P eta keys tags u hw
  | _ => exact absurd trivial hx

/-- The empty start. -/
def start0 : State M × Extra M := (⟨[], [], [], []⟩, ⟨[], []⟩)

theorem wf_start0 : Wf (start0 (M := M)) := ⟨fun j t h => by simp [start0] at h, rfl, fun j b h => by simp [start0] at h⟩

theorem redraw_start0 : redraw c a.2 piece (start0 (M := M)) = PMF.pure start0 := by
  simp [redraw, listUnif, start0, shiftState, PMF.pure_map]

/-- **The run's end keeps its law under the redraw.** -/
theorem lawWith_redraw {α : Type} (p : Prog (Empty ⊕ Ask M) (PReply M) α) :
    lawWith (hostIX H E c a s piece) p start0 =
      (lawWith (hostIX H E c a s piece) p start0).bind fun r => (redraw c a.2 piece r.2).map fun t => (r.1, t) := by
  have h := lawWith_defer (redraw c a.2 piece) (Inv := Wf) (fun x u hw => redraw_step H E c a s piece x u hw)
    (fun x u hw => hostIX_wf c a s piece H E x u hw) p wf_start0
  rwa [redraw_start0, PMF.pure_bind] at h
end Defer
end Nunatak.Protocol
