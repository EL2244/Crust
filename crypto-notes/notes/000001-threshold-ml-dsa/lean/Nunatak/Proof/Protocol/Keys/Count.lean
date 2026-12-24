import Nunatak.Proof.Protocol.Keys.Chance
/-! # At most one record of each kind for each attempt with a request

A step changes the state only forward: attempts keep their nonce, batch, values and keys, messages once taken stay, nonces
keep their pieces and roles, spent marks stay, and a spent nonce's live attempt only closes. -/
noncomputable section
namespace Nunatak.Protocol
variable [EarlyRule]
set_option linter.unusedSectionVars false
open Classical Finset Function Common
open scoped BigOperators ENNReal

variable {M : EtaMac}

section Mono
/-- A nonce moved forward. -/
def NMono (n n' : NonceRec) : Prop :=
  n'.X = n.X ∧ n'.g = n.g ∧ n'.roles = n.roles ∧ (∀ i, n.spent i = true → n'.spent i = true) ∧
    (n.spent 0 = true → n'.live 0 = n.live 0 ∨ n'.live 0 = none)

/-- An attempt moved forward. -/
def AMono (t t' : AttemptRec M) : Prop :=
  t'.nonce = t.nonce ∧ t'.batch = t.batch ∧ t'.eta = t.eta ∧ t'.P = t.P ∧ t'.key = t.key ∧
    ∀ f, t.message f ≠ none → t'.message f ≠ none

/-- A state moved forward. -/
def SMono (st st' : State M) : Prop :=
  st.batches.length ≤ st'.batches.length ∧
    (∀ (j : ℕ) (t : AttemptRec M), st.attempts[j]? = some t → ∃ t', st'.attempts[j]? = some t' ∧ AMono t t') ∧
    ∀ (k : ℕ) (n : NonceRec), st.nonces[k]? = some n → ∃ n', st'.nonces[k]? = some n' ∧ NMono n n'

theorem nmono_refl (n : NonceRec) : NMono n n := ⟨rfl, rfl, rfl, fun _ h => h, fun _ => Or.inl rfl⟩
theorem amono_refl (t : AttemptRec M) : AMono t t := ⟨rfl, rfl, rfl, rfl, rfl, fun _ h => h⟩
theorem smono_refl (st : State M) : SMono st st :=
  ⟨le_rfl, fun j t h => ⟨t, h, amono_refl t⟩, fun k n h => ⟨n, h, nmono_refl n⟩⟩

theorem nmono_trans {n n' n'' : NonceRec} (h1 : NMono n n') (h2 : NMono n' n'') : NMono n n'' := by
  obtain ⟨a1, b1, c1, d1, e1⟩ := h1; obtain ⟨a2, b2, c2, d2, e2⟩ := h2
  refine ⟨a2.trans a1, b2.trans b1, c2.trans c1, fun i h => d2 i (d1 i h), fun h => ?_⟩
  rcases e1 h with h' | h'
  · rcases e2 (d1 0 h) with h'' | h''
    · exact Or.inl (h''.trans h')
    · exact Or.inr h''
  · rcases e2 (d1 0 h) with h'' | h''
    · exact Or.inr (h''.trans h')
    · exact Or.inr h''

theorem nmono_spend (n : NonceRec) (i : Signer) : NMono n (n.spend i) := by
  refine ⟨rfl, rfl, rfl, fun k h => ?_, fun _ => Or.inl ?_⟩
  · simp only [NonceRec.spend]; by_cases hk : k = i
    · subst hk; simp
    · simp [update_of_ne hk, h]
  · rfl

theorem nmono_serve_none (n : NonceRec) (i : Signer) : NMono n (n.serve i none) := by
  refine ⟨rfl, rfl, rfl, fun _ h => h, fun _ => ?_⟩
  simp only [NonceRec.serve]
  by_cases hi : (0 : Signer) = i
  · subst hi; right; simp
  · left; simp [update_of_ne hi]

theorem nmono_serve1 (n : NonceRec) (a : Option ℕ) : NMono n (n.serve 1 a) :=
  ⟨rfl, rfl, rfl, fun _ h => h, fun _ => Or.inl (by simp [NonceRec.serve, update_of_ne (show (0 : Signer) ≠ 1 by decide)])⟩

theorem nmono_serve0 (n : NonceRec) (a : Option ℕ) (h : n.spent 0 = false) : NMono n (n.serve 0 a) :=
  ⟨rfl, rfl, rfl, fun _ h => h, fun h' => by rw [h] at h'; exact absurd h' (by decide)⟩

theorem amono_msg (t : AttemptRec M) (f : Signer) (m : Bytes) :
    ∀ g, t.message g ≠ none → update t.message f (some m) g ≠ none := by
  intro g h
  by_cases hg : g = f
  · subst hg; simp
  · simpa [update_of_ne hg] using h

theorem smono_put {st : State M} {j : ℕ} {t : AttemptRec M} {n : NonceRec} (hf : st.find j = some (t, n))
    {t' : AttemptRec M} {n' : NonceRec} (more : Log) (ha : AMono t t') (hn : NMono n n') :
    SMono st (st.put j t' n' more) := by
  obtain ⟨ht, hnn⟩ := find_parts hf
  have hlen : t.nonce < st.nonces.length := (List.getElem?_eq_some_iff.1 hnn).1
  have hjlen : j < st.attempts.length := (List.getElem?_eq_some_iff.1 ht).1
  refine ⟨le_rfl, fun i ti hi => ?_, fun k nk hk => ?_⟩
  · simp only [State.put, List.getElem?_set]
    by_cases hij : j = i
    · subst hij; rw [ht] at hi; cases hi
      exact ⟨t', by simp [hjlen], ha⟩
    · exact ⟨ti, by simp [hij, hi], amono_refl ti⟩
  · simp only [State.put, List.getElem?_set]
    rw [ha.1]
    by_cases hk' : t.nonce = k
    · subst hk'; rw [hnn] at hk; cases hk
      exact ⟨n', by simp [hlen], hn⟩
    · exact ⟨nk, by simp [hk', hk], nmono_refl nk⟩

theorem nmono_endBy (n : NonceRec) (p : Party) : NMono n (n.endBy p) := by
  refine ⟨rfl, rfl, rfl, fun i h => ?_, fun _ => ?_⟩
  · show (if n.roles (roleOf i) = p ∧ n.live i ≠ none then true else n.spent i) = true
    split_ifs <;> simp [h]
  · show (if n.roles (roleOf 0) = p then none else n.live 0) = n.live 0 ∨
      (if n.roles (roleOf 0) = p then none else n.live 0) = none
    split_ifs <;> simp

theorem smono_endSession_of {st st' : State M} (h : SMono st st') (p : Party) : SMono st (st'.endSession p) := by
  refine ⟨h.1, h.2.1, fun k n hk => ?_⟩
  obtain ⟨n', hn', hm⟩ := h.2.2 k n hk
  exact ⟨n'.endBy p, by simp only [State.endSession, List.getElem?_map, hn', Option.map_some],
    nmono_trans hm (nmono_endBy n' p)⟩

theorem smono_abort_of {st st' : State M} (h : SMono st st') (c' : Corruption) (roles : Roles) (i : Signer) :
    SMono st (st'.abort c' roles i) := by
  unfold State.abort; split
  · exact h
  · exact smono_endSession_of h _

theorem smono_addNonce (st : State M) (nn : NonceRec) : SMono st { st with nonces := st.nonces ++ [nn] } :=
  ⟨le_rfl, fun j t h => ⟨t, h, amono_refl t⟩,
    fun k n h => ⟨n, by simp [List.getElem?_append_left (List.getElem?_eq_some_iff.1 h).1, h], nmono_refl n⟩⟩

theorem smono_addBatch (st : State M) (bb : BatchRec) : SMono st { st with batches := st.batches ++ [bb] } :=
  ⟨by simp, fun j t h => ⟨t, h, amono_refl t⟩, fun k n h => ⟨n, h, nmono_refl n⟩⟩

theorem smono_addAttempt (st : State M) (t0 : AttemptRec M) : SMono st { st with attempts := st.attempts ++ [t0] } :=
  ⟨le_rfl, fun j t h => ⟨t, by simp [List.getElem?_append_left (List.getElem?_eq_some_iff.1 h).1, h], amono_refl t⟩,
    fun k n h => ⟨n, h, nmono_refl n⟩⟩
end Mono
section Req
/-- An attempt has had a request: a signer took its message. -/
def Reqd (t : AttemptRec M) : Prop := t.message 0 ≠ none ∨ t.message 1 ≠ none

/-- The count of attempts with a request. -/
def reqCount (st : State M) : ℕ :=
  ((Finset.range st.attempts.length).filter fun j => ∃ t, st.attempts[j]? = some t ∧ Reqd t).card

theorem reqCount_put_same {st : State M} {j : ℕ} {t : AttemptRec M} {n : NonceRec} (hf : st.find j = some (t, n))
    {t' : AttemptRec M} (n' : NonceRec) (more : Log) (hm : t'.message = t.message) :
    reqCount (st.put j t' n' more) = reqCount st := by
  obtain ⟨ht, -⟩ := find_parts hf
  have hjlen : j < st.attempts.length := (List.getElem?_eq_some_iff.1 ht).1
  simp only [reqCount, State.put, List.length_set]
  congr 1
  refine Finset.filter_congr fun i _ => ?_
  simp only [List.getElem?_set]
  by_cases hij : j = i
  · subst hij; simp only [hjlen, if_true, Option.some.injEq, exists_eq_left', ht, Reqd, hm]
  · simp [hij]

theorem reqCount_put_le {st : State M} {j : ℕ} {t : AttemptRec M} {n : NonceRec} (hf : st.find j = some (t, n))
    (t' : AttemptRec M) (n' : NonceRec) (more : Log) : reqCount (st.put j t' n' more) ≤ reqCount st + 1 := by
  simp only [reqCount, State.put, List.length_set]
  refine (Finset.card_le_card (s := (Finset.range st.attempts.length).filter _)
    (t := insert j ((Finset.range st.attempts.length).filter fun i => ∃ t, st.attempts[i]? = some t ∧ Reqd t))
    fun i hi => ?_).trans (Finset.card_insert_le _ _)
  simp only [Finset.mem_filter, Finset.mem_range, List.getElem?_set] at hi
  rw [Finset.mem_insert, Finset.mem_filter, Finset.mem_range]
  by_cases hij : j = i
  · exact Or.inl hij.symm
  · right; simp only [hij, if_false] at hi; exact hi

theorem reqCount_endSession (st : State M) (p : Party) : reqCount (st.endSession p) = reqCount st := rfl

theorem reqCount_abort_le_of {st : State M} {N : ℕ} (h : reqCount st ≤ N) (c' : Corruption) (roles : Roles)
    (i : Signer) : reqCount (st.abort c' roles i) ≤ N := by
  unfold State.abort; split
  · exact h
  · exact h

theorem reqCount_addNonce (st : State M) (nn : NonceRec) :
    reqCount { st with nonces := st.nonces ++ [nn] } = reqCount st := rfl

theorem reqCount_addBatch (st : State M) (bb : BatchRec) :
    reqCount { st with batches := st.batches ++ [bb] } = reqCount st := rfl

theorem reqCount_addAttempt (st : State M) (t0 : AttemptRec M) (h0 : t0.message = fun _ => none) :
    reqCount { st with attempts := st.attempts ++ [t0] } = reqCount st := by
  simp only [reqCount, List.length_append, List.length_singleton]
  rw [Finset.range_add_one, Finset.filter_insert]
  have h1 : ¬ ∃ t, (st.attempts ++ [t0])[st.attempts.length]? = some t ∧ Reqd t := by
    rintro ⟨t, ht, hr⟩
    simp at ht; subst ht; simp [Reqd, h0] at hr
  rw [if_neg h1]
  refine congrArg _ (Finset.filter_congr fun i hi => ?_)
  rw [Finset.mem_range] at hi
  simp [List.getElem?_append_left hi]
end Req

section KeepsMono
variable (W : World) (c : Corruption) (a : Rho × Mat) (s : Pair) (piece : Party → ModPair)

set_option maxHeartbeats 2000000 in
theorem parties_mono_keeps (x : Ask M) (hx : x.Keeps) (st : State M) :
    Leaves (fun r : Two W.R Ask.Reply (.inr x) × State M =>
      SMono st r.2 ∧ reqCount r.2 ≤ reqCount st + (Sum.elim (fun _ => false) Ask.isRequest (Sum.inr x : W.Q ⊕ Ask M)).toNat)
      (parties W c a s piece (.inr x) st) := by
  cases x <;> try exact absurd hx id
  all_goals simp only [parties, Sum.elim_inr, Ask.isRequest, Bool.toNat_true, Bool.toNat_false, add_zero]
  all_goals repeat' (first
    | split
    | exact keys_leaves_pure ⟨smono_refl _, le_rfl⟩
    | exact keys_leaves_pure ⟨smono_refl _, Nat.le_add_right _ _⟩
    | exact keys_leaves_pure ⟨smono_addNonce _ _, le_rfl⟩
    | refine keys_leaves_pure ⟨smono_put (by assumption) _ ?_ ?_, ?_⟩
    | exact keys_leaves_pure ⟨smono_abort_of (smono_refl _) _ _ _, reqCount_abort_le_of le_rfl _ _ _⟩
    | exact keys_leaves_pure ⟨smono_abort_of (smono_refl _) _ _ _, reqCount_abort_le_of (Nat.le_add_right _ _) _ _ _⟩
    | exact keys_leaves_pure ⟨smono_endSession_of (smono_refl _) _, le_rfl⟩
    | refine keys_leaves_pure ⟨smono_abort_of (smono_put (by assumption) _ ?_ ?_) _ _ _, reqCount_abort_le_of ?_ _ _ _⟩
    | exact ⟨rfl, rfl, rfl, rfl, rfl, fun _ h => h⟩
    | exact ⟨rfl, rfl, rfl, rfl, rfl, amono_msg _ _ _⟩
    | exact nmono_spend _ _
    | exact nmono_serve_none _ _
    | exact nmono_serve1 _ _
    | exact nmono_trans (nmono_spend _ _) (nmono_serve_none _ _)
    | exact nmono_trans (nmono_spend _ _) (nmono_serve1 _ _)
    | exact nmono_serve0 _ _ (by simp_all)
    | exact le_of_eq (reqCount_put_same (by assumption) _ _ (by rfl))
    | exact reqCount_put_le (by assumption) _ _ _
    | refine keys_leaves_bind _ fun _ => ?_
    | exact keys_leaves_map _ fun _ => ⟨smono_refl _, le_rfl⟩)

theorem partiesI_mono_keeps (x : Ask M) (hx : x.Keeps) (st : State M) :
    Leaves (fun r : Two W.R Ask.Reply (.inr x) × State M =>
      SMono st r.2 ∧ reqCount r.2 ≤ reqCount st + (Sum.elim (fun _ => false) Ask.isRequest (Sum.inr x : W.Q ⊕ Ask M)).toNat)
      (partiesI W c a s piece (.inr x) st) := by
  simp only [partiesI]
  split
  · rename_i h
    cases x <;> simp only [refuse, Option.map_eq_some_iff, reduceCtorEq] at h
    all_goals
      obtain ⟨⟨t, n⟩, hf, rfl⟩ := h
      simp only [Sum.elim_inr, Ask.isRequest, Bool.toNat_true, Bool.toNat_false, add_zero]
    all_goals first
      | exact keys_leaves_pure ⟨smono_endSession_of (smono_refl _) _, le_rfl⟩
      | (refine keys_leaves_pure ⟨smono_endSession_of (smono_put hf _ ?_ ?_) _,
            (reqCount_endSession _ _).trans_le (reqCount_put_le hf _ _ _)⟩
         · exact ⟨rfl, rfl, rfl, rfl, rfl, amono_msg _ _ _⟩
         · exact nmono_spend _ _)
  · exact parties_mono_keeps W c a s piece x hx st
end KeepsMono
section Block
variable (c : Corruption) (A : Mat) (piece : Party → ModPair)

/-- Why a record's check cannot come again: its attempt has the message, and for a check of the second signer's values
or of a pair, the nonce is spent and no longer serves the attempt. -/
def Block (u : State M × Extra M) : Rec M → Prop
  | .eta j i _ _ => ∃ t n, u.1.attempts[j]? = some t ∧ u.1.nonces[t.nonce]? = some n ∧
      if i = 0 then t.message 1 ≠ none else n.spent 0 = true ∧ t.message 0 ≠ none
  | .vec j i _ _ _ => ∃ t n, u.1.attempts[j]? = some t ∧ u.1.nonces[t.nonce]? = some n ∧
      if i = 0 then n.spent 1 = true ∧ t.message 1 ≠ none else n.spent 0 = true ∧ n.live 0 ≠ some j ∧ t.message 0 ≠ none

/-- The attempt of a record. -/
def Rec.idx : Rec M → ℕ
  | .eta j .. => j
  | .vec j .. => j

/-- The attempts of the records of each kind. -/
def etaJs (l : List (Rec M)) : List ℕ := l.filterMap fun r => match r with | .eta j .. => some j | _ => none
def vecJs (l : List (Rec M)) : List ℕ := l.filterMap fun r => match r with | .vec j .. => some j | _ => none

theorem block_mono {u u' : State M × Extra M} (h : SMono u.1 u'.1) {r : Rec M} (hb : Block u r) : Block u' r := by
  cases r with
  | eta j i e τ =>
    obtain ⟨t, n, ht, hn, hc⟩ := hb
    obtain ⟨t', ht', a1, a2, a3, a4, a5, a6⟩ := h.2.1 j t ht
    obtain ⟨n', hn', b1, b2, b3, b4, b5⟩ := h.2.2 t.nonce n hn
    refine ⟨t', n', ht', by rw [a1]; exact hn', ?_⟩
    split_ifs at hc ⊢ with hi
    · exact a6 1 hc
    · exact ⟨b4 0 hc.1, a6 0 hc.2⟩
  | vec j i ch v τ =>
    obtain ⟨t, n, ht, hn, hc⟩ := hb
    obtain ⟨t', ht', a1, a2, a3, a4, a5, a6⟩ := h.2.1 j t ht
    obtain ⟨n', hn', b1, b2, b3, b4, b5⟩ := h.2.2 t.nonce n hn
    refine ⟨t', n', ht', by rw [a1]; exact hn', ?_⟩
    split_ifs at hc ⊢ with hi
    · exact ⟨b4 1 hc.1, a6 1 hc.2⟩
    · refine ⟨b4 0 hc.1, ?_, a6 0 hc.2.2⟩
      rcases b5 hc.1 with h5 | h5 <;> rw [h5]
      · exact hc.2.1
      · simp

theorem recOK_mono {u u' : State M × Extra M} (h : SMono u.1 u'.1)
    (hb : ∀ j, j < u.2.batchOf.length → u'.2.batchOf.getD j 0 = u.2.batchOf.getD j 0)
    (hl : u.2.batchOf.length = u.1.attempts.length) {r : Rec M} (hr : RecOK c A piece u r) : RecOK c A piece u' r := by
  cases r with
  | eta j i e τ =>
    obtain ⟨t, n, ht, hn, hi, he⟩ := hr
    obtain ⟨t', ht', a1, a2, a3, a4, a5, a6⟩ := h.2.1 j t ht
    obtain ⟨n', hn', -⟩ := h.2.2 t.nonce n hn
    exact ⟨t', n', ht', by rw [a1]; exact hn', by rw [a2]; exact hi, by rw [a3]; exact he⟩
  | vec j i ch v τ =>
    obtain ⟨t, n, ht, hn, hr, hi, hv, hbo⟩ := hr
    obtain ⟨t', ht', a1, a2, a3, a4, a5, a6⟩ := h.2.1 j t ht
    obtain ⟨n', hn', b1, b2, b3, b4, b5⟩ := h.2.2 t.nonce n hn
    have hj : j < u.2.batchOf.length := by rw [hl]; exact (List.getElem?_eq_some_iff.1 ht).1
    refine ⟨t', n', ht', by rw [a1]; exact hn', by rw [b3, a2]; exact hr, by rw [a2]; exact hi, ?_, ?_⟩
    · simpa only [responseAt, responsePiece, xi', b1, b2, b3, a4] using hv
    · rw [hb j hj]; exact lt_of_lt_of_le hbo h.1
end Block
end Nunatak.Protocol
