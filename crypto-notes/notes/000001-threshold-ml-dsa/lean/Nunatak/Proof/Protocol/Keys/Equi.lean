import Nunatak.Proof.Protocol.Keys.Step
/-! # The ideal parties commute with the redraw

A step of the ideal parties on a redrawn state is the redrawn step, at every ask that adds no batch and no attempt. -/
noncomputable section
namespace Nunatak.Protocol
variable [EarlyRule]
set_option linter.unusedSectionVars false
open Classical Finset Function Common
open scoped BigOperators

variable {M : EtaMac}

section Equi
variable {c : Corruption} {piece : Party → ModPair} {ds : List Chi} {es : List M.F}

/-- Each attempt's batch has the roles of its nonce. -/
def RolesOK (st : State M) : Prop := ∀ j t n, st.find j = some (t, n) → n.roles = t.batch.roles

theorem book_shift {A : Mat} (x : Ask M) (st : State M) (e e' : Extra M) :
    book c A piece x (shS c A piece ds es st e) e' = book c A piece x st e' := by
  simp only [book, falseRec_shift]
  congr 1
  cases x <;> try rfl
  rename_i b k _ _ _ _
  simp only [shS_batches, shS_nonces, List.getElem?_mapIdx]
  cases st.batches[b]? <;> cases st.nonces[k]? <;> simp <;> rfl

theorem shS_congr {A : Mat} (st : State M) {e e' : Extra M} (h : e.batchOf = e'.batchOf) :
    shS c A piece ds es st e = shS c A piece ds es st e' := by
  simp only [shS, shiftState, h]

variable (W : World) (a : Rho × Mat) (s : Pair)

theorem partiesI_of (x : Ask M) {st st' : State M} {f : Ask.Reply x × State M → Ask.Reply x × State M}
    (h1 : falseRec c a.2 piece x st' = falseRec c a.2 piece x st) (h2 : refuse x st' = (refuse x st).map f)
    (hp : (falseRec c a.2 piece x st = none ∨ refuse x st = none) →
      parties W c a s piece (.inr x) st' = f <$> parties W c a s piece (.inr x) st) :
    partiesI W c a s piece (.inr x) st' = f <$> partiesI W c a s piece (.inr x) st := by
  simp only [partiesI, h1, h2]
  cases hfr : falseRec c a.2 piece x st <;> cases hrf : refuse x st <;>
    simp only [Option.map_none, Option.map_some, map_pure]
  all_goals first | exact hp (Or.inl hfr) | exact hp (Or.inr hrf)

theorem refuse_none_find {x : Ask M} {st : State M} {j : ℕ} {t : AttemptRec M} {n : NonceRec}
    (hx : (∃ msg m, x = .step2 j msg m) ∨ (∃ m, x = .step3 j m) ∨ (∃ m, x = .step4 j m) ∨ (∃ m, x = .step5 j m))
    (hf : st.find j = some (t, n)) : refuse x st ≠ none := by
  rcases hx with ⟨msg, m, rfl⟩ | ⟨m, rfl⟩ | ⟨m, rfl⟩ | ⟨m, rfl⟩ <;> simp [refuse, hf]

theorem partiesI_step1_shift (st : State M) (e : Extra M) (j : ℕ) (msg : Bytes) :
    partiesI W c a s piece (.inr (.step1 j msg)) (shS c a.2 piece ds es st e) =
      (fun r => (r.1, shS c a.2 piece ds es r.2 e)) <$> partiesI W c a s piece (.inr (.step1 j msg)) st :=
  parties_step1_shift W a s st e j msg

theorem partiesI_step2_shift (st : State M) (e : Extra M) (hr : RolesOK st) (j : ℕ) (msg : Bytes) (m : Msg1 M) :
    partiesI W c a s piece (.inr (.step2 j msg m)) (shS c a.2 piece ds es st e) =
      (fun r => (r.1, shS c a.2 piece ds es r.2 e)) <$> partiesI W c a s piece (.inr (.step2 j msg m)) st := by
  refine partiesI_of W a s _ (falseRec_shift _ _ _) (refuse_shift _ _ _) fun h => ?_
  refine parties_step2_shift W a s st e j msg m (hr j) fun t n hf hc h1 h2 => ?_
  rcases h with h | h
  · simp only [falseRec, hf] at h
    split_ifs at h with h3
    by_contra h4
    exact h3 ⟨hc, h1, h2, h4⟩
  · exact absurd h (refuse_none_find (Or.inl ⟨msg, m, rfl⟩) hf)

theorem partiesI_step3_shift (st : State M) (e : Extra M) (hr : RolesOK st) (j : ℕ) (m : Msg2 M) :
    partiesI W c a s piece (.inr (.step3 j m)) (shS c a.2 piece ds es st e) =
      (fun r => (r.1, shS c a.2 piece ds es r.2 e)) <$> partiesI W c a s piece (.inr (.step3 j m)) st := by
  refine partiesI_of W a s _ (falseRec_shift _ _ _) (refuse_shift _ _ _) fun h => ?_
  refine parties_step3_shift W a s st e j m (hr j) fun t n hf hc h1 h2 h3 => ?_
  rcases h with h | h
  · simp only [falseRec, hf] at h
    split_ifs at h with h4
    by_contra h5
    exact h4 ⟨hc, h1, h2, h3, h5⟩
  · exact absurd h (refuse_none_find (Or.inr (Or.inl ⟨m, rfl⟩)) hf)

theorem partiesI_step4_shift (st : State M) (e : Extra M) (hr : RolesOK st) (j : ℕ) (m : Msg3) :
    partiesI W c a s piece (.inr (.step4 j m)) (shS c a.2 piece ds es st e) =
      (fun r => (r.1, shS c a.2 piece ds es r.2 e)) <$> partiesI W c a s piece (.inr (.step4 j m)) st := by
  refine partiesI_of W a s _ (falseRec_shift _ _ _) (refuse_shift _ _ _) fun h => ?_
  refine parties_step4_shift W a s st e j m (hr j) fun t n msg ch hf hmsg hch hc h1 h2 => ?_
  rcases h with h | h
  · simp only [falseRec, hf, hmsg, hch] at h
    split_ifs at h with h4
    by_contra h5
    exact h4 ⟨hc, h1, h2, h5⟩
  · exact absurd h (refuse_none_find (Or.inr (Or.inr (Or.inl ⟨m, rfl⟩))) hf)

theorem partiesI_step5_shift (st : State M) (e : Extra M) (hr : RolesOK st) (j : ℕ) (m : Option Msg4) :
    partiesI W c a s piece (.inr (.step5 j m)) (shS c a.2 piece ds es st e) =
      (fun r => (r.1, shS c a.2 piece ds es r.2 e)) <$> partiesI W c a s piece (.inr (.step5 j m)) st := by
  refine partiesI_of W a s _ (falseRec_shift _ _ _) (refuse_shift _ _ _) fun h => ?_
  refine parties_step5_shift W a s st e j m (hr j) fun t n msg ch hi lo psi tag u mask hf hmsg hch hhi hm hc h1 h2 => ?_
  rcases h with h | h
  · subst hm
    simp only [falseRec, hf, hmsg, hch, hhi] at h
    split_ifs at h with h4
    by_contra h5
    exact h4 ⟨hc, h1, h2, h5⟩
  · exact absurd h (refuse_none_find (Or.inr (Or.inr (Or.inr ⟨m, rfl⟩))) hf)
theorem partiesI_close_shift (st : State M) (e : Extra M) (j : ℕ) :
    partiesI W c a s piece (.inr (.close j)) (shS c a.2 piece ds es st e) =
      (fun r => (r.1, shS c a.2 piece ds es r.2 e)) <$> partiesI W c a s piece (.inr (.close j)) st :=
  parties_close_shift W a s st e j

theorem partiesI_skip_shift (st : State M) (e : Extra M) (j : ℕ) (m : Msg3) :
    partiesI W c a s piece (.inr (.skip j m)) (shS c a.2 piece ds es st e) =
      (fun r => (r.1, shS c a.2 piece ds es r.2 e)) <$> partiesI W c a s piece (.inr (.skip j m)) st :=
  parties_skip_shift W a s st e j m

theorem partiesI_abandon_shift (st : State M) (e : Extra M) (p : Party) :
    partiesI W c a s piece (.inr (.abandon p)) (shS c a.2 piece ds es st e) =
      (fun r => (r.1, shS c a.2 piece ds es r.2 e)) <$> partiesI W c a s piece (.inr (.abandon p)) st :=
  parties_abandon_shift W a s st e p
/-- The steps that add no batch and no attempt. -/
def Ask.Keeps : Ask M → Prop
  | .batch .. | .prepare .. => False
  | _ => True

theorem book_batchOf {A : Mat} {x : Ask M} (hx : x.Keeps) (st : State M) (e : Extra M) :
    (book c A piece x st e).batchOf = e.batchOf := by
  cases x <;> first | exact absurd hx id | rfl

theorem partiesIX_shift_of (x : Ask M) (hx : x.Keeps) (st : State M) (e : Extra M)
    (hI : partiesI W c a s piece (.inr x) (shS c a.2 piece ds es st e) =
      (fun r => (r.1, shS c a.2 piece ds es r.2 e)) <$> partiesI W c a s piece (.inr x) st) :
    partiesIX W c a s piece (.inr x) (shiftState c a.2 piece ds es (st, e)) =
      (fun r => (r.1, shiftState c a.2 piece ds es r.2)) <$> partiesIX W c a s piece (.inr x) (st, e) := by
  show (fun r => (r.1, r.2, book c a.2 piece x (shS c a.2 piece ds es st e) e)) <$>
      partiesI W c a s piece (.inr x) (shS c a.2 piece ds es st e) = _
  simp only [partiesIX, hI, book_shift, Functor.map_map]
  refine congrArg (· <$> _) (funext fun r => ?_)
  have := shS_congr (c := c) (A := a.2) (piece := piece) (ds := ds) (es := es) r.2
    (book_batchOf (c := c) (A := a.2) (piece := piece) hx st e).symm
  exact Prod.ext rfl (Prod.ext this rfl)
/-! ## Results of a step -/

theorem State.abort_batches (st : State M) (c' : Corruption) (roles : Roles) (i : Signer) :
    (st.abort c' roles i).batches = st.batches := by unfold State.abort; split <;> rfl

theorem State.abort_attempts (st : State M) (c' : Corruption) (roles : Roles) (i : Signer) :
    (st.abort c' roles i).attempts = st.attempts := by unfold State.abort; split <;> rfl

theorem keys_leaves_bind {Q α β : Type} {R : Q → Type} {P : β → Prop} (p : Prog Q R α) {f : α → Prog Q R β}
    (hf : ∀ a, Leaves P (f a)) : Leaves P (p >>= f) := by
  induction p with
  | ret a => exact hf a
  | draw l k ih => exact fun b => ih b
  | ask x k ih => exact fun v => ih v

theorem keys_leaves_pure {Q α : Type} {R : Q → Type} {P : α → Prop} {a : α} (h : P a) :
    Leaves P (pure a : Prog Q R α) := h

theorem keys_leaves_map {Q α β : Type} {R : Q → Type} {P : β → Prop} (p : Prog Q R α) {f : α → β}
    (hf : ∀ a, P (f a)) : Leaves P (f <$> p) := keys_leaves_bind p fun a => hf a

/-- A step of the parties that adds no batch and no attempt keeps the batches and the count of attempts. -/
theorem parties_keeps (x : Ask M) (hx : x.Keeps) (st : State M) :
    Leaves (fun r : Two W.R Ask.Reply (.inr x) × State M =>
      r.2.batches = st.batches ∧ r.2.attempts.length = st.attempts.length) (parties W c a s piece (.inr x) st) := by
  have hput : ∀ (j : ℕ) (t : AttemptRec M) (n : NonceRec) (more : Log),
      (st.put j t n more).batches = st.batches ∧ (st.put j t n more).attempts.length = st.attempts.length :=
    fun j t n more => ⟨rfl, List.length_set ..⟩
  have habort : ∀ (st' : State M) (c' : Corruption) (roles : Roles) (i : Signer),
      st'.batches = st.batches → st'.attempts.length = st.attempts.length →
      (st'.abort c' roles i).batches = st.batches ∧ (st'.abort c' roles i).attempts.length = st.attempts.length :=
    fun st' c' roles i h1 h2 => ⟨(State.abort_batches _ _ _ _).trans h1,
      (congrArg List.length (State.abort_attempts _ _ _ _)).trans h2⟩
  cases x <;> try exact absurd hx id
  all_goals simp only [parties]
  all_goals repeat' (first
    | split
    | exact keys_leaves_pure ⟨rfl, rfl⟩
    | exact keys_leaves_pure (hput _ _ _ _)
    | refine keys_leaves_bind _ fun _ => ?_
    | exact keys_leaves_map _ fun _ => ⟨rfl, rfl⟩
    | exact keys_leaves_pure (habort _ _ _ _ rfl rfl)
    | exact keys_leaves_pure (habort _ _ _ _ (hput _ _ _ _).1 (hput _ _ _ _).2))

/-- A step that adds no batch and no attempt keeps the batches and the count of attempts. -/
theorem partiesI_keeps (x : Ask M) (hx : x.Keeps) (st : State M) :
    Leaves (fun r : Two W.R Ask.Reply (.inr x) × State M =>
      r.2.batches = st.batches ∧ r.2.attempts.length = st.attempts.length) (partiesI W c a s piece (.inr x) st) := by
  simp only [partiesI]
  split
  · rename_i h
    cases x <;> simp only [refuse, Option.map_eq_some_iff, reduceCtorEq] at h <;>
      (obtain ⟨_, _, rfl⟩ := h
       first
        | exact keys_leaves_pure ⟨rfl, rfl⟩
        | exact keys_leaves_pure ⟨rfl, List.length_set ..⟩)
  · exact parties_keeps W a s x hx st
theorem shS_addNonce (st : State M) (e : Extra M) (nn : NonceRec)
    (hn : ∀ (j : ℕ) (t : AttemptRec M), st.attempts[j]? = some t → t.nonce < st.nonces.length) {A : Mat} :
    shS c A piece ds es { st with nonces := st.nonces ++ [nn] } e =
      { shS c A piece ds es st e with nonces := st.nonces ++ [nn] } := by
  simp only [shS, shiftState]
  congr 1
  apply List.ext_getElem?
  intro i
  simp only [List.getElem?_mapIdx]
  cases h : st.attempts[i]? with
  | none => rfl
  | some t => simp only [Option.map_some, List.getElem?_append_left (hn i t h)]

theorem partiesI_nonce_shift (st : State M) (e : Extra M) (b : ℕ) (X : Piece → NoncePiece)
    (hn : ∀ (j : ℕ) (t : AttemptRec M), st.attempts[j]? = some t → t.nonce < st.nonces.length) :
    partiesI W c a s piece (.inr (.nonce b X)) (shS c a.2 piece ds es st e) =
      (fun r => (r.1, shS c a.2 piece ds es r.2 e)) <$> partiesI W c a s piece (.inr (.nonce b X)) st := by
  simp only [partiesI, falseRec, refuse, parties, shS_batches, List.getElem?_mapIdx]
  cases hb : st.batches[b]? with
  | none => simp
  | some bb =>
    simp only [Option.map_some, shiftBatch_roles, map_bind, map_pure]
    refine congrArg _ (funext fun x => ?_)
    rw [shS_addNonce st e _ hn]
    rfl
end Equi
end Nunatak.Protocol
