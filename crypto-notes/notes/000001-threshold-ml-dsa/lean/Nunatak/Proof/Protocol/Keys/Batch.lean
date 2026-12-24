import Nunatak.Proof.Protocol.Keys.Defer
/-! # The redraw at a new batch

A new batch draws its hidden key uniformly. Moving that key by `δ` is a bijection of the draws that keeps the key tags, so a
new batch followed by a redraw of all batches is a redraw followed by a new batch. -/
noncomputable section
namespace Nunatak.Protocol
variable [EarlyRule]
set_option linter.unusedSectionVars false
open Classical Finset Function Common
open LowerBounds.Exact (law)
open scoped BigOperators ENNReal

variable {M : EtaMac}

theorem applyChi_neg_left (d : Chi) (v : ModPair) : applyChi (-d) v = -applyChi d v := by
  have := applyChi_add_left d (-d) v
  rw [add_neg_cancel, applyChi_zero_left] at this
  exact (neg_eq_of_add_eq_zero_right this.symm).symm

theorem keyTags_shiftKey (d : Chi) (s : ModPair) (κ : BatchKey) : keyTags (shiftKey d s κ) s = keyTags κ s := by
  funext k; simp only [keyTags, shiftKey, applyChi_add_left]; abel

theorem shiftKey_neg (d : Chi) (s : ModPair) (κ : BatchKey) : shiftKey (-d) s (shiftKey d s κ) = κ := by
  simp only [shiftKey, applyChi_neg_left, add_neg_cancel_right, sub_neg_eq_add, sub_add_cancel]

theorem shiftKey_neg' (d : Chi) (s : ModPair) (κ : BatchKey) : shiftKey d s (shiftKey (-d) s κ) = κ := by
  simpa using shiftKey_neg (-d) s κ

theorem BatchRec.ext' {b b' : BatchRec} (h1 : b.roles = b'.roles) (h2 : b.key = b'.key) (h3 : b.keyTag = b'.keyTag) :
    b = b' := by
  obtain ⟨r, k, t⟩ := b; obtain ⟨r', k', t'⟩ := b'
  simp only at h1 h2 h3; subst h1 h2 h3; rfl

section Batch
variable (c : Corruption) (piece : Party → ModPair) (roles : Roles)

/-- The draw of batch keys moved by `d` at the hidden signer. -/
def moveKeys (d : Chi) (K : Signer → BatchKey) : Signer → BatchKey :=
  match hiddenAt c roles with
  | some i => update K i (shiftKey d (keyPieceAt piece roles (pieceOf i)) (K i))
  | none => K

/-- Moving the batch keys is a bijection. -/
def moveKeysEquiv (d : Chi) : (Signer → BatchKey) ≃ (Signer → BatchKey) where
  toFun := moveKeys c piece roles d
  invFun := moveKeys c piece roles (-d)
  left_inv K := by
    cases h : hiddenAt c roles with
    | none => simp [moveKeys, h]
    | some i =>
      funext j; simp only [moveKeys, h]
      by_cases hj : j = i
      · subst hj; simp [shiftKey_neg]
      · simp [update_of_ne hj]
  right_inv K := by
    cases h : hiddenAt c roles with
    | none => simp [moveKeys, h]
    | some i =>
      funext j; simp only [moveKeys, h]
      by_cases hj : j = i
      · subst hj; simp [shiftKey_neg']
      · simp [update_of_ne hj]

theorem hidden_roleOf {i : Signer} (h : hiddenAt c roles = some i) : c.role roles = roleOf i ∧ ¬ c.At roles 0 := by
  unfold hiddenAt at h
  split_ifs at h with h1 h2
  · cases h; exact ⟨h1.2, fun h0 => by have := h0.2.symm.trans h1.2; exact absurd this (by decide)⟩
  · cases h; exact ⟨h2.2, fun h0 => by have := h0.2.symm.trans h2.2; exact absurd this (by decide)⟩

theorem newBatch_shift (d : Chi) (keys K : Signer → BatchKey) (tags : Signer → Fin 256 → Tag) :
    shiftBatch c piece d (newBatch c piece roles keys K tags) = newBatch c piece roles keys (moveKeys c piece roles d K) tags := by
  cases h : hiddenAt c roles with
  | none =>
    rw [shiftBatch_of_none (by simpa [newBatch] using h)]
    simp [moveKeys, h]
  | some i =>
    obtain ⟨hr, h0⟩ := hidden_roleOf c roles h
    have hm : ∀ K' : Signer → BatchKey, macKeys (c.role roles) keys K' i = K' i := fun K' => by simp [macKeys, hr]
    have hm' : ∀ (K' : Signer → BatchKey) (j : Signer), j ≠ i → macKeys (c.role roles) keys K' j = keys j := by
      intro K' j hj
      simp only [macKeys]
      rw [if_neg]; intro e
      exact hj (Fin.succ_injective _ (by simpa [roleOf] using e.symm.trans hr))
    have hk : macKeys (c.role roles) keys (moveKeys c piece roles d K) =
        update (macKeys (c.role roles) keys K) i (shiftKey d (keyPieceAt piece roles (pieceOf i)) (K i)) := by
      funext j
      by_cases hj : j = i
      · subst hj; simp [hm, moveKeys, h]
      · simp [hm' _ j hj, update_of_ne hj]
    refine BatchRec.ext' rfl ?_ ?_
    · show shiftBKeys c piece d (newBatch c piece roles keys K tags) = macKeys (c.role roles) keys (moveKeys c piece roles d K)
      simp only [shiftBKeys, newBatch, h]
      rw [hk, hm]
    · show (newBatch c piece roles keys K tags).keyTag = (newBatch c piece roles keys (moveKeys c piece roles d K) tags).keyTag
      funext j
      simp only [newBatch, h0, if_false]
      rw [hk]
      by_cases hj : j = i
      · subst hj; simp only [update_self, hm, keyTags_shiftKey]
      · simp only [update_of_ne hj]
end Batch
/-! ## Lists of draws -/

theorem listUnif_length {α : Type} [Fintype α] [Nonempty α] {n : ℕ} {l : List α} (h : l ∈ (listUnif α n).support) :
    l.length = n := by
  induction n generalizing l with
  | zero => simp [listUnif] at h; simp [h]
  | succ n ih =>
    simp only [listUnif, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at h
    obtain ⟨l', hl', x, -, rfl⟩ := h
    simp [ih hl']

theorem mean_listUnif_succ {α : Type} [Fintype α] [Nonempty α] (n : ℕ) (g : List α → ℝ≥0∞) :
    mean (listUnif α (n + 1)) g = mean (listUnif α n) fun l => mean (unif α) fun x => g (l ++ [x]) := by
  simp [listUnif, mean_bind, mean_map]

theorem getD_append_lt {α : Type} (l : List α) (x d : α) {i : ℕ} (h : i < l.length) : (l ++ [x]).getD i d = l.getD i d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

theorem getD_append_eq {α : Type} (l : List α) (x d : α) : (l ++ [x]).getD l.length d = x := by
  simp [List.getD_eq_getElem?_getD]

theorem mapIdx_congr_lt {α β : Type} (l : List α) {f g : ℕ → α → β} (h : ∀ i, i < l.length → ∀ b, f i b = g i b) :
    l.mapIdx f = l.mapIdx g := by
  apply List.ext_getElem?; intro i
  simp only [List.getElem?_mapIdx]
  cases hl : l[i]? with
  | none => rfl
  | some b => simp only [Option.map_some, h i (List.getElem?_eq_some_iff.1 hl).1 b]

section AddBatch
variable (c : Corruption) (A : Mat) (piece : Party → ModPair)

theorem shiftState_addBatch (st : State M) (e : Extra M) (hw : Wf (st, e)) (bb : BatchRec) (ds : List Chi)
    (hds : ds.length = st.batches.length) (d : Chi) (es : List M.F) (e' : Extra M) (he : e'.batchOf = e.batchOf) :
    shiftState c A piece (ds ++ [d]) es ({ st with batches := st.batches ++ [bb] }, e') =
      ({ shS c A piece ds es st e with batches := (shS c A piece ds es st e).batches ++ [shiftBatch c piece d bb] },
        e') := by
  have hw1 : e.batchOf.length = st.attempts.length := hw.2.1
  have hw2 : ∀ (j b : ℕ), e.batchOf[j]? = some b → b < st.batches.length := hw.2.2
  simp only [shiftState, shS, he]
  congr 2
  · rw [List.mapIdx_append]
    congr 1
    · exact mapIdx_congr_lt _ fun i hi b => by rw [getD_append_lt ds d 0 (hds ▸ hi)]
    · simp [← hds, getD_append_eq]
  · apply List.ext_getElem?
    intro j
    simp only [List.getElem?_mapIdx]
    cases ht : st.attempts[j]? with
    | none => rfl
    | some t =>
      have hj : j < e.batchOf.length := by rw [hw1]; exact (List.getElem?_eq_some_iff.1 ht).1
      have hb : e.batchOf.getD j 0 < ds.length := by
        rw [hds]; exact hw2 j _ (by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj])
      simp only [Option.map_some, getD_append_lt ds d 0 hb]
end AddBatch
section BatchStep
variable (H : Bytes → Out) (E : Rho → Mat) (c : Corruption) (a : Rho × Mat) (s : Pair) (piece : Party → ModPair)

theorem mean_hostIX_batch (st : State M) (e : Extra M) (roles : Roles) (keys : Signer → BatchKey)
    (tags : Signer → Fin 256 → Tag) (g : PReply M (.inr (.batch roles keys tags)) × State M × Extra M → ℝ≥0∞) :
    mean (hostIX H E c a s piece (.inr (.batch roles keys tags)) (st, e)) g = mean (unif (Signer → BatchKey)) fun K =>
      g (c.entry roles (newBatch c piece roles keys K tags).keyTag,
        ({ st with batches := st.batches ++ [newBatch c piece roles keys K tags] }, book c a.2 piece (.batch roles keys tags) st e)) := by
  simp only [hostIX, partiesIX, partiesI, falseRec, refuse, parties]
  erw [LowerBounds.Exact.law_map, mean_map, LowerBounds.Exact.law_sample_bind, mean_bind]
  refine congrArg _ (funext fun K => ?_)
  erw [LowerBounds.Exact.law_pure, mean_pure]

/-- A new batch commutes with the redraw. -/
theorem redraw_batch (roles : Roles) (keys : Signer → BatchKey) (tags : Signer → Fin 256 → Tag) (u : State M × Extra M)
    (hw : Wf u) : (redraw c a.2 piece u).bind (hostIX H E c a s piece (.inr (.batch roles keys tags))) =
      (hostIX H E c a s piece (.inr (.batch roles keys tags)) u).bind fun r =>
        (redraw c a.2 piece r.2).map fun t => (r.1, t) := by
  obtain ⟨st, e⟩ := u
  refine ext_mean fun g => ?_
  simp only [mean_bind, mean_map]
  rw [mean_hostIX_batch]
  -- the left side
  have hl : ∀ ds es, mean (hostIX H E c a s piece (.inr (.batch roles keys tags)) (shiftState c a.2 piece ds es (st, e))) g =
      mean (unif (Signer → BatchKey)) fun K => g (c.entry roles (newBatch c piece roles keys K tags).keyTag,
        ({ shS c a.2 piece ds es st e with batches := (shS c a.2 piece ds es st e).batches ++
          [newBatch c piece roles keys K tags] }, book c a.2 piece (.batch roles keys tags) st e)) := by
    intro ds es
    rw [show shiftState c a.2 piece ds es (st, e) = (shS c a.2 piece ds es st e, e) from rfl, mean_hostIX_batch, book_shift]
  simp only [redraw, mean_bind, mean_map, hl]
  -- the right side
  simp only [List.length_append, List.length_singleton, mean_listUnif_succ]
  have hr : ∀ K, ∀ ds ∈ (listUnif Chi st.batches.length).support, ∀ d es,
      shiftState c a.2 piece (ds ++ [d]) es ({ st with batches := st.batches ++ [newBatch c piece roles keys K tags] },
        book c a.2 piece (.batch roles keys tags) st e) =
      ({ shS c a.2 piece ds es st e with batches := (shS c a.2 piece ds es st e).batches ++
          [newBatch c piece roles keys (moveKeys c piece roles d K) tags] }, book c a.2 piece (.batch roles keys tags) st e) := by
    intro K ds hds d es
    rw [shiftState_addBatch c a.2 piece st e hw _ ds (listUnif_length hds) d es
      (book c a.2 piece (.batch roles keys tags) st e) rfl, newBatch_shift]
  have hrm : ∀ K, (mean (listUnif Chi st.batches.length) fun ds => mean (unif Chi) fun d =>
      mean (listUnif M.F st.attempts.length) fun es =>
        g (c.entry roles (newBatch c piece roles keys K tags).keyTag,
          shiftState c a.2 piece (ds ++ [d]) es ({ st with batches := st.batches ++ [newBatch c piece roles keys K tags] },
            book c a.2 piece (.batch roles keys tags) st e))) =
      mean (listUnif Chi st.batches.length) fun ds => mean (unif Chi) fun d =>
        mean (listUnif M.F st.attempts.length) fun es =>
          g (c.entry roles (newBatch c piece roles keys (moveKeys c piece roles d K) tags).keyTag,
            ({ shS c a.2 piece ds es st e with batches := (shS c a.2 piece ds es st e).batches ++
              [newBatch c piece roles keys (moveKeys c piece roles d K) tags] }, book c a.2 piece (.batch roles keys tags) st e)) := by
    intro K
    refine mean_congr _ fun ds hds => congrArg _ (funext fun d => congrArg _ (funext fun es => ?_))
    rw [hr K ds hds d es, ← newBatch_shift, shiftBatch_keyTag]
  simp only [hrm]
  symm
  rw [mean_comm (unif (Signer → BatchKey))]
  refine congrArg _ (funext fun ds => ?_)
  rw [mean_comm (unif (Signer → BatchKey))]
  let F : List M.F → (Signer → BatchKey) → ℝ≥0∞ := fun es K =>
    g (c.entry roles (newBatch c piece roles keys K tags).keyTag,
      ({ shS c a.2 piece ds es st e with batches := (shS c a.2 piece ds es st e).batches ++
        [newBatch c piece roles keys K tags] }, book c a.2 piece (.batch roles keys tags) st e))
  calc _ = (mean (unif Chi) fun d => mean (unif (Signer → BatchKey)) fun K =>
        mean (listUnif M.F st.attempts.length) fun es => F es K) := by
        refine congrArg _ (funext fun d => ?_)
        exact mean_unif_equiv (moveKeysEquiv c piece roles d) fun K => mean (listUnif M.F st.attempts.length) fun es => F es K
    _ = _ := by rw [mean_const]; exact mean_comm _ _ _
end BatchStep
end Nunatak.Protocol
