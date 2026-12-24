import Nunatak.Proof.Protocol.Keys.Batch
/-! # The redraw at a new attempt

A new attempt draws its hidden keys uniformly and computes the tags that it shows from them and from its batch's `χ`. Moving
the new keys by `δ` and drawing `Δ` afresh is a bijection of the draws, with the old `Δ` set aside, and it keeps the tags. So a
new attempt followed by a redraw is a redraw followed by a new attempt. -/
noncomputable section
namespace Nunatak.Protocol
variable [EarlyRule]
set_option linter.unusedSectionVars false
open Classical Finset Function Common
open LowerBounds.Exact (law)
open scoped BigOperators ENNReal

variable {M : EtaMac}

theorem attemptTags_shift (χ d : Chi) (e0 : M.F) (v : ModPair) (η : Eta) (κ : AttemptKey M) :
    attemptTags (χ + d) (shiftAttemptKey d e0 v η κ) v η = attemptTags χ κ v η := by
  simp only [attemptTags, shiftAttemptKey, applyChi_add_left, EtaMac.tag, tagPoly]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp only <;> abel

section Move
variable (c : Corruption) (A : Mat) (roles : Roles)

/-- The draw of attempt keys moved by `d`, with `Δ` set to `e0`, at the hidden signer. -/
def moveAKeys (d : Chi) (e0 : M.F) (v : Signer → ModPair) (η : Signer → Eta) (K : Signer → AttemptKey M) :
    Signer → AttemptKey M :=
  match hiddenAt c roles with
  | some i => update K i (shiftAttemptKey d e0 (v i) (η i) (K i))
  | none => K

/-- The inverse move, which restores `Δ` from the second component. -/
def unshiftAttemptKey (d : Chi) (Δ : M.F) (v : ModPair) (e : Eta) (κ : AttemptKey M) : AttemptKey M :=
  (κ.1 + applyChi d (v.1, 0), κ.2.1 + applyChi d (0, v.2), Δ, κ.2.2.2 - tagPoly M e Δ + tagPoly M e κ.2.2.1)

/-- Moving the attempt keys, with the old `Δ` kept beside them, is a bijection of the draws. -/
def moveAEquiv (d : Chi) (v : Signer → ModPair) (η : Signer → Eta) :
    (Signer → AttemptKey M) × M.F ≃ (Signer → AttemptKey M) × M.F :=
  match hiddenAt c roles with
  | some i =>
    { toFun := fun x => (update x.1 i (shiftAttemptKey d x.2 (v i) (η i) (x.1 i)), (x.1 i).2.2.1)
      invFun := fun y => (update y.1 i (unshiftAttemptKey d y.2 (v i) (η i) (y.1 i)), (y.1 i).2.2.1)
      left_inv := fun x => by
        obtain ⟨K, e0⟩ := x
        simp only [update_self, Prod.mk.injEq]
        refine ⟨?_, ?_⟩
        · funext j
          by_cases hj : j = i
          · subst hj
            simp only [update_self, shiftAttemptKey, unshiftAttemptKey]
            refine Prod.ext (by simp) (Prod.ext (by simp) (Prod.ext rfl (by simp only; ring)))
          · simp [update_of_ne hj]
        · simp [shiftAttemptKey]
      right_inv := fun y => by
        obtain ⟨K, Δ⟩ := y
        simp only [update_self, Prod.mk.injEq]
        refine ⟨?_, ?_⟩
        · funext j
          by_cases hj : j = i
          · subst hj
            simp only [update_self, shiftAttemptKey, unshiftAttemptKey]
            refine Prod.ext (by simp) (Prod.ext (by simp) (Prod.ext rfl (by simp only; ring)))
          · simp [update_of_ne hj]
        · simp [unshiftAttemptKey] }
  | none => Equiv.refl _

theorem moveAEquiv_fst (d : Chi) (v : Signer → ModPair) (η : Signer → Eta) (x : (Signer → AttemptKey M) × M.F) :
    (moveAEquiv c roles d v η x).1 = moveAKeys c roles d x.2 v η x.1 := by
  unfold moveAEquiv moveAKeys; split <;> rfl

/-- Averaged over a fresh `Δ`, moving uniform keys leaves them uniform. -/
theorem mean_moveAKeys (d : Chi) (v : Signer → ModPair) (η : Signer → Eta) (F : (Signer → AttemptKey M) → ℝ≥0∞) :
    (mean (unif (Signer → AttemptKey M)) fun K => mean (unif M.F) fun e0 => F (moveAKeys c roles d e0 v η K)) =
      mean (unif (Signer → AttemptKey M)) F := by
  have h := mean_unif_equiv (moveAEquiv c roles d v η) fun x => F x.1
  simp only [moveAEquiv_fst, mean_unif_prod] at h
  rw [h]; simp only [mean_const]
end Move
theorem AttemptRec.ext' {t t' : AttemptRec M} (h1 : t.batch = t'.batch) (h2 : t.nonce = t'.nonce) (h3 : t.P = t'.P)
    (h4 : t.eta = t'.eta) (h5 : t.maskedW1 = t'.maskedW1) (h6 : t.key = t'.key) (h7 : t.tag = t'.tag)
    (h8 : t.message = t'.message) (h9 : t.challenge = t'.challenge) (h10 : t.topHeard = t'.topHeard)
    (h11 : t.sent1 = t'.sent1) (h12 : t.sent2 = t'.sent2) (h13 : t.sent3 = t'.sent3) (h14 : t.sent4 = t'.sent4)
    (h15 : t.closed = t'.closed) : t = t' := by
  cases t; cases t'
  simp only [AttemptRec.mk.injEq]
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩

section NewAttempt
variable (c : Corruption) (A : Mat) (piece : Party → ModPair)

theorem newAttempt_shift (bb : BatchRec) (k : ℕ) (n : NonceRec) (hr : bb.roles = n.roles) (P : Piece → AttemptPiece)
    (eta : Signer → Eta) (mw : Eta) (keys K : Signer → AttemptKey M) (tags : Signer → AttemptTags M) (d : Chi) (e0 : M.F) :
    shiftAttempt c A piece d e0 n (newAttempt c A bb k n P eta mw keys K tags) =
      newAttempt c A (shiftBatch c piece d bb) k n P eta mw keys
        (moveAKeys c n.roles d e0 (attemptValues A n.X n.g P) eta K) tags := by
  cases h : hiddenAt c n.roles with
  | none =>
    have h' : hiddenAt c bb.roles = none := hr ▸ h
    rw [shiftAttempt_of_none (by simpa [newAttempt] using h'), shiftBatch_of_none h']
    simp [moveAKeys, h]
  | some i =>
    obtain ⟨hro, h0⟩ := hidden_roleOf c n.roles h
    have h' : hiddenAt c bb.roles = some i := hr ▸ h
    have hm : ∀ K' : Signer → AttemptKey M, macKeys (c.role n.roles) keys K' i = K' i := fun K' => by
      simp [macKeys, hro]
    have hm' : ∀ (K' : Signer → AttemptKey M) (j : Signer), j ≠ i → macKeys (c.role n.roles) keys K' j = keys j := by
      intro K' j hj
      simp only [macKeys]
      rw [if_neg]; intro e
      exact hj (Fin.succ_injective _ (by simpa [roleOf] using e.symm.trans hro))
    have hk : macKeys (c.role n.roles) keys (moveAKeys c n.roles d e0 (attemptValues A n.X n.g P) eta K) =
        update (macKeys (c.role n.roles) keys K) i
          (shiftAttemptKey d e0 (attemptValues A n.X n.g P i) (eta i) (K i)) := by
      funext j
      by_cases hj : j = i
      · subst hj; simp [hm, moveAKeys, h]
      · simp [hm' _ j hj, update_of_ne hj]
    have hb : (shiftBatch c piece d bb).key = update bb.key i
        (shiftKey d (keyPieceAt piece bb.roles (pieceOf i)) (bb.key i)) := shiftBatch_key_of_some h'
    refine AttemptRec.ext' rfl rfl rfl rfl rfl ?_ ?_ rfl rfl rfl rfl rfl rfl rfl rfl
    · show shiftKeys c A d e0 n (newAttempt c A bb k n P eta mw keys K tags) = _
      simp only [shiftKeys, newAttempt, h', hk, hm]
    · show (newAttempt c A bb k n P eta mw keys K tags).tag = _
      funext j
      simp only [newAttempt, h0, if_false]
      rw [hk, hb]
      by_cases hj : j = i
      · subst hj
        simp only [update_self, hm, shiftKey]
        exact (attemptTags_shift _ _ _ (attemptValues A n.X n.g P j) _ _).symm
      · simp only [update_of_ne hj]
end NewAttempt
section PrepareStep
variable (H : Bytes → Out) (E : Rho → Mat) (c : Corruption) (a : Rho × Mat) (s : Pair) (piece : Party → ModPair)

/-- The attempt that a prepare makes from its draws. -/
def prepT (bb : BatchRec) (k : ℕ) (n : NonceRec) (P : Piece → AttemptPiece) (eta : Signer → Eta)
    (keys : Signer → AttemptKey M) (tags : Signer → AttemptTags M) (p : AttemptPiece) (eu : Eta)
    (K : Signer → AttemptKey M) : AttemptRec M :=
  let P' := update P (lackedBy (c.role n.roles)) p
  let eta' := etaValues (c.role n.roles) eta eu
  let w1 := w1Of (x's a.2 n.X (fun K => maskImage a.2 (P' K)) fun K => dither'Of (P' K))
  newAttempt c a.2 bb k n P' eta' (w1 + eta' 0 + eta' 1) keys K tags

theorem mean_hostIX_prepare (st : State M) (e : Extra M) (b k : ℕ) (P : Piece → AttemptPiece) (eta : Signer → Eta)
    (keys : Signer → AttemptKey M) (tags : Signer → AttemptTags M) {bb : BatchRec} {n : NonceRec}
    (hb : st.batches[b]? = some bb) (hn : st.nonces[k]? = some n) (hr : bb.roles = n.roles)
    (g : PReply M (.inr (.prepare b k P eta keys tags)) × State M × Extra M → ℝ≥0∞) :
    mean (hostIX H E c a s piece (.inr (.prepare b k P eta keys tags)) (st, e)) g =
      mean (unif AttemptPiece) fun p => mean (unif Eta) fun eu => mean (unif (Signer → AttemptKey M)) fun K =>
        g ((c.entry n.roles (prepT c a bb k n P eta keys tags p eu K).tag).map
            ((prepT c a bb k n P eta keys tags p eu K).maskedW1, ·),
          ({ st with attempts := st.attempts ++ [prepT c a bb k n P eta keys tags p eu K] },
            ⟨e.batchOf ++ [b], e.records⟩)) := by
  have hbook : book c a.2 piece (.prepare b k P eta keys tags) st e = ⟨e.batchOf ++ [b], e.records⟩ := by
    simp [book, falseRec, hb, hn, hr]
  simp only [hostIX, partiesIX, partiesI, falseRec, refuse, parties, hb, hn, hr, if_true, hbook]
  erw [LowerBounds.Exact.law_map, mean_map, LowerBounds.Exact.law_sample_bind, mean_bind]
  refine congrArg _ (funext fun p => ?_)
  erw [LowerBounds.Exact.law_sample_bind, mean_bind]
  refine congrArg _ (funext fun eu => ?_)
  erw [LowerBounds.Exact.law_sample_bind, mean_bind]
  refine congrArg _ (funext fun K => ?_)
  erw [LowerBounds.Exact.law_pure, mean_pure]
  rfl
end PrepareStep
section AddAttempt
variable (c : Corruption) (A : Mat) (piece : Party → ModPair)

theorem shiftState_addAttempt (st : State M) (e : Extra M) (hw : Wf (st, e)) (t : AttemptRec M) (b : ℕ) (n : NonceRec)
    (hn : st.nonces[t.nonce]? = some n) (ds : List Chi) (es : List M.F) (hes : es.length = st.attempts.length) (e0 : M.F)
    (recs : List (Rec M)) :
    shiftState c A piece ds (es ++ [e0]) ({ st with attempts := st.attempts ++ [t] }, ⟨e.batchOf ++ [b], recs⟩) =
      ({ shS c A piece ds es st e with attempts := (shS c A piece ds es st e).attempts ++
          [shiftAttempt c A piece (ds.getD b 0) e0 n t] }, ⟨e.batchOf ++ [b], recs⟩) := by
  have hw1 : e.batchOf.length = st.attempts.length := hw.2.1
  simp only [shiftState, shS]
  congr 2
  rw [List.mapIdx_append]
  congr 1
  · refine mapIdx_congr_lt _ fun i hi t' => ?_
    rw [getD_append_lt _ _ _ (hw1 ▸ hi), getD_append_lt _ _ _ (hes ▸ hi)]
  · simp only [List.mapIdx_cons, List.mapIdx_nil, zero_add, hn]
    rw [← hw1, getD_append_eq, hw1, ← hes, getD_append_eq]
end AddAttempt
theorem mean_reorder {α β γ δ ε ζ : Type} (P : PMF α) (Q : PMF β) (R : PMF γ) (S : PMF δ) (T : PMF ε) (U : PMF ζ)
    (F : δ → ε → α → β → γ → ζ → ℝ≥0∞) :
    (mean P fun p => mean Q fun q => mean R fun r => mean S fun s => mean T fun t => mean U fun u => F s t p q r u) =
      mean S fun s => mean T fun t => mean P fun p => mean Q fun q => mean R fun r => mean U fun u => F s t p q r u := by
  have h1 : ∀ p q, (mean R fun r => mean S fun s => mean T fun t => mean U fun u => F s t p q r u) =
      mean S fun s => mean T fun t => mean R fun r => mean U fun u => F s t p q r u := by
    intro p q
    rw [mean_comm R S]; refine congrArg _ (funext fun s => ?_); exact mean_comm R T _
  simp only [h1]
  have h2 : ∀ p, (mean Q fun q => mean S fun s => mean T fun t => mean R fun r => mean U fun u => F s t p q r u) =
      mean S fun s => mean T fun t => mean Q fun q => mean R fun r => mean U fun u => F s t p q r u := by
    intro p
    rw [mean_comm Q S]; refine congrArg _ (funext fun s => ?_); exact mean_comm Q T _
  simp only [h2]
  rw [mean_comm P S]; refine congrArg _ (funext fun s => ?_); exact mean_comm P T _

theorem mean_hostIX_prepare_bad (H : Bytes → Out) (E : Rho → Mat) (c : Corruption) (a : Rho × Mat) (s : Pair)
    (piece : Party → ModPair) (st : State M) (e : Extra M) (b k : ℕ) (P : Piece → AttemptPiece) (eta : Signer → Eta)
    (keys : Signer → AttemptKey M) (tags : Signer → AttemptTags M)
    (hbad : ¬ ∃ bb n, st.batches[b]? = some bb ∧ st.nonces[k]? = some n ∧ bb.roles = n.roles)
    (g : PReply M (.inr (.prepare b k P eta keys tags)) × State M × Extra M → ℝ≥0∞) :
    mean (hostIX H E c a s piece (.inr (.prepare b k P eta keys tags)) (st, e)) g = g (none, (st, e)) := by
  have hbook : book c a.2 piece (.prepare b k P eta keys tags) st e = e := by
    obtain ⟨bo, re⟩ := e
    simp only [book, falseRec, Option.toList_none, List.nil_append, Extra.mk.injEq, and_true]
    cases hb : st.batches[b]? <;> cases hn : st.nonces[k]? <;> simp only
    rename_i bb n
    rw [if_neg fun hr => hbad ⟨bb, n, hb, hn, hr⟩]
  have hp : partiesI (PW H E) c a s piece (.inr (.prepare b k P eta keys tags)) st = pure (none, st) := by
    simp only [partiesI, falseRec, refuse, parties]
    cases hb : st.batches[b]? <;> cases hn : st.nonces[k]? <;> simp only
    rename_i bb n
    rw [if_neg fun hr => hbad ⟨bb, n, hb, hn, hr⟩]
  simp only [hostIX, partiesIX, hp, hbook]
  erw [LowerBounds.Exact.law_map, LowerBounds.Exact.law_pure, PMF.pure_map, mean_pure]

section PrepareRedraw
variable (H : Bytes → Out) (E : Rho → Mat) (c : Corruption) (a : Rho × Mat) (s : Pair) (piece : Party → ModPair)

theorem shiftAttempt_prepT (bb : BatchRec) (k : ℕ) (n : NonceRec) (hr : bb.roles = n.roles) (P : Piece → AttemptPiece)
    (eta : Signer → Eta) (keys : Signer → AttemptKey M) (tags : Signer → AttemptTags M) (p : AttemptPiece) (eu : Eta)
    (K : Signer → AttemptKey M) (d : Chi) (e0 : M.F) :
    shiftAttempt c a.2 piece d e0 n (prepT c a bb k n P eta keys tags p eu K) =
      prepT c a (shiftBatch c piece d bb) k n P eta keys tags p eu
        (moveAKeys c n.roles d e0 (attemptValues a.2 n.X n.g (update P (lackedBy (c.role n.roles)) p))
          (etaValues (c.role n.roles) eta eu) K) :=
  newAttempt_shift c a.2 piece bb k n hr _ _ _ keys K tags d e0

/-- A new attempt commutes with the redraw. -/
theorem redraw_prepare (b k : ℕ) (P : Piece → AttemptPiece) (eta : Signer → Eta) (keys : Signer → AttemptKey M)
    (tags : Signer → AttemptTags M) (u : State M × Extra M) (hw : Wf u) :
    (redraw c a.2 piece u).bind (hostIX H E c a s piece (.inr (.prepare b k P eta keys tags))) =
      (hostIX H E c a s piece (.inr (.prepare b k P eta keys tags)) u).bind fun r =>
        (redraw c a.2 piece r.2).map fun t => (r.1, t) := by
  obtain ⟨st, e⟩ := u
  refine ext_mean fun g => ?_
  simp only [redraw, mean_bind, mean_map]
  by_cases hgood : ∃ bb n, st.batches[b]? = some bb ∧ st.nonces[k]? = some n ∧ bb.roles = n.roles
  · obtain ⟨bb, n, hb, hn, hr⟩ := hgood
    have hb' : ∀ ds es, (shS c a.2 piece ds es st e).batches[b]? = some (shiftBatch c piece (ds.getD b 0) bb) := by
      intro ds es; simp [shS_batches, List.getElem?_mapIdx, hb]
    have hl : ∀ ds es, mean (hostIX H E c a s piece (.inr (.prepare b k P eta keys tags))
        (shiftState c a.2 piece ds es (st, e))) g = mean (unif AttemptPiece) fun p => mean (unif Eta) fun eu =>
          mean (unif (Signer → AttemptKey M)) fun K =>
            g ((c.entry n.roles (prepT c a (shiftBatch c piece (ds.getD b 0) bb) k n P eta keys tags p eu K).tag).map
                ((prepT c a (shiftBatch c piece (ds.getD b 0) bb) k n P eta keys tags p eu K).maskedW1, ·),
              ({ shS c a.2 piece ds es st e with attempts := (shS c a.2 piece ds es st e).attempts ++
                  [prepT c a (shiftBatch c piece (ds.getD b 0) bb) k n P eta keys tags p eu K] },
                ⟨e.batchOf ++ [b], e.records⟩)) := by
      intro ds es
      rw [show shiftState c a.2 piece ds es (st, e) = (shS c a.2 piece ds es st e, e) from rfl]
      exact mean_hostIX_prepare H E c a s piece _ e b k P eta keys tags (hb' ds es) (by simpa using hn)
        (by simpa using hr) g
    simp only [hl]
    rw [mean_hostIX_prepare H E c a s piece st e b k P eta keys tags hb hn hr]
    simp only [List.length_append, List.length_singleton, mean_listUnif_succ]
    have key : ∀ p eu K, ∀ ds ∈ (listUnif Chi st.batches.length).support,
        ∀ es ∈ (listUnif M.F st.attempts.length).support, ∀ e0 : M.F,
        shiftState c a.2 piece ds (es ++ [e0])
            ({ st with attempts := st.attempts ++ [prepT c a bb k n P eta keys tags p eu K] },
              ⟨e.batchOf ++ [b], e.records⟩) =
          ({ shS c a.2 piece ds es st e with attempts := (shS c a.2 piece ds es st e).attempts ++
              [prepT c a (shiftBatch c piece (ds.getD b 0) bb) k n P eta keys tags p eu
                (moveAKeys c n.roles (ds.getD b 0) e0 (attemptValues a.2 n.X n.g (update P (lackedBy (c.role n.roles)) p))
                  (etaValues (c.role n.roles) eta eu) K)] }, ⟨e.batchOf ++ [b], e.records⟩) := by
      intro p eu K ds hds es hes e0
      rw [shiftState_addAttempt c a.2 piece st e hw _ b n hn ds es (listUnif_length hes) e0,
        shiftAttempt_prepT c a piece bb k n hr]
    have key2 : ∀ p eu K (d : Chi) (e0 : M.F),
        (c.entry n.roles (prepT c a bb k n P eta keys tags p eu K).tag).map
            ((prepT c a bb k n P eta keys tags p eu K).maskedW1, ·) =
          (c.entry n.roles (prepT c a (shiftBatch c piece d bb) k n P eta keys tags p eu
            (moveAKeys c n.roles d e0 (attemptValues a.2 n.X n.g (update P (lackedBy (c.role n.roles)) p))
              (etaValues (c.role n.roles) eta eu) K)).tag).map
            ((prepT c a (shiftBatch c piece d bb) k n P eta keys tags p eu
              (moveAKeys c n.roles d e0 (attemptValues a.2 n.X n.g (update P (lackedBy (c.role n.roles)) p))
                (etaValues (c.role n.roles) eta eu) K)).maskedW1, ·) := by
      intro p eu K d e0
      rw [← shiftAttempt_prepT c a piece bb k n hr]
      rfl
    let V : AttemptPiece → Signer → ModPair := fun p => attemptValues a.2 n.X n.g (update P (lackedBy (c.role n.roles)) p)
    let Et : Eta → Signer → Eta := fun eu => etaValues (c.role n.roles) eta eu
    let F : List Chi → List M.F → AttemptPiece → Eta → (Signer → AttemptKey M) → ℝ≥0∞ := fun ds es p eu K =>
      g ((c.entry n.roles (prepT c a (shiftBatch c piece (ds.getD b 0) bb) k n P eta keys tags p eu K).tag).map
          ((prepT c a (shiftBatch c piece (ds.getD b 0) bb) k n P eta keys tags p eu K).maskedW1, ·),
        ({ shS c a.2 piece ds es st e with attempts := (shS c a.2 piece ds es st e).attempts ++
            [prepT c a (shiftBatch c piece (ds.getD b 0) bb) k n P eta keys tags p eu K] },
          ⟨e.batchOf ++ [b], e.records⟩))
    symm
    calc _ = mean (unif AttemptPiece) (fun p => mean (unif Eta) fun eu => mean (unif (Signer → AttemptKey M)) fun K =>
          mean (listUnif Chi st.batches.length) fun ds => mean (listUnif M.F st.attempts.length) fun es =>
            mean (unif M.F) fun e0 => F ds es p eu (moveAKeys c n.roles (ds.getD b 0) e0 (V p) (Et eu) K)) := by
          refine congrArg _ (funext fun p => congrArg _ (funext fun eu => congrArg _ (funext fun K => ?_)))
          refine mean_congr _ fun ds hds => mean_congr _ fun es hes => congrArg _ (funext fun e0 => ?_)
          rw [key p eu K ds hds es hes e0, key2 p eu K (ds.getD b 0) e0]
      _ = mean (listUnif Chi st.batches.length) (fun ds => mean (listUnif M.F st.attempts.length) fun es =>
          mean (unif AttemptPiece) fun p => mean (unif Eta) fun eu => mean (unif (Signer → AttemptKey M)) fun K =>
            mean (unif M.F) fun e0 => F ds es p eu (moveAKeys c n.roles (ds.getD b 0) e0 (V p) (Et eu) K)) :=
          mean_reorder _ _ _ _ _ _ fun ds es p eu K e0 => F ds es p eu (moveAKeys c n.roles (ds.getD b 0) e0 (V p) (Et eu) K)
      _ = mean (listUnif Chi st.batches.length) (fun ds => mean (listUnif M.F st.attempts.length) fun es =>
          mean (unif AttemptPiece) fun p => mean (unif Eta) fun eu => mean (unif (Signer → AttemptKey M)) fun K =>
            F ds es p eu K) := by
          refine congrArg _ (funext fun ds => congrArg _ (funext fun es => congrArg _ (funext fun p =>
            congrArg _ (funext fun eu => ?_))))
          exact mean_moveAKeys c n.roles (ds.getD b 0) (V p) (Et eu) (F ds es p eu)
  · have hbad' : ∀ (ds : List Chi) (es : List M.F), ¬ ∃ bb n, (shS c a.2 piece ds es st e).batches[b]? = some bb ∧
        (shS c a.2 piece ds es st e).nonces[k]? = some n ∧ bb.roles = n.roles := by
      rintro ds es ⟨bb', n, hb, hn, hr⟩
      simp only [shS_batches, List.getElem?_mapIdx, Option.map_eq_some_iff] at hb
      obtain ⟨bb, hb, rfl⟩ := hb
      exact hgood ⟨bb, n, hb, hn, by simpa using hr⟩
    have hl : ∀ ds es, mean (hostIX H E c a s piece (.inr (.prepare b k P eta keys tags))
        (shiftState c a.2 piece ds es (st, e))) g = g (none, shiftState c a.2 piece ds es (st, e)) := fun ds es =>
      mean_hostIX_prepare_bad H E c a s piece _ e b k P eta keys tags (hbad' ds es) g
    simp only [hl]
    rw [mean_hostIX_prepare_bad H E c a s piece st e b k P eta keys tags hgood]
end PrepareRedraw
end Nunatak.Protocol
