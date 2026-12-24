import Nunatak.Engine.Proof.AssemblePlantLaw
/-! # The law of the late asks

When a batch that the simulator did not plant joins signing, it asks the ideal preprocessing for the batch, for each fresh nonce
and for each attempt. Each ask draws the hidden values of one slot, so the asks append the records from uniform hidden signing
fields. -/
noncomputable section
namespace Nunatak.Engine.Assemble
open Classical Function Common Nunatak.Protocol Nunatak.Engine.Laws Nunatak.Engine.SimHop
open LowerBounds.Exact
open scoped ENNReal
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 100000

section Loop
variable {Q σ α β V : Type} {R : Q → Type} (h : (x : Q) → σ → PMF (R x × σ))
/-- A loop whose answers are dropped and whose turn `n` draws slot `n` of a vector is one draw of the vector. -/
theorem mean_mapM_drop (f : ℕ → Prog Q R α) (k : Prog Q R β) (s : σ) (ν : PMF V) (G : ℕ → (Fin cap → V) → σ)
    (h0 : ∀ v, G 0 v = s) (N : ℕ) (hG : ∀ n < N, ∀ v, (lawWith h (f n) (G n v)).map Prod.snd =
      ν.map fun y => G (n + 1) (update v (toCap n) y)) (φ : β × σ → ℝ≥0∞) :
    mean (lawWith h ((List.range N).mapM f >>= fun _ => k) s) φ =
      mean (each cap fun _ => ν) fun v => mean (lawWith h k (G N v)) φ := by
  have e := loop_law (fun n => (lawWith h ((List.range n).mapM f) s).map Prod.snd)
    (fun n t => (lawWith h (f n) t).map Prod.snd) (fun _ => ν) G (fun v => by rw [h0]; exact PMF.pure_map _ _)
    (fun n => by
      simp only [lawWith_mapM_succ, PMF.map_bind, PMF.bind_map, PMF.map_comp]
      rfl) N hG
  have e' := congrArg (mean · fun t => mean (lawWith h k t) φ) e
  simp only [mean_map] at e'
  rw [mean_lawWith_seq, e']
end Loop

section Entries
variable {α : Type} (r : Role)
/-- The signer in the role, or the first signer for the dealer's role. -/
def signerIn : Signer := if r = 2 then 1 else 0
theorem macKeys_role (g : Piece → α) (u : Signer → α) : macKeys r (fun j => g (verifierPiece j)) u =
    macKeys r (fun j => if verifierPiece j = lackedBy r then u (signerIn r) else g (verifierPiece j))
      fun j => if verifierPiece j = lackedBy r then u (signerIn r) else g (verifierPiece j) := by
  funext j
  fin_cases r <;> fin_cases j <;> rfl
theorem etaValues_role (g : Piece → Eta) (e : Eta) :
    etaValues r (fun j => if pieceOf j = lackedBy r then 0 else g (pieceOf j)) e =
      fun j => if pieceOf j = lackedBy r then e else g (pieceOf j) := by
  funext j
  unfold etaValues
  split
  · rfl
  · next h => exact if_neg h
end Entries

variable {F : Field₂} {M : EtaMac}
section Records
variable (c : Corruption) (A : Mat) (roles : Roles) (kn : Piece → Seed F M) (x : Fin cap → NoncePiece) (b : BatchKey)
  (w : Fin cap → Trip M)
theorem at_nonce (K : Piece) (k : Fin cap) : (fieldsAt c roles kn (fieldsOf x b w) K).nonce k =
    if K = lackedBy (c.role roles) then x k else (kn K).nonce k := by
  unfold fieldsAt hiddenPiece; split <;> rfl
theorem at_attempt (K : Piece) (k : Fin cap) : (fieldsAt c roles kn (fieldsOf x b w) K).attempt k =
    if K = lackedBy (c.role roles) then (w k).1 else (kn K).attempt k := by
  unfold fieldsAt hiddenPiece; split <;> rfl
theorem at_eta (K : Piece) (k : Fin cap) : (fieldsAt c roles kn (fieldsOf x b w) K).eta k =
    if K = lackedBy (c.role roles) then (w k).2.1 else (kn K).eta k := by
  unfold fieldsAt hiddenPiece; split <;> rfl
theorem at_batchKey (K : Piece) : (fieldsAt c roles kn (fieldsOf x b w) K).batchKey =
    if K = lackedBy (c.role roles) then b else (kn K).batchKey := by
  unfold fieldsAt hiddenPiece; split <;> rfl
theorem at_attemptKey (K : Piece) (k : Fin cap) : (fieldsAt c roles kn (fieldsOf x b w) K).attemptKey k =
    if K = lackedBy (c.role roles) then (w k).2.2 else (kn K).attemptKey k := by
  unfold fieldsAt hiddenPiece; split <;> rfl
/-- The record of fresh nonce `k` with the hidden piece `y`. -/
def lateNonce (k : ℕ) (y : NoncePiece) : Protocol.NonceRec :=
  nonceRec roles (fieldsAt c roles kn (fieldsOf (fun _ => y) 0 fun _ => (0 : Trip M))) k
/-- The record of attempt `t` with the hidden values `y`. -/
def lateAttempt (B : Protocol.BatchRec) (idx : ℕ) (n : Protocol.NonceRec) (t : ℕ) (tags : Signer → AttemptTags M)
    (y : Trip M) : Protocol.AttemptRec M := attemptRec c A B idx n (fieldsAt c roles kn (fieldsOf 0 0 fun _ => y)) t tags
theorem nonceRec_late (k : ℕ) :
    nonceRec roles (fieldsAt c roles kn (fieldsOf x b w)) k = lateNonce c roles kn k (x (toCap k)) := by
  simp only [lateNonce, nonceRec, at_nonce]
theorem attemptRec_late (B : Protocol.BatchRec) (idx : ℕ) (n : Protocol.NonceRec) (t : ℕ) (tags : Signer → AttemptTags M) :
    attemptRec c A B idx n (fieldsAt c roles kn (fieldsOf x b w)) t tags = lateAttempt c A roles kn B idx n t tags (w (toCap t)) := by
  simp only [lateAttempt, attemptRec, at_attempt, at_eta, at_attemptKey]
theorem batchRec_late (piece : Party → ModPair) (u : Signer → BatchKey) (tags : Signer → Fin 256 → Tag) :
    batchRec c piece roles (fieldsAt c roles kn (fieldsOf x (u (signerIn (c.role roles))) w)) tags =
      newBatch c piece roles (fun j => (kn (verifierPiece j)).batchKey) u tags := by
  simp only [batchRec, newBatch, at_batchKey, macKeys_role (c.role roles) (fun K => (kn K).batchKey) u]
end Records

section Asks
variable [EarlyRule] (H : Bytes → Out) (E : Rho → Mat) (c : Corruption) (a : Rho × Mat) (s : Pair) (named : Party → ModPair)
  {roles : Roles} (kn : Piece → Seed F M) {nb : ℕ} {B : Protocol.BatchRec} {st : Protocol.State M}
theorem late_nonce (hb : st.batches[nb]? = some B) (hr : B.roles = roles) (k : ℕ) :
    (lawWith (idealParties H E c a s named) (askIdeal (EW H E)
      (.nonce nb fun L => if L = lackedBy (c.role roles) then 0 else (kn L).nonce (toCap k))) st).map Prod.snd =
      (unif NoncePiece).map fun y => { st with nonces := st.nonces ++ [lateNonce c roles kn k y] } := by
  refine (congrArg (PMF.map Prod.snd) ((lawWith_call _ _ _).trans (ideal_nonce H E c a s named _ hb))).trans ?_
  rw [PMF.map_comp]
  refine congrArg (PMF.map · _) (funext fun y => ?_)
  simp only [Function.comp, hr, update_hole, lateNonce, nonceRec, at_nonce]
theorem late_prepare (hb : st.batches[nb]? = some B) (hr : B.roles = roles) {idx : ℕ} {n : Protocol.NonceRec}
    (hn : st.nonces[idx]? = some n) (hnr : n.roles = roles) (t : ℕ) (tags : Signer → AttemptTags M) :
    (lawWith (idealParties H E c a s named) (askIdeal (EW H E) (.prepare nb idx
      (fun L => if L = lackedBy (c.role roles) then 0 else (kn L).attempt (toCap t))
      (fun j => if pieceOf j = lackedBy (c.role roles) then 0 else (kn (pieceOf j)).eta (toCap t))
      (fun j => (kn (verifierPiece j)).attemptKey (toCap t)) tags)) st).map Prod.snd =
      (unif (Trip M)).map fun y => { st with attempts := st.attempts ++ [lateAttempt c a.2 roles kn B idx n t tags y] } := by
  refine (congrArg (PMF.map Prod.snd) (lawWith_call _ _ _)).trans (ext_mean fun φ => ?_)
  rw [mean_map, mean_map]
  refine Eq.trans ?_ ((mean_unif_prod _).trans (mean_congr _ fun p _ => (mean_unif_prod _).trans
    (mean_congr _ fun e _ => (mean_unif_slot (signerIn (c.role roles)) _).symm))).symm
  unfold idealParties
  simp only [Protocol.parties, hb, hn, if_pos (hr.trans hnr.symm)]
  refine (congrArg (mean · _) (law_sample_bind _ _)).trans ((mean_bind _ _ _).trans (mean_congr _ fun p _ => ?_))
  refine (congrArg (mean · _) (law_sample_bind _ _)).trans ((mean_bind _ _ _).trans (mean_congr _ fun e _ => ?_))
  refine (congrArg (mean · _) (law_sample_bind _ _)).trans ((mean_bind _ _ _).trans (mean_congr _ fun u _ => ?_))
  refine (congrArg (mean · _) (law_pure _)).trans ((mean_pure _ _).trans (congrArg φ ?_))
  simp only [hnr, update_hole, lateAttempt, attemptRec, newAttempt, at_attempt, at_eta, at_attemptKey,
    etaValues_role (c.role roles) (fun K => (kn K).eta (toCap t)),
    macKeys_role (c.role roles) (fun K => (kn K).attemptKey (toCap t)) u]
end Asks

theorem late_eq (W : World) (c : Corruption) (seedP : Piece → Sid → Seed F M) (rq : Request) (sd : Sid) (zr : RState F M)
    (z : SimState F M) : late W c seedP rq sd zr z =
    (askIdeal W (.batch rq.plan.roles (fun j => (seedP (verifierPiece j) sd).batchKey)
      fun i => ((partTags zr.runs rq.plan.roles sd i).map (·.1)).getD 0) >>= fun _ =>
    (List.range rq.plan.fresh).mapM (fun k => askIdeal W (.nonce z.counts.1
      fun L => if L = lackedBy (c.role rq.plan.roles) then 0 else (seedP L sd).nonce (toCap k))) >>= fun _ =>
    (List.range rq.plan.attempts.length).mapM (fun t => askIdeal W (.prepare z.counts.1
      (placeNo zr.index z.counts.2.1 rq.plan (rq.plan.placeOf t))
      (fun L => if L = lackedBy (c.role rq.plan.roles) then 0 else (seedP L sd).attempt (toCap t))
      (fun j => if pieceOf j = lackedBy (c.role rq.plan.roles) then 0 else (seedP (pieceOf j) sd).eta (toCap t))
      (fun j => (seedP (verifierPiece j) sd).attemptKey (toCap t))
      fun i => ((partTags zr.runs rq.plan.roles sd i).map fun tg => tg.2 (toCap t)).getD 0)) >>= fun _ =>
    pure ({ z with counts := (z.counts.1 + 1, z.counts.2.1 + rq.plan.fresh, z.counts.2.2 + rq.plan.attempts.length) },
      (List.range rq.plan.fresh).map (z.counts.2.1 + ·), (List.range rq.plan.attempts.length).map (z.counts.2.2 + ·))) := rfl

/-- **The law of the late asks.** -/
theorem lateLaw_holds : LateLaw := by
  intro _ H E F M c a s named seedP rq sd zr zs st hOk hcnt hold
  have c₁ : zs.counts.1 = st.batches.length := by rw [hcnt]
  have c₂ : zs.counts.2.1 = st.nonces.length := by rw [hcnt]
  have ef (ω : Fields M) : (fun K => (seedsWith c rq.plan.roles sd seedP ω K sd).fields) =
      fieldsAt c rq.plan.roles (fun K => seedP K sd) ω := by
    funext K
    unfold seedsWith fieldsAt
    by_cases hK : K = hiddenPiece c rq.plan.roles
    · rw [if_pos ⟨hK, rfl⟩, if_pos hK]; rfl
    · rw [if_neg fun h => hK h.1, if_neg hK]
  refine ext_mean fun φ => ?_
  rw [mean_map, mean_unif_fieldsOf, late_eq]
  refine (mean_lawWith_call_seq _ _ _ _ _).trans ?_
  rw [ideal_batch, mean_map]
  refine Eq.trans (mean_congr _ fun u _ => ?_) (mean_unif_slot (signerIn (c.role rq.plan.roles)) _)
  generalize hB : newBatch c (truePiece c s named) rq.plan.roles (fun j => (seedP (verifierPiece j) sd).batchKey) u
    (fun i => ((partTags zr.runs rq.plan.roles sd i).map (·.1)).getD 0) = B
  have hr : B.roles = rq.plan.roles := hB ▸ rfl
  have hb : (st.batches ++ [B])[zs.counts.1]? = some B := by rw [c₁]; exact List.getElem?_concat_length
  dsimp only
  rw [mean_mapM_drop _ _ _ _ (unif NoncePiece) (fun n v => ⟨st.batches ++ [B],
    st.nonces ++ (List.range n).map fun k => lateNonce c rq.plan.roles (fun K => seedP K sd) k (v (toCap k)), st.attempts, st.log⟩)
    (fun _ => by simp only [List.range_zero, List.map_nil, List.append_nil]) _ fun n hn v => ?_, Ladder.each_unif]
  swap
  · rw [late_nonce H E c a s named (fun K => seedP K sd) (by exact hb) hr]
    refine congrArg (PMF.map · _) (funext fun y => ?_)
    simp only [List.range_succ, List.map_append, List.map_singleton, update_self, List.append_assoc,
      map_update (lt_of_lt_of_le hn hOk.1) (fun _ h => List.mem_range.1 h) (lateNonce c rq.plan.roles fun K => seedP K sd)]
  refine mean_congr _ fun x _ => ?_
  generalize hN : st.nonces ++ (List.range rq.plan.fresh).map
    (fun k => lateNonce c rq.plan.roles (fun K => seedP K sd) k (x (toCap k))) = N
  have held (t : ℕ) (ht : t < rq.plan.attempts.length) :
      ∃ n, N[placeNo zr.index zs.counts.2.1 rq.plan (rq.plan.placeOf t)]? = some n ∧ n.roles = rq.plan.roles := by
    unfold placeNo
    rw [← hN]
    split
    · next hf =>
      rw [c₂, List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left, List.getElem?_map,
        List.getElem?_range hf]
      exact ⟨_, rfl, rfl⟩
    · next hf =>
      obtain ⟨y, hy⟩ := oldAt_some (place_lt hOk ht) hf
      obtain ⟨idx, n, h₁, h₂, h₃⟩ := hold _ y hy
      rw [hy, Option.bind_some, ← indexOf_eq, h₁, Option.getD_some]
      exact ⟨n, (List.getElem?_append_left (List.getElem?_eq_some_iff.1 h₂).1).trans h₂, h₃⟩
  rw [mean_mapM_drop _ _ _ _ (unif (Trip M)) (fun n v => ⟨st.batches ++ [B], N,
    st.attempts ++ (List.range n).map fun t => lateAttempt c a.2 rq.plan.roles (fun K => seedP K sd) B
      (placeNo zr.index zs.counts.2.1 rq.plan (rq.plan.placeOf t))
      (N.getD (placeNo zr.index zs.counts.2.1 rq.plan (rq.plan.placeOf t)) (noNonce rq.plan.roles)) t
      (fun i => ((partTags zr.runs rq.plan.roles sd i).map fun tg => tg.2 (toCap t)).getD 0) (v (toCap t)), st.log⟩)
    (fun _ => by simp only [List.range_zero, List.map_nil, List.append_nil]) _ fun n hn v => ?_, Ladder.each_unif]
  swap
  · obtain ⟨r, h₁, h₂⟩ := held n hn
    have e : N.getD (placeNo zr.index zs.counts.2.1 rq.plan (rq.plan.placeOf n)) (noNonce rq.plan.roles) = r := by
      rw [List.getD_eq_getElem?_getD, h₁]; rfl
    rw [late_prepare H E c a s named (fun K => seedP K sd) (by exact hb) hr (by exact h₁) h₂]
    refine congrArg (PMF.map · _) (funext fun y => ?_)
    simp only [List.range_succ, List.map_append, List.map_singleton, update_self, List.append_assoc, e,
      map_update (lt_of_lt_of_le hn hOk.2.2.1) (fun _ h => List.mem_range.1 h) fun t (y : Trip M) =>
        lateAttempt c a.2 rq.plan.roles (fun K => seedP K sd) B (placeNo zr.index zs.counts.2.1 rq.plan (rq.plan.placeOf t))
          (N.getD (placeNo zr.index zs.counts.2.1 rq.plan (rq.plan.placeOf t)) (noNonce rq.plan.roles)) t
          (fun i => ((partTags zr.runs rq.plan.roles sd i).map fun tg => tg.2 (toCap t)).getD 0) y]
  refine mean_congr _ fun w _ => (mean_lawWith_pure _ _ _ _).trans (congrArg φ ?_)
  rw [ideal_eq, ef]
  dsimp only
  rw [batchRec_tags c _ _ _ (tags' := fun i => ((partTags zr.runs rq.plan.roles sd i).map (·.1)).getD 0)
    fun h => by simp only [if_pos h], batchRec_late, hB, List.map_congr_left fun k _ => nonceRec_late c _ _ x _ w k, hN, ← c₂]
  congr 3
  refine List.map_congr_left fun t ht => ?_
  obtain ⟨r, h₁, h₂⟩ := held t (List.mem_range.1 ht)
  rw [List.getD_eq_getElem?_getD, h₁, Option.getD_some, ← attemptRec_late c a.2 _ _ x (u (signerIn (c.role rq.plan.roles))) w]
  exact attemptRec_tags c a.2 B _ _ t fun h => by simp only [if_pos (h₂ ▸ h)]
end Nunatak.Engine.Assemble
