import Nunatak.Engine.Proof.SimHop.A1Sign
import Nunatak.Engine.Proof.SimHop.A1Walk
import Nunatak.Engine.Proof.SimHop.Fill
/-! # Records from signing fields, and a batch that joins the compact numbering

The records of a batch, its fresh nonces and its attempts read, of the seeds, only their signing fields (`batchRec`,
`nonceRec`, `attemptRec`; `ideal_eq`). When a batch whose records the ideal state holds joins signing, the renaming grows by
their numbers, and the renamed state grows by the records that `ideal` appends (`join_rename`). -/
noncomputable section
namespace Nunatak.Engine.SimHop
open Classical Function Common Nunatak.Protocol

variable {F : Field₂} {M : EtaMac}

/-! ## Records -/
section Records
variable (c : Corruption) (A : Mat) (piece : Party → ModPair)

/-- The record of a batch from the signing fields `f` of each piece, with the tags `tags` of a corrupt dealer. -/
def batchRec (roles : Roles) (f : Piece → Laws.Fields M) (tags : Signer → Fin 256 → Tag) : Protocol.BatchRec :=
  newBatch c piece roles (fun i => (f (verifierPiece i)).batchKey) (fun i => (f (verifierPiece i)).batchKey) tags
/-- The record of fresh nonce `k` from the signing fields of each piece. -/
def nonceRec (roles : Roles) (f : Piece → Laws.Fields M) (k : ℕ) : Protocol.NonceRec :=
  ⟨roles, fun K => (f K).nonce (toCap k), gOf fun K => (f K).nonce (toCap k), fun _ => none, fun _ => false⟩
/-- The record of attempt `t` of batch `b` on the nonce `n` with number `idx`, from the signing fields of each piece. -/
def attemptRec (b : Protocol.BatchRec) (idx : ℕ) (n : Protocol.NonceRec) (f : Piece → Laws.Fields M) (t : ℕ)
    (tags : Signer → AttemptTags M) : Protocol.AttemptRec M :=
  newAttempt c A b idx n (fun K => (f K).attempt (toCap t)) (fun i => (f (pieceOf i)).eta (toCap t))
    (w1Of (x's A n.X (fun K => maskImage A ((f K).attempt (toCap t))) fun K => dither'Of ((f K).attempt (toCap t))) +
      (f (pieceOf 0)).eta (toCap t) + (f (pieceOf 1)).eta (toCap t))
    (fun i => (f (verifierPiece i)).attemptKey (toCap t)) (fun i => (f (verifierPiece i)).attemptKey (toCap t)) tags
/-- The tags for signing in the part that signer `i`'s run of the batch took. -/
def partTags (runs : List (Run F M)) (roles : Roles) (sd : Sid) (i : Signer) :
    Option ((Fin 256 → Tag) × (Fin cap → AttemptTags M)) :=
  ((runs.find? fun r => r.me = i ∧ r.sid = some sd ∧ r.party = roles (roleOf i)).bind (·.st.part)).bind (Part.tags F M)
/-- The number that an index gives a nonce, by its batch and place. -/
def look (lx : Index) (x : Sid × ℕ) : Option ℕ := (lx.find? (·.1 = x)).map (·.2)
/-- The number in signing of the nonce at place `j` of a plan, when its fresh nonces have the numbers from `base` on. -/
def placeNo (lx : Index) (base : ℕ) (plan : Plan) (j : ℕ) : ℕ :=
  if j < plan.fresh then base + j else ((plan.oldAt j).bind fun x => look lx (x.1, x.2.val)).getD 0
/-- A record of a nonce where a state holds none. -/
def noNonce (roles : Roles) : Protocol.NonceRec := ⟨roles, 0, 0, fun _ => none, fun _ => false⟩

theorem indexOf_eq (z : RState F M) (x : Sid × ℕ) : z.indexOf x = look z.index x := rfl
theorem pindexOf_eq (ps : PState F M) (x : Sid × ℕ) : ps.indexOf x = look ps.index x := rfl

/-- `ideal` appends the records from the signing fields of the seeds at the batch's name. -/
theorem ideal_eq (seedP : Piece → Sid → Seed F M) (rq : Request) (sd : Sid) (z : RState F M) (st : Protocol.State M) :
    ideal c A piece seedP rq sd z st =
      let f := fun K => (seedP K sd).fields
      let tg := fun i => if c.At rq.plan.roles 0 then partTags z.runs rq.plan.roles sd i else none
      let b := batchRec c piece rq.plan.roles f fun i => ((tg i).map (·.1)).getD 0
      let nonces := st.nonces ++ (List.range rq.plan.fresh).map (nonceRec rq.plan.roles f)
      (⟨st.batches ++ [b], nonces, st.attempts ++ (List.range rq.plan.attempts.length).map fun t =>
          attemptRec c A b (placeNo z.index st.nonces.length rq.plan (rq.plan.placeOf t))
            (nonces.getD (placeNo z.index st.nonces.length rq.plan (rq.plan.placeOf t)) (noNonce rq.plan.roles)) f t
            fun i => ((tg i).map fun x => x.2 (toCap t)).getD 0, st.log⟩,
        (List.range rq.plan.fresh).map (st.nonces.length + ·)) := rfl

theorem attemptRec_congr (b : Protocol.BatchRec) (idx : ℕ) {n n' : Protocol.NonceRec} (h : fixedOf n = fixedOf n')
    (f : Piece → Laws.Fields M) (t : ℕ) (tags : Signer → AttemptTags M) :
    attemptRec c A b idx n f t tags = attemptRec c A b idx n' f t tags := by
  obtain ⟨r, X, g, l, s⟩ := n
  obtain ⟨r', X', g', l', s'⟩ := n'
  simp only [fixedOf, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl⟩ := h
  rfl
theorem attemptRec_nonce (b : Protocol.BatchRec) (idx : ℕ) (n : Protocol.NonceRec) (f : Piece → Laws.Fields M) (t : ℕ)
    (tags : Signer → AttemptTags M) : (attemptRec c A b idx n f t tags).nonce = idx := rfl
theorem rename_attemptRec (nn : List ℕ) (b : Protocol.BatchRec) (idx : ℕ) (n : Protocol.NonceRec) (f : Piece → Laws.Fields M)
    (t : ℕ) (tags : Signer → AttemptTags M) :
    renameAttempt nn (attemptRec c A b idx n f t tags) = attemptRec c A b (nn.idxOf idx) n f t tags := rfl
theorem attemptRec_tags (b : Protocol.BatchRec) (idx : ℕ) {n : Protocol.NonceRec} (f : Piece → Laws.Fields M) (t : ℕ)
    {tags tags' : Signer → AttemptTags M} (h : c.At n.roles 0 → tags = tags') :
    attemptRec c A b idx n f t tags = attemptRec c A b idx n f t tags' := by
  by_cases hc : c.At n.roles 0
  · rw [h hc]
  · simp only [attemptRec, newAttempt, if_neg hc]
theorem batchRec_tags (roles : Roles) (f : Piece → Laws.Fields M) {tags tags' : Signer → Fin 256 → Tag}
    (h : c.At roles 0 → tags = tags') : batchRec c piece roles f tags = batchRec c piece roles f tags' := by
  by_cases hc : c.At roles 0
  · rw [h hc]
  · simp only [batchRec, newBatch, if_neg hc]
theorem renameNonce_nonceRec (na : List ℕ) (roles : Roles) (f : Piece → Laws.Fields M) (k : ℕ) :
    renameNonce na (nonceRec roles f k) = nonceRec roles f k := rfl
theorem fixedOf_renameNonce (na : List ℕ) (n : Protocol.NonceRec) : fixedOf (renameNonce na n) = fixedOf n := rfl
end Records

/-! ## The index in the compact numbering -/

/-- The index with each number replaced by its place. -/
def places (lx : Index) : Index := lx.zipIdx.map fun p => (p.1.1, p.2)

theorem look_zipIdx (lx : Index) (n : ℕ) (x : Sid × ℕ) :
    look ((lx.zipIdx n).map fun p => (p.1.1, p.2)) x = (lx.findIdx? (·.1 = x)).map (n + ·) := by
  induction lx generalizing n with
  | nil => rfl
  | cons e l ih =>
    by_cases h : e.1 = x
    · simp [look, List.zipIdx_cons, h, List.findIdx?_cons]
    · have := ih (n + 1)
      simp only [look] at this
      simp only [look, List.zipIdx_cons, List.map_cons, List.find?_cons, h, decide_false, List.findIdx?_cons, this,
        Bool.false_eq_true, if_false, Option.map_map]
      congr 1; funext k; simp only [Function.comp]; omega

theorem look_findIdx (lx : Index) (x : Sid × ℕ) : look lx x = (lx.findIdx? (·.1 = x)).bind fun i => (lx.map (·.2))[i]? := by
  induction lx with
  | nil => rfl
  | cons e l ih =>
    by_cases h : e.1 = x
    · simp [look, h, List.findIdx?_cons]
    · simp only [look] at ih
      simp only [look, List.find?_cons, h, decide_false, List.findIdx?_cons, ih, Bool.false_eq_true, if_false]
      cases l.findIdx? (·.1 = x) <;> simp

theorem look_places {lx : Index} (hn : (lx.map (·.2)).Nodup) (x : Sid × ℕ) :
    look (places lx) x = (look lx x).map (lx.map (·.2)).idxOf := by
  rw [places, look_zipIdx, look_findIdx]
  cases h : lx.findIdx? (·.1 = x) with
  | none => rfl
  | some i =>
    have hi : i < (lx.map (·.2)).length := by simpa using (List.findIdx?_eq_some_iff_getElem.1 h).1
    simp only [Option.map_some, zero_add, Option.bind_some, List.getElem?_eq_getElem hi, List.Nodup.idxOf_getElem hn]

theorem look_mem {lx : Index} {x : Sid × ℕ} {m : ℕ} (h : look lx x = some m) : (x, m) ∈ lx := by
  simp only [look, Option.map_eq_some_iff] at h
  obtain ⟨e, he, rfl⟩ := h
  have := List.find?_some he
  simp only [decide_eq_true_eq] at this
  rw [← this]; exact List.mem_of_find?_eq_some he

theorem look_of_mem {lx : Index} {x : Sid × ℕ} {m : ℕ} (h : (x, m) ∈ lx) : ∃ m', look lx x = some m' := by
  cases e : lx.find? (·.1 = x) with
  | none => exact absurd (List.find?_eq_none.1 e _ h) (by simp)
  | some y => exact ⟨y.2, by simp [look, e]⟩

theorem look_append_of_some {lx : Index} {x : Sid × ℕ} {m : ℕ} (h : look lx x = some m) (l : Index) :
    look (lx ++ l) x = some m := by
  simp only [look, Option.map_eq_some_iff] at h ⊢
  obtain ⟨e, he, rfl⟩ := h
  exact ⟨e, by rw [List.find?_append, he]; rfl, rfl⟩

theorem mem_places {lx : Index} {x : Sid × ℕ} {i : ℕ} (h : (x, i) ∈ places lx) : ∃ m, (x, m) ∈ lx := by
  simp only [places, List.mem_map, Prod.mk.injEq] at h
  obtain ⟨p, hp, rfl, -⟩ := h
  exact ⟨p.1.2, (List.mem_zipIdx' hp).2 ▸ List.getElem_mem _⟩

theorem entries_snd (sd : Sid) {n : ℕ} {idx : List ℕ} (h : idx.length = n) : (entries sd n idx).map (·.2) = idx := by
  apply List.ext_getElem <;> simp [entries, h]

theorem mem_entries {sd : Sid} {n : ℕ} {idx : List ℕ} {e : (Sid × ℕ) × ℕ} (h : e ∈ entries sd n idx) :
    e.1.1 = sd ∧ e.1.2 < n ∧ idx[e.1.2]? = some e.2 := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem h
  simp only [entries, List.length_zipWith, List.length_range, lt_min_iff] at hi
  simp [entries, hi.1, hi.2]

theorem look_entries {lx : Index} {sd : Sid} (hk : ∀ e ∈ lx, e.1.1 ≠ sd) {n k : ℕ} {idx : List ℕ} (h : idx.length = n)
    (hkn : k < n) : look (lx ++ entries sd n idx) (sd, k) = idx[k]? := by
  have h1 : lx.find? (·.1 = (sd, k)) = none := List.find?_eq_none.2 fun e he => by
    simp only [decide_eq_true_eq]; intro e'; exact hk e he (by rw [e'])
  have hm : ((sd, k), idx[k]) ∈ entries sd n idx := by
    rw [entries, List.mem_iff_getElem]; exact ⟨k, by simp [h, hkn], by simp⟩
  obtain ⟨m, hm'⟩ := look_of_mem hm
  have := (mem_entries (look_mem hm')).2.2
  simp only [look, List.find?_append, h1, Option.none_or] at hm' ⊢
  rw [hm', ← this]

theorem places_append (lx : Index) (sd : Sid) {n : ℕ} {idx : List ℕ} (h : idx.length = n) :
    places (lx ++ entries sd n idx) = places lx ++ entries sd n ((List.range n).map (lx.length + ·)) := by
  simp only [places, List.zipIdx_append, List.map_append, List.append_cancel_left_eq]
  apply List.ext_getElem <;> simp [entries, h]
end Nunatak.Engine.SimHop
