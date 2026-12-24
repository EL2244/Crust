import Nunatak.Engine.Proof.SimHop.Settle
import Nunatak.Engine.Proof.AssembleReads
/-! # The records of a planted batch at its joining have one law

The kernel that draws the hidden signing fields afresh and the kernel of a planted batch's waiting values read the same pieces
once the batch's old nonces have joined signing. They differ only in slots past the plan, which the records do not read. -/
noncomputable section
namespace Nunatak.Engine.Assemble
open Classical Function Common Nunatak.Protocol Nunatak.Engine.Laws Nunatak.Engine.Posterior
open Nunatak.Engine.SimHop
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 100000
variable {F : Field₂} {M : EtaMac}

/-- Seeds that agree at a request's name and at its old names give its batch the same pieces. -/
theorem samePieces_of {rq : Request} {sd : Sid} {v v' : Sid → Seed F M}
    (h : ∀ s', (s' = sd ∨ s' ∈ rq.plan.old.map (·.1)) → v s' = v' s') : SamePieces rq sd v v' := by
  refine ⟨by rw [h sd (.inl rfl)], by rw [h sd (.inl rfl)], by rw [h sd (.inl rfl)], funext fun j => ?_⟩
  unfold noncePiece
  split
  · rw [h sd (.inl rfl)]
  · next s n hj => rw [h s (.inr (List.mem_map_of_mem (f := (·.1)) (oldAt_mem hj)))]

/-- Two settings of one batch whose seeds give the batch the same pieces. -/
structure Near (S S' : Setting F M) : Prop where
  A : S.A = S'.A
  rq : S.rq = S'.rq
  sid : S.sid = S'.sid
  i : S.i = S'.i
  own : SamePieces S.rq S.sid S.own S'.own
  seedC : SamePieces S.rq S.sid S.seedC S'.seedC
  key : S.key = S'.key
  old : ∀ x ∈ S.rq.plan.old, x.1 ≠ S.sid → (S.old x.1).nonce x.2 = (S'.old x.1).nonce x.2

namespace Near
variable {S S' : Setting F M} (h : Near S S') (ω : Hidden M)
include h
theorem alike : Alike { S with own := S'.own, seedC := S'.seedC } S' := ⟨h.A, h.rq, h.sid, h.i, rfl, rfl, h.key, h.old⟩
theorem seeds (L : Piece) : SamePieces S.rq S.sid (S.seeds ω L) (S'.seeds ω L) := by
  unfold Setting.seeds
  rw [← h.i]
  split
  · exact h.own
  · split
    · exact h.seedC
    · exact h.alike.hidden ω
theorem tags : S.tags ω = S'.tags ω := by
  refine Eq.trans ?_ (h.alike.tags ω)
  have e : signingTags S.A S.rq S.sid S.own (S.hiddenSeed ω) (pieceOf S.i) S.key =
      signingTags S.A S.rq S.sid S'.own (S.hiddenSeed ω) (pieceOf S.i) S.key := by
    unfold signingTags
    rw [h.own.piece, h.own.attempt, h.own.eta]
  exact congrArg (fun T : Tags M => ((T.1, fun a => if a.val < S.rq.plan.attempts.length then T.2 a else 0) : Tags M)) e
theorem w1At : S.w1At ω = S'.w1At ω := by
  funext a
  unfold Setting.w1At
  rw [← h.A, ← h.rq, ← h.sid]
  simp only [(h.seeds ω _).piece, (h.seeds ω _).attempt]
omit ω in
theorem kernel : S.kernel = S'.kernel := by
  funext g U w
  have e1 : S.tagValue = S'.tagValue := by
    funext a; unfold Setting.tagValue; rw [← h.A, ← h.rq, ← h.sid, ← h.i, h.own.piece, h.own.attempt]
  have e2 : S.ownEta = S'.ownEta := by funext a; unfold Setting.ownEta; rw [← h.sid, h.own.eta]
  unfold Setting.kernel
  rw [← h.rq, ← h.sid, ← h.key, e1, e2]
  simp only [(h.seeds _ _).nonce, h.w1At]
end Near

/-- The kernel reads the roundings of the plan's fresh nonces and the masked high bits of the plan's attempts alone. -/
theorem kernel_args (S : Setting F M) {g g' : Fin cap → Vec 5 (ZMod 8)} (U : Tags M) {w w' : Fin cap → Eta}
    (hg : ∀ k : Fin cap, k.val < S.rq.plan.fresh → g k = g' k)
    (hw : ∀ a : Fin cap, a.val < S.rq.plan.attempts.length → w a = w' a) : S.kernel g U w = S.kernel g' U w' := by
  have e₁ : (fun x : Fin cap → NoncePiece => ∀ k : Fin cap, k.val < S.rq.plan.fresh →
      Nunatak.gOf (fun L => (S.seeds (shell x 0) L S.sid).nonce k) = g k) =
      fun x => ∀ k : Fin cap, k.val < S.rq.plan.fresh →
        Nunatak.gOf (fun L => (S.seeds (shell x 0) L S.sid).nonce k) = g' k :=
    funext fun x => propext (forall_congr' fun k => forall_congr' fun hk => by rw [hg k hk])
  have e₂ (x : Fin cap → NoncePiece) (p : Fin cap → AttemptPiece) (e : Fin cap → Eta) :
      (fun a : Fin cap => if a.val < S.rq.plan.attempts.length then w a - S.w1At (shell x p) a - S.ownEta a else e a) =
      fun a => if a.val < S.rq.plan.attempts.length then w' a - S.w1At (shell x p) a - S.ownEta a else e a :=
    funext fun a => by
      split
      · next ha => rw [hw a ha]
      · rfl
  unfold Setting.kernel
  simp only [e₁, e₂]

/-- The records of a batch read its seeds only at the plan's fresh nonces and attempts, and the keys of the batch. -/
theorem ideal_slots (c : Corruption) (A : Mat) (piece : Party → ModPair) {v v' : Piece → Sid → Seed F M} (rq : Request)
    (sd : Sid) (z : RState F M) (st : Protocol.State M) (hb : ∀ K, (v K sd).batchKey = (v' K sd).batchKey)
    (hn : ∀ K, ∀ k < rq.plan.fresh, (v K sd).nonce (toCap k) = (v' K sd).nonce (toCap k))
    (ha : ∀ K, ∀ t < rq.plan.attempts.length, (v K sd).attempt (toCap t) = (v' K sd).attempt (toCap t) ∧
      (v K sd).eta (toCap t) = (v' K sd).eta (toCap t) ∧ (v K sd).attemptKey (toCap t) = (v' K sd).attemptKey (toCap t)) :
    ideal c A piece v rq sd z st = ideal c A piece v' rq sd z st := by
  have e : ((List.range rq.plan.fresh).map fun k => (⟨rq.plan.roles, fun K => (v K sd).nonce (toCap k),
        Nunatak.gOf fun K => (v K sd).nonce (toCap k), fun _ => none, fun _ => false⟩ : Protocol.NonceRec)) =
      (List.range rq.plan.fresh).map fun k => (⟨rq.plan.roles, fun K => (v' K sd).nonce (toCap k),
        Nunatak.gOf fun K => (v' K sd).nonce (toCap k), fun _ => none, fun _ => false⟩ : Protocol.NonceRec) :=
    List.map_congr_left fun k hk => by simp only [hn _ k (List.mem_range.1 hk)]
  unfold ideal
  dsimp only
  rw [e]
  simp only [hb]
  congr 3
  refine List.map_congr_left fun t ht => ?_
  simp only [(ha _ t (List.mem_range.1 ht)).1, (ha _ t (List.mem_range.1 ht)).2.1, (ha _ t (List.mem_range.1 ht)).2.2]

/-- The records of a well-formed batch, each of whose attempts has a record, do not read the slots that `trim` sets to zero. -/
theorem ideal_trim (c : Corruption) (A : Mat) (piece : Party → ModPair) (seedP : Piece → Sid → Seed F M) {rq : Request}
    (sd : Sid) (z : RState F M) (st : Protocol.State M) {planted : Sid → Option Request} (hOk : rq.plan.Ok)
    (hrec : ∀ t < rq.plan.attempts.length, HasRecord planted rq (rq.plan.placeOf t)) (ω : Fields M) :
    ideal c A piece (seedsWith c rq.plan.roles sd seedP (trim planted rq ω)) rq sd z st =
      ideal c A piece (seedsWith c rq.plan.roles sd seedP ω) rq sd z st := by
  refine ideal_slots c A piece rq sd z st (fun K => ?_) (fun K k hk => ?_) fun K t ht => ?_ <;> unfold seedsWith <;> split
  · rfl
  · rfl
  · have e : (toCap k).val = k := Nat.mod_eq_of_lt (lt_of_lt_of_le hk hOk.1)
    exact if_pos (e.symm ▸ hk)
  · rfl
  · have e : (toCap t).val = t := Nat.mod_eq_of_lt (lt_of_lt_of_le ht hOk.2.2.1)
    have kept : (toCap t).val < rq.plan.attempts.length ∧ HasRecord planted rq (rq.plan.placeOf (toCap t).val) :=
      e.symm ▸ ⟨ht, hrec t ht⟩
    exact ⟨if_pos kept, if_pos kept, if_pos kept⟩
  · exact ⟨rfl, rfl, rfl⟩

/-- A party that is a signer under the roles, if it is corrupt, is corrupt in that signer's role. -/
theorem at_of_signerOf {c : Corruption} {roles : Roles} {i : Signer} (ha : c.active = true) (hi : signerOf c roles = some i) :
    c.At roles (roleOf i) := by
  refine ⟨ha, ?_⟩
  unfold signerOf at hi
  split at hi
  · next h => cases hi; exact h
  · split at hi
    · next h => cases hi; exact h
    · cases hi

/-- **The two kernels at a joining**: with the slots past the plan set to zero, the kernel that draws the hidden signing fields
afresh is the kernel of the waiting values, for seeds that agree at the names that the request reads. -/
theorem plantKernel_eq (c : Corruption) (A : Mat) (s : Pair) (named : Party → ModPair) (Fpr : PairKey → Sid → Seed F M)
    (keys : Party → PairKey) (rq : Request) (sd : Sid) (seedP : Piece → Sid → Seed F M) (z : RState F M)
    (st : Protocol.State M) (ps : PState F M) (hp : Plants c rq)
    (hk : ∀ L, L ≠ hiddenPiece c rq.plan.roles → ∀ s', (s' = sd ∨ s' ∈ rq.plan.old.map (·.1)) →
      seedP L s' = knownOf Fpr keys rq L s')
    (hh : ∀ s', (s' = sd ∨ s' ∈ rq.plan.old.map (·.1)) → seedP (hiddenPiece c rq.plan.roles) s' = ps.hiddenAt c s')
    (hst : ps.proto = st) (hix : ps.index = z.index) (hold : ∀ o ∈ rq.plan.old, ∃ i, ((o.1, o.2.val), i) ∈ z.index) :
    plantKernel c A named rq sd (knownOf Fpr keys rq) (ps.hiddenAt c) ps.planted (ps.heldX (hiddenPiece c rq.plan.roles))
        (seedP (hiddenPiece c rq.plan.roles) sd) =
      (redrawFields c A (truePiece c s named) seedP rq sd z st).map (trim ps.planted rq) := by
  obtain ⟨ha, hi, -⟩ := hp
  obtain ⟨i, hi⟩ := Option.isSome_iff_exists.1 hi
  have hJ := hidden_of_at (at_of_signerOf ha hi)
  have near (o o' : Sid → Fin cap → NoncePiece) (h : ∀ x ∈ rq.plan.old, o x.1 x.2 = o' x.1 x.2) :
      Near (postSetting A named i (plantSeeds i (knownOf Fpr keys rq) (ps.hiddenAt c)) rq sd o)
        (postSetting A (truePiece c s named) i seedP rq sd o') := by
    refine ⟨rfl, rfl, rfl, rfl, samePieces_of fun s' hs' => ?_, samePieces_of fun s' hs' => ?_, ?_, fun x hx _ => h x hx⟩
    · exact (if_neg (pieceOf_ne i)).trans (hk _ (hJ ▸ pieceOf_ne i) s' hs').symm
    · exact (if_neg (two_ne (1 - i))).trans (hk _ (hJ ▸ two_ne (1 - i)) s' hs').symm
    · exact (update_of_ne (lacking_ne (hJ ▸ pieceOf_ne i)) _ _).symm
  have nh := near (fun s' => (ps.hiddenAt c s').nonce) (fun s' => (seedP (pieceOf (1 - i)) s').nonce) fun x hx => by
    rw [← hJ, hh x.1 (.inr (List.mem_map_of_mem hx))]
  have nw := near (ps.heldX (pieceOf (1 - i))) (heldX (pieceOf (1 - i)) seedP z st) fun x hx => by
    obtain ⟨k, hk⟩ := hold x hx
    have e : ps.indexOf (x.1, x.2.val) = z.indexOf (x.1, x.2.val) := by unfold PState.indexOf RState.indexOf; rw [hix]
    have some : (z.indexOf (x.1, x.2.val)).isSome := by
      unfold RState.indexOf
      rw [Option.isSome_map, List.find?_isSome]
      exact ⟨_, hk, by simp⟩
    obtain ⟨j, hj⟩ := Option.isSome_iff_exists.1 some
    unfold PState.heldX heldX
    rw [e, hj, hst]
  unfold plantKernel plantSetting redrawFields fieldView
  rw [if_pos ha, hi, hJ]
  dsimp only [Option.getD_some]
  rw [nw.kernel, nh.tags, tags_halves _ _ 0 (if i = 1 then (seedP (pieceOf (1 - i)) sd).halves
    else (seedP (pieceOf (1 - i)) sd).halvesB)]
  refine congrArg _ (kernel_args _ _ (fun k hk => ?_) fun t ht => ?_)
  · refine (if_pos hk).trans (congrArg _ (funext fun L => congrFun ?_ k))
    exact (nh.seeds _ L).nonce.trans (seeds_halves _ _ _ _ L).nonce
  · refine (if_pos ht).trans ?_
    have e (L : Piece) := (nh.seeds ((seedP (pieceOf (1 - i)) sd).fields, 0) L).eta.trans
      (seeds_halves _ _ 0 (if i = 1 then (seedP (pieceOf (1 - i)) sd).halves else (seedP (pieceOf (1 - i)) sd).halvesB) L).eta
    rw [nh.w1At, w1At_halves _ _ 0 (if i = 1 then (seedP (pieceOf (1 - i)) sd).halves
      else (seedP (pieceOf (1 - i)) sd).halvesB)]
    exact congrArg₂ (· + ·) (congrArg _ (congrFun (e 0) t)) (congrFun (e 1) t)

/-- **The records of a planted batch at its joining have one law**, for seeds that agree with the known and the hidden seeds at
the names that the request reads. -/
theorem settleRecords_at (c : Corruption) (A : Mat) (s : Pair) (named : Party → ModPair) (Fpr : PairKey → Sid → Seed F M)
    (keys : Party → PairKey) (rq : Request) (sd : Sid) (seedP : Piece → Sid → Seed F M) (z : RState F M)
    (st : Protocol.State M) (ps : PState F M) (hp : Plants c rq)
    (hk : ∀ L, L ≠ hiddenPiece c rq.plan.roles → ∀ s', (s' = sd ∨ s' ∈ rq.plan.old.map (·.1)) →
      seedP L s' = knownOf Fpr keys rq L s')
    (hh : ∀ s', (s' = sd ∨ s' ∈ rq.plan.old.map (·.1)) → seedP (hiddenPiece c rq.plan.roles) s' = ps.hiddenAt c s')
    (hst : ps.proto = st) (hix : ps.index = z.index) (hold : ∀ o ∈ rq.plan.old, ∃ i, ((o.1, o.2.val), i) ∈ z.index)
    (hrec : ∀ t < rq.plan.attempts.length, HasRecord ps.planted rq (rq.plan.placeOf t)) :
    (redrawFields c A (truePiece c s named) seedP rq sd z st).map
        (fun ω => ideal c A (truePiece c s named) (seedsWith c rq.plan.roles sd seedP ω) rq sd z st) =
      (plantKernel c A named rq sd (knownOf Fpr keys rq) (ps.hiddenAt c) ps.planted
          (ps.heldX (hiddenPiece c rq.plan.roles)) (seedP (hiddenPiece c rq.plan.roles) sd)).map
        (fun ω => ideal c A (truePiece c s named) (seedsWith c rq.plan.roles sd seedP ω) rq sd z st) := by
  rw [plantKernel_eq c A s named Fpr keys rq sd seedP z st ps hp hk hh hst hix hold, PMF.map_comp]
  exact congrArg (PMF.map · _) (funext fun ω => (ideal_trim c A _ seedP sd z st hp.2.2 hrec ω).symm)

theorem settleRecords : SettleRecords := fun _ _ c A s named Fpr keys rq sd seedP z st ps hp hk hh hst hix hold hrec _ =>
  settleRecords_at c A s named Fpr keys rq sd seedP z st ps hp (fun L hL s' _ => congrFun (hk L hL) s') hh hst hix hold hrec
end Nunatak.Engine.Assemble
