import Nunatak.Engine.Proof.Posterior.Views
/-! # Settings that differ only in what no answer reads

Two settings of one batch that differ only in the fixed fields of the hidden seed, in the kept roundings and in the hidden seeds
at other names apart from the pieces of the plan's old nonces give the same tags, dealt halves, halves (for equal kept
roundings), roundings, high bits and kernel. -/
noncomputable section
namespace Nunatak.Engine.Posterior
open Classical Function Common Nunatak.Protocol Nunatak.Engine.Laws
variable {F : Field₂} {M : EtaMac}

/-- Two families of seeds give the same pieces and values `η` to a batch. -/
structure SamePieces (rq : Request) (sd : Sid) (v v' : Sid → Seed F M) : Prop where
  nonce : (v sd).nonce = (v' sd).nonce
  attempt : (v sd).attempt = (v' sd).attempt
  eta : (v sd).eta = (v' sd).eta
  piece : noncePiece v sd rq.plan = noncePiece v' sd rq.plan

theorem SamePieces.rfl {rq : Request} {sd : Sid} {v : Sid → Seed F M} : SamePieces rq sd v v := ⟨_root_.rfl, _root_.rfl, _root_.rfl, _root_.rfl⟩

section
variable {A : Mat} {rq : Request} {sd : Sid} {a a' b b' : Sid → Seed F M}
theorem dealerCoord_congr (ha : SamePieces rq sd a a') (hb : SamePieces rq sd b b') (h1 : (a sd).halves = (a' sd).halves)
    (h2 : (b sd).halvesB = (b' sd).halvesB) : dealerCoord A rq sd a b = dealerCoord A rq sd a' b' := by
  funext s k c
  cases s <;> simp only [dealerCoord, ha.nonce, ha.attempt, ha.eta, ha.piece, hb.nonce, hb.attempt, hb.eta, hb.piece, h1, h2]
theorem dealtHalves_congr (ha : SamePieces rq sd a a') (hb : SamePieces rq sd b b') (h1 : (a sd).halves = (a' sd).halves)
    (h2 : (b sd).halvesB = (b' sd).halvesB) : dealtHalves A rq sd a b = dealtHalves A rq sd a' b' := by
  unfold dealtHalves
  rw [dealerCoord_congr ha hb h1 h2]
theorem myHalf_congr (me : Signer) (sC : Sid → Seed F M) (g : ℕ → Vec 5 (ZMod 8)) (ha : SamePieces rq sd a a')
    (h1 : me = 0 → (a sd).halves = (a' sd).halves) (h2 : me ≠ 0 → (a sd).halvesB = (a' sd).halvesB) :
    (⟨A, rq, sd, me, a, sC, g⟩ : Inputs F M).myHalf = (⟨A, rq, sd, me, a', sC, g⟩ : Inputs F M).myHalf := by
  have e1 : (⟨A, rq, sd, me, a, sC, g⟩ : Inputs F M).indices = (⟨A, rq, sd, me, a', sC, g⟩ : Inputs F M).indices := by
    funext st s k c
    cases s
    · simp only [Inputs.indices, ha.nonce]
    · simp only [Inputs.indices, ha.attempt, ha.eta, ha.piece]
      rfl
  have e2 : (⟨A, rq, sd, me, a, sC, g⟩ : Inputs F M).loc = (⟨A, rq, sd, me, a', sC, g⟩ : Inputs F M).loc := by
    funext P st s k c
    unfold Inputs.loc
    rw [e1]
    by_cases hm : me = 0
    · simp only [hm, if_true, h1 hm]
    · simp only [hm, if_false, h2 hm]
  funext P st o
  unfold Inputs.myHalf
  rw [e1, e2]
  rfl
end

/-- Two settings of one batch that agree on the hidden pieces of the plan's old nonces. -/
structure Alike (S S' : Setting F M) : Prop where
  A : S.A = S'.A
  rq : S.rq = S'.rq
  sid : S.sid = S'.sid
  i : S.i = S'.i
  own : S.own = S'.own
  seedC : S.seedC = S'.seedC
  key : S.key = S'.key
  old : ∀ x ∈ S.rq.plan.old, x.1 ≠ S.sid → (S.old x.1).nonce x.2 = (S'.old x.1).nonce x.2

theorem hidden_at (S : Setting F M) (ω : Hidden M) : S.hiddenSeed ω S.sid =
    { S.rest with
        nonce := ω.1.nonce
        attempt := ω.1.attempt
        eta := ω.1.eta
        batchKey := ω.1.batchKey
        attemptKey := ω.1.attemptKey
        halves := if S.i = 1 then ω.2 else S.rest.halves
        halvesB := if S.i = 0 then ω.2 else S.rest.halvesB } := if_pos rfl

theorem oldAt_mem {p : Plan} {j : ℕ} {x : Sid × Fin cap} (h : p.oldAt j = some x) : x ∈ p.old := by
  unfold Plan.oldAt at h
  split at h
  · cases h
  · exact List.mem_of_getElem? h

namespace Alike
variable {S S' : Setting F M} (h : Alike S S') (ω : Hidden M)
include h

theorem hidden : SamePieces S.rq S.sid (S.hiddenSeed ω) (S'.hiddenSeed ω) := by
  have e := hidden_at S' ω
  rw [← h.sid] at e
  refine ⟨by rw [hidden_at, e], by rw [hidden_at, e], by rw [hidden_at, e], ?_⟩
  funext j
  unfold noncePiece
  split
  · rw [hidden_at, e]
  · next s n hj =>
    by_cases hs : s = S.sid
    · rw [hs, hidden_at, e]
    · unfold Setting.hiddenSeed
      rw [if_neg hs, if_neg (h.sid ▸ hs)]
      exact h.old (s, n) (oldAt_mem hj) hs

theorem seeds (L : Piece) : SamePieces S.rq S.sid (S.seeds ω L) (S'.seeds ω L) := by
  unfold Setting.seeds
  rw [← h.i, ← h.own, ← h.seedC]
  split
  · exact .rfl
  · split
    · exact .rfl
    · exact h.hidden ω

theorem tags : S.tags ω = S'.tags ω := by
  have e := hidden_at S' ω
  rw [← h.sid] at e
  have e' : signingTags S.A S.rq S.sid S.own (S.hiddenSeed ω) (pieceOf S.i) S.key =
      signingTags S.A S.rq S.sid S.own (S'.hiddenSeed ω) (pieceOf S.i) S.key := by
    unfold signingTags
    rw [hidden_at, e]
  unfold Setting.tags
  rw [← h.A, ← h.rq, ← h.sid, ← h.own, ← h.i, ← h.key, e']

theorem dealt : S.dealt ω = S'.dealt ω := by
  have e := hidden_at S' ω
  rw [← h.sid, ← h.i] at e
  unfold Setting.dealt
  rw [← h.A, ← h.rq, ← h.sid]
  refine dealtHalves_congr (h.seeds ω 0) (h.seeds ω 1) ?_ ?_ <;> unfold Setting.seeds <;> rw [← h.i, ← h.own, ← h.seedC]
  · split
    · rfl
    · next hi =>
      have : S.i = 1 := by revert hi; generalize S.i = i; fin_cases i <;> simp [pieceOf]
      rw [if_neg (by decide), if_neg (by decide), hidden_at, e]
      simp only [this, if_true]
  · split
    · rfl
    · next hi =>
      have : S.i = 0 := by revert hi; generalize S.i = i; fin_cases i <;> simp [pieceOf]
      rw [if_neg (by decide), if_neg (by decide), hidden_at, e]
      simp only [this, if_true]

theorem viewDealt : S.viewDealt ω = S'.viewDealt ω := by
  unfold Setting.viewDealt
  rw [← h.i, h.dealt]

theorem myHalf (hg : S.gOld = S'.gOld) : (S.inputs ω).myHalf (S.part ω) = (S'.inputs ω).myHalf (S'.part ω) := by
  have e := hidden_at S' ω
  rw [← h.sid, ← h.i] at e
  unfold Setting.inputs Setting.part Setting.honest
  rw [← h.A, ← h.rq, ← h.sid, ← h.i, ← h.seedC, ← hg, h.dealt, myHalf_congr _ _ _ (h.hidden ω)]
  · intro hi
    have : S.i = 1 := by revert hi; generalize S.i = i; fin_cases i <;> simp
    rw [hidden_at, e]
    simp only [this, if_true]
  · intro hi
    have : S.i = 0 := by revert hi; generalize S.i = i; fin_cases i <;> simp
    rw [hidden_at, e]
    simp only [this, if_true]

theorem w1At : S.w1At ω = S'.w1At ω := by
  funext a
  unfold Setting.w1At
  rw [← h.A, ← h.rq, ← h.sid]
  simp only [(h.seeds ω _).piece, (h.seeds ω _).attempt]

omit ω in
theorem kernel : S.kernel = S'.kernel := by
  funext g U w
  have e1 : S.tagValue = S'.tagValue := by
    funext a; unfold Setting.tagValue; rw [← h.A, ← h.rq, ← h.sid, ← h.own, ← h.i]
  have e2 : S.ownEta = S'.ownEta := by funext a; unfold Setting.ownEta; rw [← h.sid, ← h.own]
  unfold Setting.kernel
  rw [← h.rq, ← h.sid, ← h.key, e1, e2]
  simp only [(h.seeds _ _).nonce, h.w1At]
end Alike
end Nunatak.Engine.Posterior
