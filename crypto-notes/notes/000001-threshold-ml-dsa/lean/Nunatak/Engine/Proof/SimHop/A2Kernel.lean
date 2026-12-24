import Nunatak.Engine.Proof.SimHop.Fill
/-! # Hop A2: what the law of the waiting values reads

The waiting values of a planted batch keep only the slots that a record reads. So their law (`plantKernel`) reads the
hidden seeds and the hidden pieces of old nonces only at planted names, and there only at the fresh nonces of a batch with
the same roles. -/
noncomputable section
namespace Nunatak.Engine.SimHop
open Classical Finset Function Common Nunatak.Protocol
open scoped ENNReal

variable {F : Field₂} {M : EtaMac}

section Other
variable (S : Laws.Setting F M) (o : Sid → Seed F M) (r : Seed F M)

theorem hidden_nonce_sid (ω : Laws.Hidden M) : (S.hiddenSeed ω S.sid).nonce = ω.1.nonce := by
  simp only [Laws.Setting.hiddenSeed, if_true]
theorem hidden_attempt_sid (ω : Laws.Hidden M) : (S.hiddenSeed ω S.sid).attempt = ω.1.attempt := by
  simp only [Laws.Setting.hiddenSeed, if_true]

theorem seeds_other_nonce (ω : Laws.Hidden M) (L : Piece) (s' : Sid) (n : Fin cap)
    (h : s' ≠ S.sid → (o s').nonce n = (S.old s').nonce n) :
    (({ S with old := o, rest := r } : Laws.Setting F M).seeds ω L s').nonce n = (S.seeds ω L s').nonce n := by
  simp only [Laws.Setting.seeds]
  split_ifs
  · rfl
  · rfl
  · by_cases e : s' = S.sid
    · subst e
      simp only [Laws.Setting.hiddenSeed, if_true]
    · simp only [Laws.Setting.hiddenSeed, if_neg e]
      exact h e

theorem seeds_other_attempt (ω : Laws.Hidden M) (L : Piece) :
    (({ S with old := o, rest := r } : Laws.Setting F M).seeds ω L S.sid).attempt = (S.seeds ω L S.sid).attempt := by
  simp only [Laws.Setting.seeds]
  split_ifs
  · rfl
  · rfl
  · rw [hidden_attempt_sid S ω]
    exact hidden_attempt_sid ({ S with old := o, rest := r } : Laws.Setting F M) ω

theorem fieldView_w (f : Laws.Fields M) (a : Fin cap) : (fieldView S f).2.2 a = if a.val < S.rq.plan.attempts.length then
    S.w1At (Laws.shell f.nonce f.attempt) a + f.eta a + S.ownEta a else 0 := by
  rw [fieldView_eq]

theorem freshPieces_other (x : Fin cap → NoncePiece) (k : Fin cap) :
    ({ S with old := o, rest := r } : Laws.Setting F M).freshPieces x k = S.freshPieces x k :=
  funext fun L => seeds_other_nonce S o r _ L S.sid k fun h => absurd rfl h

theorem tags_other (ω : Laws.Hidden M) : ({ S with old := o, rest := r } : Laws.Setting F M).tags ω = S.tags ω := by
  rw [Laws.Setting.tags_eq, Laws.Setting.tags_eq]
  rfl

theorem w1At_other (ω : Laws.Hidden M) (a : Fin cap)
    (h : ∀ x, S.rq.plan.oldAt (S.rq.plan.placeOf a.val) = some x → (o x.1).nonce x.2 = (S.old x.1).nonce x.2) :
    ({ S with old := o, rest := r } : Laws.Setting F M).w1At ω a = S.w1At ω a := by
  have e1 : (fun L => noncePiece (({ S with old := o, rest := r } : Laws.Setting F M).seeds ω L) S.sid S.rq.plan
      (S.rq.plan.placeOf a.val)) = fun L => noncePiece (S.seeds ω L) S.sid S.rq.plan (S.rq.plan.placeOf a.val) := by
    funext L
    unfold noncePiece
    cases e : S.rq.plan.oldAt (S.rq.plan.placeOf a.val) with
    | none => exact seeds_other_nonce S o r ω L S.sid _ fun h => absurd rfl h
    | some x => exact seeds_other_nonce S o r ω L x.1 x.2 fun _ => h x e
  have e2 : ∀ L, (({ S with old := o, rest := r } : Laws.Setting F M).seeds ω L S.sid).attempt =
      (S.seeds ω L S.sid).attempt := seeds_other_attempt S o r ω
  show w1Of (x's S.A (fun L => noncePiece (({ S with old := o, rest := r } : Laws.Setting F M).seeds ω L) S.sid S.rq.plan
      (S.rq.plan.placeOf a.val))
      (fun L => maskImage S.A ((({ S with old := o, rest := r } : Laws.Setting F M).seeds ω L S.sid).attempt a))
      fun L => dither'Of ((({ S with old := o, rest := r } : Laws.Setting F M).seeds ω L S.sid).attempt a)) = _
  rw [e1]
  simp only [e2]
  rfl

set_option synthInstance.maxHeartbeats 1000000 in
set_option synthInstance.maxSize 100000 in
/-- The kernel, seen through a map that reads the values `η` only at the attempts of `kept`, reads the masked high bits and the
old pieces only at those attempts. -/
theorem kernel_map_other {β : Type} (kept : Fin cap → Prop) (τ : Laws.Fields M → β)
    (hτ : ∀ x p η η' b κ, (∀ a, kept a → η a = η' a) → τ ⟨x, p, η, b, κ⟩ = τ ⟨x, p, η', b, κ⟩)
    (g : Fin cap → Vec 5 (ZMod 8)) (U : Laws.Tags M) (w w' : Fin cap → Eta) (hw : ∀ a, kept a → w' a = w a)
    (ho : ∀ a, kept a → ∀ x, S.rq.plan.oldAt (S.rq.plan.placeOf a.val) = some x →
      (o x.1).nonce x.2 = (S.old x.1).nonce x.2) :
    (({ S with old := o, rest := r } : Laws.Setting F M).kernel g U w').map τ = (S.kernel g U w).map τ := by
  refine ext_mean fun φ => ?_
  rw [mean_map, mean_map, Laws.Setting.mean_kernel_parts, Laws.Setting.mean_kernel_parts]
  have ef : ({ S with old := o, rest := r } : Laws.Setting F M).FreshFits g = S.FreshFits g := by
    funext x
    simp only [Laws.Setting.FreshFits, freshPieces_other]
  rw [ef]
  refine mean_congr _ fun x _ => mean_congr _ fun p _ => mean_congr _ fun e _ => mean_congr _ fun k _ => ?_
  have ek : ({ S with old := o, rest := r } : Laws.Setting F M).fitKeys U k = S.fitKeys U k := rfl
  rw [ek]
  refine congrArg φ (hτ _ _ _ _ _ _ fun a ha => ?_)
  simp only [Laws.Setting.kernelEta, w1At_other S o r _ a (ho a ha), hw a ha]
  rfl
end Other

section Congr
variable (c : Corruption) (A : Mat) (piece : Party → ModPair) (rq : Request) (sd : Sid) (known : Piece → Sid → Seed F M)

theorem pieceOf_ne (i : Signer) : pieceOf i ≠ pieceOf (1 - i) := by revert i; decide
theorem two_ne_pieceOf (i : Signer) : (2 : Piece) ≠ pieceOf (1 - i) := by revert i; decide

/-- The setting of a planted batch, field by field. -/
theorem plantSetting_eq (hidden : Sid → Seed F M) (oldX : Sid → Fin cap → NoncePiece) :
    plantSetting c A piece rq sd known hidden oldX =
      ⟨A, rq, sd, (signerOf c rq.plan.roles).getD 0, known (pieceOf ((signerOf c rq.plan.roles).getD 0)), known 2,
        fun s' => { hidden s' with nonce := oldX s' }, hidden sd,
        keyPieceAt piece rq.plan.roles (pieceOf ((signerOf c rq.plan.roles).getD 0)), fun _ => 0⟩ := by
  unfold plantSetting postSetting
  generalize (signerOf c rq.plan.roles).getD 0 = i
  have e1 : plantSeeds i known hidden (pieceOf i) = known (pieceOf i) := funext fun s' => if_neg (pieceOf_ne i)
  have e2 : plantSeeds i known hidden 2 = known 2 := funext fun s' => if_neg (two_ne_pieceOf i)
  have e3 : plantSeeds i known hidden (pieceOf (1 - i)) = hidden := funext fun s' => if_pos rfl
  dsimp only
  rw [e1, e2, e3]

theorem trim_eta (planted : Sid → Option Request) (x : Fin cap → NoncePiece) (p : Fin cap → AttemptPiece)
    (η η' : Fin cap → Eta) (b : BatchKey) (κ : Fin cap → AttemptKey M)
    (h : ∀ a : Fin cap, HasRecord planted rq (rq.plan.placeOf a.val) → η a = η' a) :
    trim planted rq ⟨x, p, η, b, κ⟩ = trim planted rq ⟨x, p, η', b, κ⟩ := by
  simp only [trim, Laws.Fields.mk.injEq, true_and, and_true]
  funext a
  split_ifs with ha
  · exact h a ha.2
  · rfl

/-- An attempt with a record on an old nonce has it at a planted name, among the fresh nonces of a batch with its roles. -/
theorem HasRecord.old {planted : Sid → Option Request} {rq : Request} {j : ℕ} (h : HasRecord planted rq j) {x : Sid × Fin cap}
    (e : rq.plan.oldAt j = some x) :
    ∃ rq', planted x.1 = some rq' ∧ x.2.val < rq'.plan.fresh ∧ rq'.plan.roles = rq.plan.roles := by
  rcases h with h | ⟨y, ey, h⟩
  · simp [Plan.oldAt, h] at e
  · rw [e] at ey; cases ey; exact h

/-- **What the law of the waiting values reads**: the hidden seeds' nonces and the hidden pieces of old nonces at planted
names alone. -/
theorem plantKernel_congr {hidden hidden' : Sid → Seed F M} {planted : Sid → Option Request}
    {oldX oldX' : Sid → Fin cap → NoncePiece} (θ : Seed F M)
    (hh : ∀ s' rq', planted s' = some rq' → (hidden' s').nonce = (hidden s').nonce)
    (ho : ∀ s' rq' (n : Fin cap), planted s' = some rq' → n.val < rq'.plan.fresh → rq'.plan.roles = rq.plan.roles →
      oldX' s' n = oldX s' n) :
    plantKernel c A piece rq sd known hidden' planted oldX' θ = plantKernel c A piece rq sd known hidden planted oldX θ := by
  unfold plantKernel
  dsimp only
  generalize hSw : plantSetting c A piece rq sd known hidden oldX = Sw
  generalize hSh : plantSetting c A piece rq sd known hidden (fun s' => (hidden s').nonce) = Sh
  have eSw : plantSetting c A piece rq sd known hidden' oldX' =
      { Sw with old := fun s' => { hidden' s' with nonce := oldX' s' }, rest := hidden' sd } := by
    rw [← hSw, plantSetting_eq, plantSetting_eq]
  have eSh : plantSetting c A piece rq sd known hidden' (fun s' => (hidden' s').nonce) =
      { Sh with old := fun s' => { hidden' s' with nonce := (hidden' s').nonce }, rest := hidden' sd } := by
    rw [← hSh, plantSetting_eq, plantSetting_eq]
  have rqw : Sw.rq = rq := by rw [← hSw, plantSetting_eq]
  have rqh : Sh.rq = rq := by rw [← hSh, plantSetting_eq]
  have oldw : ∀ s' n, (Sw.old s').nonce n = oldX s' n := by intro s' n; rw [← hSw, plantSetting_eq]
  have oldh : ∀ s' n, (Sh.old s').nonce n = (hidden s').nonce n := by intro s' n; rw [← hSh, plantSetting_eq]
  rw [eSw, eSh]
  generalize (fun s' => ({ hidden' s' with nonce := (hidden' s').nonce } : Seed F M)) = oh at eSh ⊢
  have eoh : ∀ s' n, (oh s').nonce n = (hidden' s').nonce n := by
    intro s' n
    have := congrArg (fun S : Laws.Setting F M => (S.old s').nonce n) eSh
    rw [plantSetting_eq] at this
    exact this.symm
  have v1 : (fieldView ({ Sh with old := oh, rest := hidden' sd } : Laws.Setting F M) θ.fields).1 =
      (fieldView Sh θ.fields).1 := by
    refine (congrArg Prod.fst (fieldView_eq _ _)).trans (Eq.trans ?_ (congrArg Prod.fst (fieldView_eq _ _)).symm)
    funext k
    show (if k.val < Sh.rq.plan.fresh then Nunatak.gOf
      (({ Sh with old := oh, rest := hidden' sd } : Laws.Setting F M).freshPieces θ.fields.nonce k) else 0) = _
    rw [freshPieces_other]
  have v2 : (fieldView ({ Sh with old := oh, rest := hidden' sd } : Laws.Setting F M) θ.fields).2.1 =
      (fieldView Sh θ.fields).2.1 := tags_other Sh oh (hidden' sd) (θ.fields, 0)
  rw [v1, v2]
  refine kernel_map_other Sw _ _ (fun a => HasRecord planted rq (rq.plan.placeOf a.val)) _
    (fun x p η η' b κ h => trim_eta rq planted x p η η' b κ h) _ _ _ _ (fun a ha => ?_) (fun a ha x e => ?_)
  · refine (fieldView_w _ _ a).trans (Eq.trans ?_ (fieldView_w _ _ a).symm)
    show (if a.val < Sh.rq.plan.attempts.length then
      ({ Sh with old := oh, rest := hidden' sd } : Laws.Setting F M).w1At (Laws.shell θ.fields.nonce θ.fields.attempt) a +
        θ.fields.eta a + Sh.ownEta a else 0) = _
    rw [w1At_other Sh oh (hidden' sd) _ a fun x e => ?_]
    rw [rqh] at e
    obtain ⟨rq', h1, -, -⟩ := ha.old e
    rw [eoh, oldh, hh _ _ h1]
  · rw [rqw] at e
    obtain ⟨rq', h1, h2, h3⟩ := ha.old e
    rw [oldw]
    exact ho _ _ _ h1 h2 h3
end Congr
end Nunatak.Engine.SimHop
