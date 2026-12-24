import Nunatak.Band.Proof.Protocol.Good
import Nunatak.Proof.Runs
/-! # The key of `P*`'s signer, redrawn

No step of the ideal parties reads the key under which `P*`'s signer is checked, but through the tag on `P*`'s own
opening. So redrawing that key among those with the same tag changes no run: its law is the law of the run followed by
the redraw. -/
noncomputable section
namespace Nunatak.Band.Protocol
open Classical Finset Function Common
open Nunatak.Protocol (Party Roles Signer lackedBy roleOf pieceOf Corruption ModPair keyPieceAt Eta macKeys
  Challenge complete)
open LowerBounds.Exact (law)

variable {M : Mac}

/-! ## Keys with a given tag -/

/-- The part of a tag that reads the key's `Δ`: `Σ_j x_j Δ^(j+1)`. -/
def tagPoly (M : Mac) (v : Eta × Omega) (Δ : M.F) : M.F := ∑ j, M.encode v j * Δ ^ (j.val + 1)

theorem tag_eq (κ : M.F × M.F) (v : Eta × Omega) : M.tag κ v = κ.2 + tagPoly M v κ.1 := rfl

/-- The key with `Δ` whose tag on `v` is `τ`. -/
def keyFor (M : Mac) (τ : M.F) (v : Eta × Omega) (Δ : M.F) : M.F × M.F := (Δ, τ - tagPoly M v Δ)

theorem tag_keyFor (τ : M.F) (v : Eta × Omega) (Δ : M.F) : M.tag (keyFor M τ v Δ) v = τ := by
  simp [tag_eq, keyFor]

/-- The signer of `P*`, if `P*` is a signer. -/
def starSigner (c : Corruption) (roles : Roles) : Option Signer :=
  if roleOf 0 = c.role roles then some 0 else if roleOf 1 = c.role roles then some 1 else none

theorem starSigner_spec {c : Corruption} {roles : Roles} {b : Signer} (h : starSigner c roles = some b) :
    roleOf b = c.role roles := by
  unfold starSigner at h
  split_ifs at h with h0 h1 <;> cases h <;> assumption

theorem starSigner_eq {c : Corruption} {roles : Roles} {b k : Signer} (h : starSigner c roles = some b)
    (hk : roleOf k = c.role roles) : k = b := by
  have hb := starSigner_spec h
  have := hk.trans hb.symm
  exact Fin.succ_injective _ this

/-- The kernel that redraws the key of `P*`'s signer among those with the same tag on its opening. -/
def keyKernel (c : Corruption) (t : AttemptRec M) : PMF (AttemptRec M → AttemptRec M) :=
  match starSigner c t.roles with
  | some b => (unif M.F).map fun Δ => (·.rekey c (keyFor M (M.tag (t.key b) (t.own b)) (t.own b) Δ))
  | none => PMF.pure id

theorem keyKernel_mem {c : Corruption} {t : AttemptRec M} {f : AttemptRec M → AttemptRec M}
    (hf : f ∈ (keyKernel c t).support) : f = id ∨ ∃ κ, KeepsTag c t κ ∧ f = (·.rekey c κ) := by
  unfold keyKernel at hf
  split at hf
  · rename_i b hb
    obtain ⟨Δ, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hf
    refine Or.inr ⟨_, fun k hk => ?_, rfl⟩
    rw [starSigner_eq hb hk, tag_keyFor]
  · simp at hf; exact Or.inl hf

theorem keyKernel_congr {c : Corruption} {t t' : AttemptRec M} (hk : t'.key = t.key) (ho : t'.own = t.own)
    (hr : t'.roles = t.roles) : keyKernel c t' = keyKernel c t := by
  simp only [keyKernel, hk, ho, hr]

/-! ## The record does not read keys -/

/-- Two attempts agree on what the record reads. -/
def BookSame (t t' : AttemptRec M) : Prop :=
  t'.roles = t.roles ∧ t'.message = t.message ∧ t'.seen = t.seen ∧ t'.stopped = t.stopped ∧ t'.own = t.own

theorem book_mapAt (c : Corruption) (x : Ask M) (st : State M) (e : Extra M) (f : ℕ → AttemptRec M → AttemptRec M)
    (hf : ∀ k t, st.attempts[k]? = some t → BookSame t (f k t)) :
    book c x (mapAt f st) e = book c x st e := by
  have hf' : falseRec c x (mapAt f st) = falseRec c x st := by
    cases x with
    | step2 j i m =>
      simp only [falseRec, mapAt_get]
      rcases hj : st.attempts[j]? with _ | t
      · rfl
      obtain ⟨h1, h2, h3, h4, h5⟩ := hf j t hj
      simp only [Option.map_some, h1, h2, h3, h4, h5]
    | _ => rfl
  have hh : hitOf c x (mapAt f st) = hitOf c x st := by
    cases x with
    | step1 j i msg =>
      simp only [hitOf, mapAt_get, mapAt_table]
      rcases hj : st.attempts[j]? with _ | t
      · rfl
      obtain ⟨h1, h2, h3, h4, h5⟩ := hf j t hj
      simp only [Option.map_some, AttemptRec.hidden, pointOf, h1, h2, h5]
      exact decide_eq_decide.2 Iff.rfl
    | _ => rfl
  have hg : guessOf c x (mapAt f st) = guessOf c x st := by
    cases x with
    | request r =>
      simp only [guessOf, mapAt_get]
      rcases hj : st.attempts[r.attempt]? with _ | t
      · rfl
      obtain ⟨h1, h2, -⟩ := hf r.attempt t hj
      simp only [Option.map_some, h1, h2]
    | _ => rfl
  simp only [book, hf', hh, hg]

theorem bookSame_rekey (c : Corruption) (t : AttemptRec M) (κ : M.F × M.F) : BookSame t (t.rekey c κ) :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩
theorem bookSame_refl (t : AttemptRec M) : BookSame t t := ⟨rfl, rfl, rfl, rfl, rfl⟩

/-! ## Steps keep the number of attempts -/

section Len
variable (W : World) (c : Corruption) (a : Rho × Mat) (s : Pair) (piece : Party → ModPair)

theorem len_of {st st' : State M} {j : ℕ} {t' : AttemptRec M} (e : st'.attempts = st.attempts.set j t') :
    st'.attempts.length = st.attempts.length := by rw [e, List.length_set]

/-- The ask prepares an attempt. -/
def Ask.isPrepare : Ask M → Bool
  | .prepare .. => true
  | _ => false

set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
/-- Only preparing changes the number of attempts. -/
theorem partiesI_len (x : Ask M) (hx : x.isPrepare = false) (st : State M) :
    Leaves (fun r => r.2.attempts.length = st.attempts.length) (partiesI W c a s piece (.inr x) st) := by
  cases x <;> simp only [Ask.isPrepare, Bool.true_eq_false] at hx <;> simp only [partiesI, parties]
  all_goals repeat' (first
      | split
      | refine leaves_bind _ fun _ => ?_
      | refine leaves_map _ fun _ => ?_
      | exact leaves_pure rfl
      | exact leaves_pure (len_of (by rfl))
      | rfl)
end Len

theorem map_eq_of_kept {c : Corruption} {st st' : State M} (hk : Kept st st')
    (hl : st'.attempts.length = st.attempts.length) :
    st'.attempts.map (keyKernel c) = st.attempts.map (keyKernel c) := by
  apply List.ext_getElem (by simp [hl])
  intro k h1 h2
  simp only [List.getElem_map]
  have h2' : k < st.attempts.length := by simpa using h2
  have h1' : k < st'.attempts.length := by simpa using h1
  obtain ⟨t', ht', e1, e2, e3⟩ := hk k st.attempts[k] (List.getElem?_eq_getElem h2')
  rw [List.getElem?_eq_getElem h1'] at ht'
  cases ht'
  exact keyKernel_congr e1 e2 e3

/-! ## The redraw commutes with every step but preparing -/

theorem law_map_map' {α β γ δ : Type} (p : LowerBounds.Exact.Plain α) (f : α → β) (g : β → γ) (h : α → δ) (k : δ → γ)
    (e : ∀ a, g (f a) = k (h a)) : law (g <$> (f <$> p)) = (law (h <$> p)).map k := by
  rw [LowerBounds.Exact.law_map, LowerBounds.Exact.law_map, LowerBounds.Exact.law_map, PMF.map_comp, PMF.map_comp]
  congr 1; funext a; exact e a

section Commute
variable (H : Bytes → Out) (E : Rho → Mat) (c : Corruption) (a : Rho × Mat) (s : Pair) (piece : Party → ModPair)

theorem forall₂_get {α β : Type} {R : α → β → Prop} {l : List α} {l' : List β} (h : List.Forall₂ R l l') (k : ℕ)
    (h1 : k < l.length) (h2 : k < l'.length) : R l[k] l'[k] := by
  induction h generalizing k with
  | nil => simp at h1
  | cons hr _ ih =>
    cases k with
    | zero => exact hr
    | succ k => exact ih k (by simpa using h1) (by simpa using h2)

theorem touched_step {x : Ask M} {st : State M} {j : ℕ} (h : touched x st = some j) (hj : j < st.attempts.length)
    (st' : State M) : touched x st' = some j := by
  cases x <;> simp_all [touched]

/-- Every change that the key's kernel allows commutes with every step. -/
theorem key_good (x : Ask M) (u : State M × Extra M) (fs : List (AttemptRec M → AttemptRec M))
    (hfs : fs ∈ (listDraw (u.1.attempts.map (keyKernel c))).support) :
    hostIX H E c a s piece (.inr x) (mapAt (fnOf fs) u.1, u.2) =
      (hostIX H E c a s piece (.inr x) u).map fun r => (r.1, mapAt (fnOf fs) r.2.1, r.2.2) := by
  have h2 := mem_listDraw hfs
  have hlen : fs.length = u.1.attempts.length := by simpa using h2.length_eq
  have hmem : ∀ k (hk : k < fs.length) t, u.1.attempts[k]? = some t → fs[k] ∈ (keyKernel c t).support := by
    intro k hk t ht
    have hk' : k < u.1.attempts.length := by omega
    rw [List.getElem?_eq_getElem hk', Option.some.injEq] at ht
    have := forall₂_get h2 k hk (by simpa using hk')
    simpa [← ht] using this
  have hbook : bookAt (Q := Empty) c (.inr x) (mapAt (fnOf fs) u.1) u.2 = bookAt (Q := Empty) c (.inr x) u.1 u.2 := by
    simp only [bookAt]
    refine book_mapAt c x u.1 u.2 _ fun k t ht => ?_
    by_cases hk : k < fs.length
    · rcases keyKernel_mem (hmem k hk t ht) with e | ⟨κ, -, e⟩
      · simp only [fnOf, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some, e, id]
        exact bookSame_refl t
      · simp only [fnOf, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some, e]
        exact bookSame_rekey c t κ
    · simp only [fnOf_past fs k (by omega), id]; exact bookSame_refl t
  have hgood := partiesI_good (PW H E) c a s piece x u.1 fs hlen fun j hj hlt t ht => by
    rcases keyKernel_mem (hmem j hlt t ht) with e | ⟨κ, hκ, e⟩
    · rw [e]; exact jgood_id (PW H E) c a s piece x j t
    · rw [e]
      intro st' hst'
      exact partiesI_rekey (PW H E) c a s piece x st' j t hst' (touched_step hj (by omega) st') κ hκ
  unfold hostIX
  rw [hbook]
  refine Eq.trans (congrArg (fun q : (PW H E).Prog (PReply M (.inr x) × State M) =>
    LowerBounds.Exact.law ((fun r : PReply M (.inr x) × State M => (r.1, r.2, bookAt c (Sum.inr x) u.1 u.2)) <$> q)) hgood) ?_
  exact law_map_map' _ _ _ _ _ fun _ => rfl

/-- **The key's redraw commutes with every step but preparing.** -/
theorem key_commute (x : Ask M) (hx : x.isPrepare = false) (u : State M × Extra M) :
    (redraw (keyKernel c) u).bind (hostIX H E c a s piece (.inr x)) =
      (hostIX H E c a s piece (.inr x) u).bind fun r => (redraw (keyKernel c) r.2).map fun v => (r.1, v) := by
  refine redraw_commute (keyKernel c) _ u (fun fs hfs => key_good H E c a s piece x u fs hfs) ?_
  intro r hr
  obtain ⟨-, hk, r', hr', e2⟩ := hostIX_mem H E c a s piece hr
  have hl := leaves_law (partiesI_len (PW H E) c a s piece x hx u.1) r' hr'
  rw [← e2]
  exact map_eq_of_kept (by rw [e2]; exact hk) hl
end Commute

/-! ## Preparing -/

section Prep
variable (H : Bytes → Out) (E : Rho → Mat) (c : Corruption) (a : Rho × Mat) (s : Pair) (piece : Party → ModPair)

/-- The attempt that preparing makes from its draws. -/
def prepAttempt (roles : Roles) (X : Piece → NoncePiece) (u : Piece → Dither) (own : Signer → Eta × Omega)
    (keys : Signer → M.F × M.F) (tags : Signer → M.F) (x : NoncePiece) (d : Dither) (fr : Eta × Omega)
    (ks : Signer → M.F × M.F) : AttemptRec M :=
  let J := lackedBy (c.role roles)
  newAttempt c roles (gOf (update X J x)) (update X J x) (update u J d) own fr
    (fun own => highOf a.2 (update X J x) (update u J d) + (own 0).1 + (own 1).1) keys ks tags

/-- What preparing shows, from the attempt that it makes. -/
def prepReply (roles : Roles) (t : AttemptRec M) : Vec 5 (ZMod 8) × Option (Eta × M.F) :=
  (t.g, (c.entry roles t.tag).map (t.maskedW1, ·))

theorem prep_prog (roles : Roles) (X : Piece → NoncePiece) (u' : Piece → Dither) (own : Signer → Eta × Omega)
    (keys : Signer → M.F × M.F) (tags : Signer → M.F) (st : State M) :
    partiesI (PW H E) c a s piece (.inr (.prepare roles X u' own keys tags)) st =
      (sample (unif NoncePiece) >>= fun x => sample (unif Dither) >>= fun d => sample (unif (Eta × Omega)) >>= fun fr =>
        sample (unif (Signer → M.F × M.F)) >>= fun ks =>
          pure (prepReply c roles (prepAttempt c a roles X u' own keys tags x d fr ks),
            { st with attempts := st.attempts ++ [prepAttempt c a roles X u' own keys tags x d fr ks] }) :
        (PW H E).Prog (PReply M (.inr (.prepare roles X u' own keys tags)) × State M)) := rfl

theorem law_four {A B C D γ δ : Type} (pA : PMF A) (pB : PMF B) (pC : PMF C) (pD : PMF D) (G : A → B → C → D → γ)
    (f : γ → δ) :
    law (f <$> (sample pA >>= fun x => sample pB >>= fun d => sample pC >>= fun fr => sample pD >>= fun ks =>
      (pure (G x d fr ks) : LowerBounds.Exact.Plain γ))) =
      pA.bind fun x => pB.bind fun d => pC.bind fun fr => pD.map fun ks => f (G x d fr ks) := by
  simp only [map_bind, map_pure, LowerBounds.Exact.law_sample_bind, LowerBounds.Exact.law_pure]
  refine congrArg _ (funext fun x => congrArg _ (funext fun d => congrArg _ (funext fun fr => ?_)))
  exact PMF.bind_pure_comp _ _

theorem prep_law (roles : Roles) (X : Piece → NoncePiece) (u' : Piece → Dither) (own : Signer → Eta × Omega)
    (keys : Signer → M.F × M.F) (tags : Signer → M.F) (u : State M × Extra M) :
    hostIX H E c a s piece (.inr (.prepare roles X u' own keys tags)) u =
      (unif NoncePiece).bind fun x => (unif Dither).bind fun d => (unif (Eta × Omega)).bind fun fr =>
        (unif (Signer → M.F × M.F)).map fun ks =>
          (prepReply c roles (prepAttempt c a roles X u' own keys tags x d fr ks),
            { u.1 with attempts := u.1.attempts ++ [prepAttempt c a roles X u' own keys tags x d fr ks] },
            book c (.prepare roles X u' own keys tags) u.1 u.2) := by
  unfold hostIX
  rw [show bookAt (Q := Empty) c (.inr (.prepare roles X u' own keys tags)) u.1 u.2 =
    book c (.prepare roles X u' own keys tags) u.1 u.2 from rfl]
  refine Eq.trans (congrArg (fun q : (PW H E).Prog (PReply M (.inr (.prepare roles X u' own keys tags)) × State M) =>
    LowerBounds.Exact.law ((fun r : PReply M (.inr (.prepare roles X u' own keys tags)) × State M =>
      (r.1, r.2, book c (.prepare roles X u' own keys tags) u.1 u.2)) <$> q)) (prep_prog H E c a s piece roles X u' own keys tags u.1)) ?_
  exact law_four _ _ _ _ _ _

theorem own_star {roles : Roles} {b : Signer} (hb : starSigner c roles = some b) :
    pieceOf b ≠ lackedBy (c.role roles) := by
  rw [← starSigner_spec hb]; fin_cases b <;> decide

/-- Changing the key of `P*`'s signer among keys with the same tag is a change of the drawn keys. -/
theorem prepAttempt_rekey (roles : Roles) (X : Piece → NoncePiece) (u' : Piece → Dither) (own : Signer → Eta × Omega)
    (keys : Signer → M.F × M.F) (tags : Signer → M.F) (x : NoncePiece) (d : Dither) (fr : Eta × Omega)
    (ks : Signer → M.F × M.F) {b : Signer} (hb : starSigner c roles = some b) (κ : M.F × M.F)
    (hκ : M.tag κ (own b) = M.tag (ks b) (own b)) :
    prepAttempt c a roles X u' own keys tags x d fr (update ks b κ) =
      (prepAttempt c a roles X u' own keys tags x d fr ks).rekey c κ := by
  have hr := starSigner_spec hb
  have hne := own_star c hb
  have hkey : macKeys (c.role roles) keys (update ks b κ) =
      fun k => if roleOf k = c.role roles then κ else macKeys (c.role roles) keys ks k := by
    funext k
    simp only [macKeys]
    by_cases hk : roleOf k = c.role roles
    · rw [if_pos hk.symm, if_pos hk, starSigner_eq hb hk, update_self]
    · rw [if_neg (Ne.symm hk), if_neg hk, if_neg (Ne.symm hk)]
  simp only [prepAttempt, newAttempt, AttemptRec.rekey, hkey]
  congr 1
  funext i
  split
  · rfl
  · by_cases hi : roleOf i = c.role roles
    · have := starSigner_eq hb hi; subst this
      simp only [hi, if_true, if_neg hne, macKeys]
      exact hκ
    · simp only [hi, if_false]

/-- Redrawing `Δ` of one key among keys with its tag on `v` keeps the uniform law of keys. -/
theorem keys_redraw_unif (b : Signer) (v : Eta × Omega) :
    (unif (Signer → M.F × M.F)).bind (fun ks => (unif M.F).map fun Δ => update ks b (keyFor M (M.tag (ks b) v) v Δ)) =
      unif (Signer → M.F × M.F) := by
  let φ : (Signer → M.F × M.F) × M.F → (Signer → M.F × M.F) × M.F := fun p =>
    (update p.1 b (keyFor M (M.tag (p.1 b) v) v p.2), (p.1 b).1)
  have hφ : ∀ p, φ (φ p) = p := by
    rintro ⟨ks, Δ⟩
    have e1 : keyFor M (M.tag (keyFor M (M.tag (ks b) v) v Δ) v) v (ks b).1 = ks b := by
      rw [tag_keyFor]; simp [keyFor, tag_eq]
    simp only [φ, update_self, e1, update_idem, update_eq_self]
    rfl
  let e : (Signer → M.F × M.F) × M.F ≃ (Signer → M.F × M.F) × M.F := ⟨φ, φ, hφ, hφ⟩
  have h1 : (unif (Signer → M.F × M.F)).bind (fun ks => (unif M.F).map fun Δ => update ks b (keyFor M (M.tag (ks b) v) v Δ))
      = ((unif ((Signer → M.F × M.F) × M.F)).map e).map Prod.fst := by
    rw [unif_prod, PMF.map_bind, PMF.map_bind]
    refine congrArg _ (funext fun ks => ?_)
    rw [PMF.map_comp, PMF.map_comp]; rfl
  rw [h1, unif_map_equiv, unif_prod, PMF.map_bind]
  calc (unif (Signer → M.F × M.F)).bind (fun a => ((unif M.F).map (a, ·)).map Prod.fst)
      = (unif (Signer → M.F × M.F)).bind (fun a => PMF.pure a) := by
        refine congrArg _ (funext fun a => ?_)
        rw [PMF.map_comp]
        exact PMF.map_const _ _
    _ = _ := PMF.bind_pure _

theorem newK_append (K : AttemptRec M → PMF (AttemptRec M → AttemptRec M)) (st : State M) (t : AttemptRec M) :
    newK K st.attempts.length { st with attempts := st.attempts ++ [t] } = K t := by
  simp [newK]

theorem mapAt_onlyAt_append (g : AttemptRec M → AttemptRec M) (st : State M) (t : AttemptRec M) :
    mapAt (onlyAt st.attempts.length g) { st with attempts := st.attempts ++ [t] } =
      { st with attempts := st.attempts ++ [g t] } := by
  simp only [mapAt, List.mapIdx_append, List.mapIdx_cons, List.mapIdx_nil, zero_add, onlyAt, if_true]
  congr 1
  congr 1
  apply List.ext_getElem?
  intro k
  simp only [List.getElem?_mapIdx]
  rcases h : st.attempts[k]? with _ | v
  · rfl
  · have hk : k < st.attempts.length := (List.getElem?_eq_some_iff.1 h).1
    simp only [Option.map_some, Option.some.injEq]
    show (if k = st.attempts.length then g v else v) = v
    rw [if_neg hk.ne]

/-- **The law of a new attempt is the same after the key's redraw.** -/
theorem key_prep_inv (roles : Roles) (X : Piece → NoncePiece) (u' : Piece → Dither) (own : Signer → Eta × Omega)
    (keys : Signer → M.F × M.F) (tags : Signer → M.F) (u : State M × Extra M) :
    (hostIX H E c a s piece (.inr (.prepare roles X u' own keys tags)) u).bind (fun r =>
      (newK (keyKernel c) u.1.attempts.length r.2.1).map fun g =>
        (r.1, mapAt (onlyAt u.1.attempts.length g) r.2.1, r.2.2)) =
      hostIX H E c a s piece (.inr (.prepare roles X u' own keys tags)) u := by
  rw [prep_law]
  simp only [PMF.bind_bind, PMF.bind_map]
  refine congrArg _ (funext fun x => congrArg _ (funext fun d => congrArg _ (funext fun fr => ?_)))
  simp only [Function.comp_def, newK_append, mapAt_onlyAt_append]
  set T := prepAttempt c a roles X u' own keys tags x d fr with hT
  rcases hb : starSigner c roles with _ | b
  · have hk : ∀ ks, keyKernel c (T ks) = PMF.pure id := fun ks => by
      simp [keyKernel, hT, prepAttempt, newAttempt, hb]
    simp only [hk, PMF.pure_map, id]
    exact PMF.bind_pure_comp _ _
  · have hk : ∀ ks, keyKernel c (T ks) = (unif M.F).map fun Δ =>
        (·.rekey c (keyFor M (M.tag (ks b) (own b)) (own b) Δ)) := fun ks => by
      have hown : (T ks).own b = own b := by
        simp [hT, prepAttempt, newAttempt, own_star c hb]
      have hkey : (T ks).key b = ks b := by
        simp [hT, prepAttempt, newAttempt, macKeys, starSigner_spec hb]
      have hrole : (T ks).roles = roles := rfl
      simp only [keyKernel, hrole, hb, hkey, hown]
    simp only [hk, PMF.map_comp]
    have e : ∀ ks Δ, (T ks).rekey c (keyFor M (M.tag (ks b) (own b)) (own b) Δ) =
        T (update ks b (keyFor M (M.tag (ks b) (own b)) (own b) Δ)) := fun ks Δ =>
      (prepAttempt_rekey c a roles X u' own keys tags x d fr ks hb _ (tag_keyFor _ _ _)).symm
    have e2 : ∀ ks Δ, prepReply c roles (T ks) =
        prepReply c roles (T (update ks b (keyFor M (M.tag (ks b) (own b)) (own b) Δ))) := fun ks Δ => by
      rw [← e]; rfl
    calc (unif (Signer → M.F × M.F)).bind (fun ks => (unif M.F).map ((fun g =>
          (prepReply c roles (T ks), { u.1 with attempts := u.1.attempts ++ [g (T ks)] },
            book c (.prepare roles X u' own keys tags) u.1 u.2)) ∘ fun Δ =>
              (·.rekey c (keyFor M (M.tag (ks b) (own b)) (own b) Δ))))
        = (unif (Signer → M.F × M.F)).bind (fun ks => (unif M.F).map fun Δ =>
            (fun ks' => (prepReply c roles (T ks'), { u.1 with attempts := u.1.attempts ++ [T ks'] },
              book c (.prepare roles X u' own keys tags) u.1 u.2))
              (update ks b (keyFor M (M.tag (ks b) (own b)) (own b) Δ))) := by
          refine congrArg _ (funext fun ks => congrArg _ (funext fun Δ => ?_))
          simp only [Function.comp, e, e2 ks Δ]
      _ = ((unif (Signer → M.F × M.F)).bind (fun ks => (unif M.F).map fun Δ =>
            update ks b (keyFor M (M.tag (ks b) (own b)) (own b) Δ))).map (fun ks' =>
              (prepReply c roles (T ks'), { u.1 with attempts := u.1.attempts ++ [T ks'] },
                book c (.prepare roles X u' own keys tags) u.1 u.2)) := by
          rw [PMF.map_bind]
          refine congrArg _ (funext fun ks => ?_)
          rw [PMF.map_comp]; rfl
      _ = _ := by rw [keys_redraw_unif]

theorem prep_mem {roles : Roles} {X : Piece → NoncePiece} {u' : Piece → Dither} {own : Signer → Eta × Omega}
    {keys : Signer → M.F × M.F} {tags : Signer → M.F} {u : State M × Extra M} {r}
    (hr : r ∈ (hostIX H E c a s piece (.inr (.prepare roles X u' own keys tags)) u).support) :
    ∃ t, r.2.1.attempts = u.1.attempts ++ [t] := by
  rw [prep_law] at hr
  simp only [PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hr
  obtain ⟨x, -, d, -, fr, -, ks, -, rfl⟩ := hr
  exact ⟨_, rfl⟩

/-- **The key's redraw commutes with every step.** -/
theorem key_commute_all (x : Empty ⊕ Ask M) (u : State M × Extra M) :
    (redraw (keyKernel c) u).bind (hostIX H E c a s piece x) =
      (hostIX H E c a s piece x u).bind fun r => (redraw (keyKernel c) r.2).map fun v => (r.1, v) := by
  rcases x with y | x
  · exact y.elim
  cases hx : x.isPrepare
  · exact key_commute H E c a s piece x hx u
  · cases x with
    | prepare roles X u' own keys tags =>
      exact redraw_commute_prep (keyKernel c) _ u (fun fs hfs => key_good H E c a s piece _ u fs hfs)
        (fun r hr => prep_mem H E c a s piece hr) (key_prep_inv H E c a s piece roles X u' own keys tags u)
    | _ => simp [Ask.isPrepare] at hx

theorem redraw_start (K : AttemptRec M → PMF (AttemptRec M → AttemptRec M)) (st : State M) (e : Extra M)
    (h : st.attempts = []) : redraw K (st, e) = PMF.pure (st, e) := by
  simp only [redraw, h, List.map_nil, listDraw, PMF.pure_map]
  congr 2
  cases st; simp_all [mapAt]

/-- **A run of the ideal parties has the law of itself followed by the key's redraw.** -/
theorem key_defer {α : Type} (p : Prog (Empty ⊕ Ask M) (PReply M) α) (u : State M × Extra M)
    (hu : u.1.attempts = []) :
    lawWith (hostIX H E c a s piece) p u =
      (lawWith (hostIX H E c a s piece) p u).bind fun r => (redraw (keyKernel c) r.2).map fun v => (r.1, v) := by
  have := Nunatak.lawWith_defer (h := hostIX H E c a s piece) (h' := hostIX H E c a s piece)
    (redraw (keyKernel c)) (Inv := fun _ => True) (fun x v _ => key_commute_all H E c a s piece x v)
    (fun _ _ _ _ _ => trivial) p (s := u) trivial
  rw [show u = (u.1, u.2) from rfl, redraw_start _ _ _ hu, PMF.pure_bind] at this
  exact this
end Prep
end Nunatak.Band.Protocol
