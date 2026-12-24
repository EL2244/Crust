import Nunatak.Band.Proof.Protocol.MacBound
/-! # Redrawing the hidden part of open attempts

An attempt is *open* while it is not settled and no signer has seen its challenge. No step reads the hidden part of an
open attempt until it settles it, so a kernel that redraws the hidden parts of open attempts commutes with every step,
if the step that settles an attempt first redraws its hidden part itself. -/
noncomputable section
namespace Nunatak.Band.Protocol
open Classical Finset Function Common
open Nunatak.Protocol (Party Roles Signer lackedBy roleOf pieceOf Corruption ModPair keyPieceAt Eta macKeys
  Challenge complete)
open LowerBounds.Exact (law)
open scoped BigOperators ENNReal

variable {M : Mac}

/-- What a step keeps of an attempt: all that it draws when it is prepared, each message taken, each stop, and each
challenge seen; a signer sees a challenge only in a settled attempt. -/
def Keeps2 (c : Corruption) (t t' : AttemptRec M) : Prop :=
  t'.roles = t.roles ∧ t'.g = t.g ∧ t'.X = t.X ∧ t'.u = t.u ∧ t'.own = t.own ∧ t'.maskedW1 = t.maskedW1 ∧
    t'.key = t.key ∧ t'.tag = t.tag ∧ (∀ i, t.message i ≠ none → t'.message i = t.message i) ∧
    (∀ i, t.stopped i = true → t'.stopped i = true) ∧ (∀ i, t.seen i ≠ none → t'.seen i = t.seen i) ∧
    (∀ i, t'.seen i ≠ none → t.seen i ≠ none ∨ Settled c t)

theorem keeps2_refl (c : Corruption) (t : AttemptRec M) : Keeps2 c t t :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl, fun _ h => h, fun _ _ => rfl, fun _ h => Or.inl h⟩

theorem keeps2_of {c : Corruption} {t t' : AttemptRec M} (h1 : t'.roles = t.roles) (h2 : t'.g = t.g) (h3 : t'.X = t.X)
    (h4 : t'.u = t.u) (h5 : t'.own = t.own) (h6 : t'.maskedW1 = t.maskedW1) (h7 : t'.key = t.key) (h8 : t'.tag = t.tag)
    (h9 : t'.message = t.message) (h10 : ∀ i, t.stopped i = true → t'.stopped i = true) (h11 : t'.seen = t.seen) :
    Keeps2 c t t' :=
  ⟨h1, h2, h3, h4, h5, h6, h7, h8, fun _ _ => by rw [h9], h10, fun _ _ => by rw [h11], fun _ h => Or.inl (by rwa [h11] at h)⟩

theorem keeps2_msg {c : Corruption} {t t' : AttemptRec M} {i : Signer} {msg : Bytes}
    (h0 : ¬ c.At t.roles (roleOf i) ∧ t.message i = none)
    (h1 : t'.roles = t.roles) (h2 : t'.g = t.g) (h3 : t'.X = t.X) (h4 : t'.u = t.u) (h5 : t'.own = t.own)
    (h6 : t'.maskedW1 = t.maskedW1) (h7 : t'.key = t.key) (h8 : t'.tag = t.tag)
    (h9 : t'.message = update t.message i (some msg)) (h10 : t'.stopped = t.stopped) (h11 : t'.seen = t.seen) :
    Keeps2 c t t' := by
  refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, fun k hk => ?_, fun k hk => by rw [h10]; exact hk,
    fun _ _ => by rw [h11], fun _ h => Or.inl (by rwa [h11] at h)⟩
  rw [h9]
  by_cases hki : k = i
  · subst hki; exact absurd h0.2 hk
  · exact update_of_ne hki _ _

theorem keeps2_seen {c : Corruption} {t t' : AttemptRec M} {i : Signer} {v : Challenge × Offsets} {msg : Bytes}
    (hm : t.message i = some msg)
    (hc : ¬ c.At t.roles (roleOf i) ∧ t.seen i = none ∧ t.stopped i = false ∧
      (c.At t.roles (roleOf i.rev) ∨ t.message i.rev = some msg))
    (h1 : t'.roles = t.roles) (h2 : t'.g = t.g) (h3 : t'.X = t.X) (h4 : t'.u = t.u) (h5 : t'.own = t.own)
    (h6 : t'.maskedW1 = t.maskedW1) (h7 : t'.key = t.key) (h8 : t'.tag = t.tag) (h9 : t'.message = t.message)
    (h10 : t'.stopped = t.stopped) (h11 : t'.seen = update t.seen i (some v)) : Keeps2 c t t' := by
  refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, fun _ _ => by rw [h9], fun k hk => by rw [h10]; exact hk,
    fun k hk => ?_, fun _ _ => Or.inr (settled_of hm hc.1 hc.2.2.2)⟩
  rw [h11]
  by_cases hki : k = i
  · subst hki; exact absurd hc.2.1 hk
  · exact update_of_ne hki _ _

section Steps
variable (W : World) (c : Corruption) (a : Rho × Mat) (s : Pair) (piece : Party → ModPair)

set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
/-- **Every step keeps what the hidden part's kernel reads.** -/
theorem partiesI_keeps2 (x : Ask M) (st : State M) :
    Leaves (fun r => StRel (Keeps2 c) NoMsg st r.2) (partiesI W c a s piece (.inr x) st) := by
  cases x
  case step1 j i msg =>
    simp only [partiesI]
    split
    · exact leaves_pure (stRel_same (keeps2_refl c) (by rfl))
    split
    · split
      · refine leaves_bind _ fun _ => leaves_bind _ fun _ => leaves_bind _ fun _ => ?_
        exact leaves_pure (stRel_set (keeps2_refl c) (by assumption) (by rfl)
          (by exact keeps2_msg (by assumption) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl))
      · exact leaves_pure (stRel_set (keeps2_refl c) (by assumption) (by rfl)
          (by exact keeps2_msg (by assumption) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl))
    · exact leaves_pure (stRel_same (keeps2_refl c) (by rfl))
  all_goals simp only [partiesI, parties]
  all_goals repeat' (first
      | split
      | refine leaves_bind _ fun _ => ?_
      | refine leaves_map _ fun _ => ?_
      | exact leaves_pure (stRel_same (keeps2_refl c) (by rfl))
      | exact leaves_pure (stRel_set (keeps2_refl c) (by assumption) (by rfl)
          (by exact keeps2_of rfl rfl rfl rfl rfl rfl rfl rfl rfl (fun _ h => h) rfl))
      | exact leaves_pure (stRel_set (keeps2_refl c) (by assumption) (by rfl)
          (by exact keeps2_of rfl rfl rfl rfl rfl rfl rfl rfl rfl (stop_mono _ _) rfl))
      | exact leaves_pure (stRel_set (keeps2_refl c) (by assumption) (by rfl)
          (by exact keeps2_seen (by assumption) (by assumption) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl))
      | exact leaves_pure (stRel_append (keeps2_refl c) (by rfl) (fun _ => rfl)))
end Steps

/-! ## Open attempts -/

section LeavesMore
variable {Q α : Type} {R : Q → Type}
theorem leaves_mono {P P' : α → Prop} {p : Prog Q R α} (h : Leaves P p) (hm : ∀ a, P a → P' a) : Leaves P' p := by
  induction p with
  | ret a => exact hm a h
  | draw q k ih => exact fun b => ih b (h b)
  | ask x k ih => exact fun v => ih v (h v)
theorem leaves_and {P P' : α → Prop} {p : Prog Q R α} (h1 : Leaves P p) (h2 : Leaves P' p) :
    Leaves (fun a => P a ∧ P' a) p := by
  induction p with
  | ret a => exact ⟨h1, h2⟩
  | draw q k ih => exact fun b => ih b (h1 b) (h2 b)
  | ask x k ih => exact fun v => ih v (h1 v) (h2 v)
end LeavesMore

/-- An attempt is open while it is not settled and no signer has seen its challenge. -/
def Open (c : Corruption) (t : AttemptRec M) : Prop := ¬ Settled c t ∧ ∀ i, t.seen i = none

theorem settled_keep {c : Corruption} {t t' : AttemptRec M} (h : Keeps2 c t t') (hs : Settled c t) : Settled c t' := by
  obtain ⟨h1, -, -, -, -, -, -, -, h9, -⟩ := h
  intro i hi
  rw [h1] at hi
  obtain ⟨hm, he⟩ := hs i hi
  refine ⟨by rw [h9 i hm]; exact hm, fun hr => ?_⟩
  rw [h1] at hr
  rw [h9 i hm, h9 i.rev (by rw [he hr]; exact hm), he hr]

section Steps2
variable (W : World) (c : Corruption) (a : Rho × Mat) (s : Pair) (piece : Party → ModPair)

/-- The first step, where it does not settle its attempt, leaves it unsettled. -/
theorem step1_unsettled (j : ℕ) (i : Signer) (msg : Bytes) (st : State M)
    (hns : ¬ Settles c (.step1 j i msg) st j) :
    Leaves (fun r => ∀ t t', st.attempts[j]? = some t → r.2.attempts[j]? = some t' → ¬ Settled c t → ¬ Settled c t')
      (partiesI W c a s piece (.inr (.step1 j i msg)) st) := by
  simp only [partiesI]
  rcases hj : st.attempts[j]? with _ | t
  · exact leaves_pure fun t t' h => by simp at h
  simp only
  by_cases h1 : ¬ c.At t.roles (roleOf i) ∧ t.message i = none
  · rw [if_pos h1]
    by_cases h2 : c.At t.roles (roleOf i.rev) ∨ update t.message i (some msg) i.rev = some msg
    · exfalso
      refine hns ⟨i, msg, t, rfl, hj, h1.1, h1.2, ?_⟩
      rcases h2 with h2 | h2
      · exact Or.inl h2
      · exact Or.inr (by rwa [update_of_ne (rev_ne i)] at h2)
    · rw [if_neg h2]
      refine leaves_pure fun t0 t' h0 h' _ hs => ?_
      cases h0
      have hlt : j < st.attempts.length := (List.getElem?_eq_some_iff.1 hj).1
      simp only [State.put, List.getElem?_set_self hlt, Option.some.injEq] at h'
      subst h'
      have := (hs i h1.1).2
      by_cases hb : c.At t.roles (roleOf i.rev)
      · exact h2 (Or.inl hb)
      · exact h2 (Or.inr ((this hb).trans (by simp)))
  · rw [if_neg h1]
    refine leaves_pure fun t0 t' h h' hu => ?_
    cases h
    simp only at h'
    rw [hj] at h'; cases h'; exact hu

theorem settled_congr {c : Corruption} {t t' : AttemptRec M} (hr : t'.roles = t.roles) (hm : t'.message = t.message) :
    Settled c t' ↔ Settled c t := by
  unfold Settled; rw [hr, hm]

/-- **A step that settles no attempt keeps each attempt open or not.** -/
theorem partiesI_open (x : Ask M) (st : State M) (hns : ∀ j, ¬ Settles c x st j) :
    Leaves (fun r => ∀ (k : ℕ) (t t' : AttemptRec M), st.attempts[k]? = some t → r.2.attempts[k]? = some t' →
      (Open c t' ↔ Open c t)) (partiesI W c a s piece (.inr x) st) := by
  have hun : Leaves (fun r => ∀ (k : ℕ) (t t' : AttemptRec M), st.attempts[k]? = some t → r.2.attempts[k]? = some t' →
      ¬ Settled c t → ¬ Settled c t') (partiesI W c a s piece (.inr x) st) := by
    cases hx : x.isStep1
    · refine leaves_mono (leaves_and (partiesI_sameMsg W c a s piece x hx st) (partiesI_keeps2 W c a s piece x st))
        fun r ⟨h1, h2⟩ k t t' ht ht' hu => ?_
      obtain ⟨t1, ht1, hm⟩ := h1.1 k t ht
      obtain ⟨t2, ht2, hk⟩ := h2.1 k t ht
      rw [ht'] at ht1 ht2; cases ht1; cases ht2
      rwa [settled_congr hk.1 hm]
    · cases x with
      | step1 j i msg =>
        refine leaves_mono (leaves_and (partiesI_step1_msg W c a s piece j i msg st)
          (step1_unsettled W c a s piece j i msg st (hns j))) fun r ⟨h1, h2⟩ k t t' ht ht' hu => ?_
        by_cases hkj : k = j
        · subst hkj; exact h2 t t' ht ht' hu
        · rw [h1.2 k hkj, ht] at ht'; cases ht'; exact hu
      | _ => simp [Ask.isStep1] at hx
  refine leaves_mono (leaves_and hun (partiesI_keeps2 W c a s piece x st)) fun r ⟨h1, h2⟩ k t t' ht ht' => ?_
  obtain ⟨t2, ht2, hk⟩ := h2.1 k t ht
  rw [ht'] at ht2; cases ht2
  obtain ⟨-, -, -, -, -, -, -, -, -, -, h11, h12⟩ := id hk
  constructor
  · rintro ⟨hs', hn'⟩
    refine ⟨fun hs => hs' (settled_keep hk hs), fun i => ?_⟩
    by_contra hne
    have := h11 i hne
    rw [hn' i] at this
    exact hne this.symm
  · rintro ⟨hs, hn⟩
    refine ⟨h1 k t t' ht ht' hs, fun i => ?_⟩
    by_contra hne
    rcases h12 i hne with h | h
    · exact h (hn i)
    · exact hs h
end Steps2

/-! ## The record reads the attempt that the step touches -/

theorem book_touch (c : Corruption) (x : Ask M) (st : State M) (e : Extra M) (f : ℕ → AttemptRec M → AttemptRec M)
    (hf : ∀ j, touched x st = some j → (mapAt f st).attempts[j]? = st.attempts[j]?) :
    book c x (mapAt f st) e = book c x st e := by
  have h1 : falseRec c x (mapAt f st) = falseRec c x st := by
    cases x with
    | step2 j i m => simp only [falseRec, hf j rfl]
    | _ => rfl
  have h2 : hitOf c x (mapAt f st) = hitOf c x st := by
    cases x with
    | step1 j i msg =>
      simp only [hitOf, hf j rfl, mapAt_table]
      split <;> first | rfl | exact decide_eq_decide.2 Iff.rfl
    | _ => rfl
  have h3 : guessOf c x (mapAt f st) = guessOf c x st := by
    cases x with
    | request r => simp only [guessOf, hf r.attempt rfl]
    | _ => rfl
  simp only [book, h1, h2, h3]

/-- A step that does not settle an open attempt records nothing about its hidden part. -/
theorem book_open (c : Corruption) (x : Ask M) (st : State M) (e : Extra M) (j : ℕ) (t : AttemptRec M)
    (hj : st.attempts[j]? = some t) (hx : touched x st = some j) (ho : Open c t) (hns : ¬ Settles c x st j)
    (g : AttemptRec M → AttemptRec M) (hg : ∀ t, (g t).roles = t.roles ∧ (g t).message = t.message ∧
      (g t).seen = t.seen ∧ (g t).stopped = t.stopped) :
    book c x (mapAt (onlyAt j g) st) e = book c x st e := by
  have hg' : (mapAt (onlyAt j g) st).attempts[j]? = some (g t) := by rw [mapAt_onlyAt_get, hj]; rfl
  obtain ⟨g1, g2, g3, g4⟩ := hg t
  have h1 : falseRec c x (mapAt (onlyAt j g) st) = falseRec c x st := by
    cases x with
    | step2 j' i m =>
      simp only [touched, Option.some.injEq] at hx; subst hx
      have e1 : falseRec c (.step2 j' i m) st = none := by
        simp only [falseRec, hj]
        rcases hm : t.message i with _ | msg
        · rfl
        · simp only
          rw [if_neg]
          intro hc
          exact ho.1 (settled_of hm hc.1 (Or.inl hc.2.2.2.1))
      have e2 : falseRec c (.step2 j' i m) (mapAt (onlyAt j' g) st) = none := by
        simp only [falseRec, hg', g1, g2, g3, g4]
        rcases hm : t.message i with _ | msg
        · rfl
        · simp only
          rw [if_neg]
          intro hc
          exact ho.1 (settled_of hm hc.1 (Or.inl hc.2.2.2.1))
      rw [e1, e2]
    | _ => rfl
  have h2 : hitOf c x (mapAt (onlyAt j g) st) = hitOf c x st := by
    cases x with
    | step1 j' i msg =>
      simp only [touched, Option.some.injEq] at hx; subst hx
      have hn : ¬ (¬ c.At t.roles (roleOf i) ∧ t.message i = none ∧
          (c.At t.roles (roleOf i.rev) ∨ t.message i.rev = some msg)) := fun h =>
        hns ⟨i, msg, t, rfl, hj, h.1, h.2.1, h.2.2⟩
      simp only [hitOf, hg', hj, g1, g2]
      rw [decide_eq_false (fun h => hn ⟨h.1, h.2.1, h.2.2.1⟩), decide_eq_false (fun h => hn ⟨h.1, h.2.1, h.2.2.1⟩)]
    | _ => rfl
  have h3 : guessOf c x (mapAt (onlyAt j g) st) = guessOf c x st := by
    cases x with
    | request r =>
      simp only [touched, Option.some.injEq] at hx; subst hx
      simp only [guessOf, hg', hj, g1, g2]
    | _ => rfl
  simp only [book, h1, h2, h3]

/-! ## Kernels of hidden parts -/

/-- A kernel that changes only the hidden parts of open attempts, and reads only what steps keep. -/
structure HideKernel (c : Corruption) (K : AttemptRec M → PMF (AttemptRec M → AttemptRec M)) : Prop where
  closed : ∀ t, ¬ Open c t → K t = PMF.pure id
  hides : ∀ t, Open c t → ∀ g ∈ (K t).support, g = id ∨ ∃ h, g = (·.hide c h)
  congr : ∀ t t', Keeps2 c t t' → (Open c t' ↔ Open c t) → K t' = K t

theorem hide_fields (c : Corruption) (h : Hid M) (t : AttemptRec M) :
    (t.hide c h).roles = t.roles ∧ (t.hide c h).message = t.message ∧ (t.hide c h).seen = t.seen ∧
      (t.hide c h).stopped = t.stopped := ⟨rfl, rfl, rfl, rfl⟩

section Good
variable (H : Bytes → Out) (E : Rho → Mat) (c : Corruption) (a : Rho × Mat) (s : Pair) (piece : Party → ModPair)
variable {K : AttemptRec M → PMF (AttemptRec M → AttemptRec M)}

theorem kernel_mem (hK : HideKernel c K) {u : State M × Extra M} {fs : List (AttemptRec M → AttemptRec M)}
    (hfs : fs ∈ (listDraw (u.1.attempts.map K)).support) (k : ℕ) (hk : k < fs.length) (t : AttemptRec M)
    (ht : u.1.attempts[k]? = some t) : fs[k] = id ∨ (Open c t ∧ ∃ h, fs[k] = (·.hide c h)) := by
  have h2 := mem_listDraw hfs
  have hk' : k < u.1.attempts.length := by have := h2.length_eq; simp at this; omega
  have hmem : fs[k] ∈ (K t).support := by
    rw [List.getElem?_eq_getElem hk', Option.some.injEq] at ht
    have := forall₂_get h2 k hk (by simpa using hk')
    simpa [← ht] using this
  by_cases ho : Open c t
  · rcases hK.hides t ho _ hmem with e | e
    · exact Or.inl e
    · exact Or.inr ⟨ho, e⟩
  · rw [hK.closed t ho] at hmem; exact Or.inl (by simpa using hmem)

/-- **Allowed changes of open attempts commute with every step that settles none.** -/
theorem hide_good (hK : HideKernel c K) (x : Ask M) (u : State M × Extra M) (hns : ∀ j, ¬ Settles c x u.1 j)
    (fs : List (AttemptRec M → AttemptRec M)) (hfs : fs ∈ (listDraw (u.1.attempts.map K)).support) :
    hostIX H E c a s piece (.inr x) (mapAt (fnOf fs) u.1, u.2) =
      (hostIX H E c a s piece (.inr x) u).map fun r => (r.1, mapAt (fnOf fs) r.2.1, r.2.2) := by
  have hlen : fs.length = u.1.attempts.length := by simpa using (mem_listDraw hfs).length_eq
  have hgood := partiesI_good (PW H E) c a s piece x u.1 fs hlen fun j hj hlt t ht => by
    rcases kernel_mem c hK hfs j hlt t ht with e | ⟨ho, h, e⟩
    · rw [e]; exact jgood_id (PW H E) c a s piece x j t
    · rw [e]
      intro st' hst'
      refine partiesI_hide (PW H E) c a s piece x st' j t hst' (touched_step hj (by omega) st') ho.1 ho.2 ?_ h
      rintro ⟨i, msg, t', rfl, ht', h1, h2, h3⟩
      rw [hst'] at ht'; cases ht'
      exact hns j ⟨i, msg, t, rfl, ht, h1, h2, h3⟩
  have hbook : bookAt (Q := Empty) c (.inr x) (mapAt (fnOf fs) u.1) u.2 = bookAt (Q := Empty) c (.inr x) u.1 u.2 := by
    simp only [bookAt]
    rcases hj : touched x u.1 with _ | j
    · exact book_touch c x u.1 u.2 _ fun j' h => by rw [hj] at h; cases h
    by_cases hlt : j < fs.length
    · obtain ⟨t, ht⟩ : ∃ t, u.1.attempts[j]? = some t := ⟨_, List.getElem?_eq_getElem (by omega)⟩
      rw [fnOf_split fs j hlt]
      have hst' : (mapAt (fnOf (fs.set j id)) u.1).attempts[j]? = some t := by
        rw [mapAt_get, fnOf_set_self, ht]; rfl
      have e2 : book c x (mapAt (fnOf (fs.set j id)) u.1) u.2 = book c x u.1 u.2 :=
        book_touch c x u.1 u.2 _ fun j' h => by
          rw [hj] at h; cases h; rw [hst', ht]
      rw [← e2]
      rcases kernel_mem c hK hfs j hlt t ht with e | ⟨ho, h, e⟩
      · rw [e]
        refine book_touch c x _ u.2 _ fun j' h => ?_
        rw [touched_mapAt, hj] at h; cases h
        rw [mapAt_onlyAt_get]; simp
      · rw [e]
        refine book_open c x _ u.2 j t hst' (by rw [touched_mapAt]; exact hj) ho ?_ _ (hide_fields c h)
        rintro ⟨i, msg, t', rfl, ht', h1, h2, h3⟩
        rw [hst'] at ht'; cases ht'
        exact hns j ⟨i, msg, t, rfl, ht, h1, h2, h3⟩
    · exact book_touch c x u.1 u.2 _ fun j' h => by
        rw [hj] at h; cases h
        rw [mapAt_get, fnOf_past fs _ (by omega)]; simp
  unfold hostIX
  rw [hbook]
  refine Eq.trans (congrArg (fun q : (PW H E).Prog (PReply M (.inr x) × State M) =>
    LowerBounds.Exact.law ((fun r : PReply M (.inr x) × State M => (r.1, r.2, bookAt c (Sum.inr x) u.1 u.2)) <$> q)) hgood) ?_
  exact law_map_map' _ _ _ _ _ fun _ => rfl

/-- **The redraw of open attempts commutes with every step that neither settles nor prepares.** -/
theorem hide_commute (hK : HideKernel c K) (x : Ask M) (hx : x.isPrepare = false) (u : State M × Extra M)
    (hns : ∀ j, ¬ Settles c x u.1 j) :
    (redraw K u).bind (hostIX H E c a s piece (.inr x)) =
      (hostIX H E c a s piece (.inr x) u).bind fun r => (redraw K r.2).map fun v => (r.1, v) := by
  refine redraw_commute K _ u (fun fs hfs => hide_good H E c a s piece hK x u hns fs hfs) ?_
  intro r hr
  obtain ⟨-, -, r', hr', e2⟩ := hostIX_mem H E c a s piece hr
  have hl := leaves_law (partiesI_len (PW H E) c a s piece x hx u.1) r' hr'
  have hk2 := leaves_law (partiesI_keeps2 (PW H E) c a s piece x u.1) r' hr'
  have ho := leaves_law (partiesI_open (PW H E) c a s piece x u.1 hns) r' hr'
  rw [e2] at hl hk2 ho
  apply List.ext_getElem (by simp [hl])
  intro k h1 h2
  simp only [List.getElem_map]
  have h1' : k < r.2.1.attempts.length := by simpa using h1
  have h2' : k < u.1.attempts.length := by simpa using h2
  have ht := List.getElem?_eq_getElem h2'
  have ht' := List.getElem?_eq_getElem h1'
  obtain ⟨t', ht'', hk⟩ := hk2.1 k _ ht
  rw [ht'] at ht''; cases ht''
  exact hK.congr _ _ hk (ho k _ _ ht ht')
end Good

/-! ## The step that settles an attempt -/

theorem listDraw_split {α : Type} (ps : List (PMF α)) (j : ℕ) (hj : j < ps.length) (d : α) :
    listDraw ps = (listDraw (ps.set j (PMF.pure d))).bind fun fs => ps[j].map fun g => fs.set j g := by
  induction ps generalizing j with
  | nil => simp at hj
  | cons p ps ih =>
    cases j with
    | zero =>
      simp only [List.set_cons_zero, listDraw, PMF.pure_bind, List.getElem_cons_zero, PMF.bind_map]
      simp only [Function.comp_def, List.set_cons_zero, ← PMF.bind_pure_comp]
      exact PMF.bind_comm _ _ _
    | succ j =>
      simp only [List.set_cons_succ, listDraw, List.getElem_cons_succ]
      rw [ih j (by simpa using hj), PMF.bind_bind]
      simp only [PMF.map_bind]
      refine congrArg _ (funext fun a => ?_)
      rw [PMF.bind_map]
      refine congrArg _ (funext fun fs => ?_)
      simp only [Function.comp_def, PMF.map_comp, List.set_cons_succ]

theorem fnOf_set_split (fs : List (AttemptRec M → AttemptRec M)) (j : ℕ) (hj : j < fs.length) (hid : fs[j] = id)
    (g : AttemptRec M → AttemptRec M) (st : State M) :
    mapAt (fnOf (fs.set j g)) st = mapAt (fnOf fs) (mapAt (onlyAt j g) st) := by
  rw [mapAt_mapAt]
  congr 1
  funext k t
  simp only [fnOf, onlyAt, Function.comp, List.getD_eq_getElem?_getD]
  by_cases hk : k = j
  · subst hk; simp [List.getElem?_set_self hj, List.getElem?_eq_getElem hj, hid]
  · simp [List.getElem?_set_ne (Ne.symm hk), hk]

section Settle
variable (W : World) (c : Corruption) (a : Rho × Mat) (s : Pair) (piece : Party → ModPair)

/-- The step that settles an attempt leaves it settled, and the others as they were. -/
theorem settle_leaves (j : ℕ) (i : Signer) (msg : Bytes) (st : State M) (t : AttemptRec M)
    (hj : st.attempts[j]? = some t) (h1 : ¬ c.At t.roles (roleOf i)) (h2 : t.message i = none)
    (h3 : c.At t.roles (roleOf i.rev) ∨ t.message i.rev = some msg) :
    Leaves (fun r => ∃ t', r.2.attempts = st.attempts.set j t' ∧ Settled c t')
      (partiesI W c a s piece (.inr (.step1 j i msg)) st) := by
  simp only [partiesI, hj]
  rw [if_pos ⟨h1, h2⟩]
  have h3' : c.At t.roles (roleOf i.rev) ∨ update t.message i (some msg) i.rev = some msg := by
    rcases h3 with h3 | h3
    · exact Or.inl h3
    · exact Or.inr (by rw [update_of_ne (rev_ne i)]; exact h3)
  rw [if_pos h3']
  refine leaves_bind _ fun ζT => leaves_bind _ fun _ => leaves_bind _ fun _ => leaves_pure ⟨_, rfl, ?_⟩
  exact settled_of (t := { { t with message := update t.message i (some msg) } with trueOffsets := ζT.1 })
    (msg := msg) (by simp) h1 h3'
end Settle
end Nunatak.Band.Protocol
