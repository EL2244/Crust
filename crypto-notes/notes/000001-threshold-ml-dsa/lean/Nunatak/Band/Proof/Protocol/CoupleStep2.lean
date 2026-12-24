import Nunatak.Band.Proof.Protocol.CouplePrep
/-! # Step 2 is coupled

An honest signer takes the other signer's opening. Both sides act only on a settled attempt. There the lazy parties hold
the true `ŵ₁` and openings, so the `w₁` that they unmask is the true one, which the online game showed, and the coarse cells
that they show a corrupt partner are those of the true part, which the online game showed too. -/
noncomputable section
namespace Nunatak.Band.Protocol
open Classical Finset Function Common
open Nunatak.Protocol (Party Roles Signer lackedBy roleOf pieceOf Corruption ModPair keyPieceAt Eta macKeys
  Challenge complete lacking)
open LowerBounds.Exact (law)
open scoped BigOperators ENNReal

variable {M : Mac}

/-- Two pure programs are coupled along a relation that their two images satisfy. -/
theorem coupled_pure_pure {α β γ δ : Type} {Rel : γ → δ → Prop} (x : α) (y : β) (f : α → γ) (g : β → δ)
    (h : Rel (f x) (g y)) :
    Coupled Rel 1 0 (law (f <$> (pure x : LowerBounds.Exact.Plain α))) (law (g <$> (pure y : LowerBounds.Exact.Plain β))) := by
  rw [LowerBounds.Exact.law_map, LowerBounds.Exact.law_map, LowerBounds.Exact.law_pure, LowerBounds.Exact.law_pure, PMF.pure_map,
    PMF.pure_map]
  exact Coupled.pure h

theorem not_settles_step2 {c : Corruption} {st : State M} (j : ℕ) (i : Signer) (m : Opening M) :
    ∀ j', ¬ Settles c (.step2 j i m) st j' := fun j' ⟨_, _, _, h, _⟩ => by cases h

/-- The signer of the hidden piece, where the other signer is corrupt. -/
theorem sender_bad {c : Corruption} {roles : Roles} {i : Signer} (h : c.At roles (roleOf i.rev)) :
    sender (lackedBy (c.role roles)) = some i := by
  rw [h.2]; fin_cases i <;> rfl

/-- The `w₁` that an honest signer unmasks with the true opening of the other is the true one. -/
theorem unmask {t : AttemptRec M} {A : Mat} (h : t.maskedW1 = highOf A t.X t.u + (t.own 0).1 + (t.own 1).1) (i : Signer) :
    t.maskedW1 - (t.own i).1 - (t.own i.rev).1 = highOf A t.X t.u := by
  rw [h]; fin_cases i <;> simp <;> abel

section Step2
variable (H : Bytes → Out) (E : Rho → Mat) (c : Corruption) (a : Rho × Mat) (s : Pair) (named : Party → ModPair)

/-- The state of the lazy parties after a step that leaves it, beside the simulator's. -/
theorem cinv_book (x : Ask M) {u : State M × Extra M} {v : SimState M × Log}
    (hi : CInv H E c a s (piecesOf s c named) u v) :
    CInv H E c a s (piecesOf s c named) (u.1, book c x u.1 u.2) v := ⟨hi.log, hi.table, hi.len, hi.rel, hi.past⟩

theorem sim_none {u : State M × Extra M} {v : SimState M × Log} (hi : CInv H E c a s (piecesOf s c named) u v) {j : ℕ}
    (ht : u.1.attempts[j]? = none) : v.1.st.attempts[j]? = none := by
  rw [List.getElem?_eq_none_iff] at ht ⊢; rw [hi.len]; exact ht

theorem sim_some {u : State M × Extra M} {v : SimState M × Log} (hi : CInv H E c a s (piecesOf s c named) u v) {j : ℕ}
    {t : AttemptRec M} (ht : u.1.attempts[j]? = some t) :
    ∃ t', v.1.st.attempts[j]? = some t' ∧ ARel H E c a s (piecesOf s c named) t t' (v.1.online j) := by
  have hlt : j < v.1.st.attempts.length := by rw [hi.len]; exact (List.getElem?_eq_some_iff.1 ht).1
  obtain ⟨t', ht'⟩ : ∃ t', v.1.st.attempts[j]? = some t' := ⟨_, List.getElem?_eq_getElem hlt⟩
  exact ⟨t', ht', hi.rel j t t' ht ht'⟩

/-- Storing related records at one place keeps the invariant. -/
theorem cinv_put {u : State M × Extra M} {v : SimState M × Log} (hi : CInv H E c a s (piecesOf s c named) u v) {j : ℕ}
    {t : AttemptRec M} (ht : u.1.attempts[j]? = some t) (t1 t1' : AttemptRec M) (e : Extra M)
    (h1 : ARel H E c a s (piecesOf s c named) t1 t1' (v.1.online j)) :
    CInv H E c a s (piecesOf s c named) (u.1.put j t1, e) (v.1.put j t1', v.2) := by
  have hlt : j < u.1.attempts.length := (List.getElem?_eq_some_iff.1 ht).1
  refine ⟨hi.log, hi.table, by simp [State.put, SimState.put, hi.len], fun k r r' hr hr' => ?_, fun k hk => ?_⟩
  · by_cases hkj : k = j
    · subst hkj
      simp only [State.put, List.getElem?_set_self hlt, Option.some.injEq] at hr
      simp only [SimState.put, State.put, List.getElem?_set_self (hi.len ▸ hlt), Option.some.injEq] at hr'
      subst hr; subst hr'; exact h1
    · simp only [State.put, List.getElem?_set_ne (Ne.symm hkj)] at hr
      simp only [SimState.put, State.put, List.getElem?_set_ne (Ne.symm hkj)] at hr'
      exact hi.rel k r r' hr hr'
  · exact hi.past k (by simpa [State.put] using hk)

theorem settled_stop {t : AttemptRec M} (i : Signer) : Settled c (t.stop i) ↔ Settled c t := Iff.rfl

theorem open_stop {t : AttemptRec M} (i : Signer) : Open c (t.stop i) ↔ Open c t := Iff.rfl

theorem setInv_stop {t : AttemptRec M} {msg : Bytes} (h : SetInv H E c a s (piecesOf s c named) t msg) (i : Signer) :
    SetInv H E c a s (piecesOf s c named) (t.stop i) msg :=
  { g := h.g, mw := h.mw, hmsg := h.hmsg, seen := h.seen, seenBad := h.seenBad, topSeen := h.topSeen, bandTop := h.bandTop,
    verdictBand := h.verdictBand, top := h.top, band := h.band, fine := h.fine, verdict := h.verdict,
    badBand := h.badBand, badVerdict := h.badVerdict }

/-- A stop keeps the relation. -/
theorem arel_stop {t t' : AttemptRec M} {o : Option Shown} (h : ARel H E c a s (piecesOf s c named) t t' o)
    (i : Signer) : ARel H E c a s (piecesOf s c named) (t.stop i) (t'.stop i) o :=
  { roles := h.roles, g := h.g, key := h.key, message := h.message, seen := h.seen, band := h.band,
    verdict := h.verdict, stopped := by simp only [AttemptRec.stop, h.stopped], offJ := h.offJ, omega := h.omega,
    ownOff := h.ownOff, heardBad := h.heardBad, heardNone := h.heardNone,
    settled := fun hs => by
      obtain ⟨msg, ho, hS, h1, h2⟩ := h.settled hs
      exact ⟨msg, ho, setInv_stop H E c a s named hS i, h1, h2⟩,
    unsettled := h.unsettled }

/-- An honest signer's seeing the true challenge keeps the relation of a settled attempt. -/
theorem arel_seen {t t' : AttemptRec M} {o : Option Shown} {msg : Bytes} (h : ARel H E c a s (piecesOf s c named) t t' o)
    (hset : Settled c t) (ho : o = some (shownT H E a s (piecesOf s c named) t msg c).1)
    (hS : SetInv H E c a s (piecesOf s c named) t msg) (hown : t'.own = t.own) (htag : t'.tag = t.tag) (i : Signer)
    (hi : ¬ c.At t.roles (roleOf i)) :
    ARel H E c a s (piecesOf s c named)
      { t with seen := update t.seen i (some (trueCh H E a s t msg, t.trueOffsets)) }
      { t' with seen := update t'.seen i (some (trueCh H E a s t msg, t.trueOffsets)) } o := by
  have hS1 : SetInv H E c a s (piecesOf s c named)
      { t with seen := update t.seen i (some (trueCh H E a s t msg, t.trueOffsets)) } msg :=
    { g := hS.g, mw := hS.mw, hmsg := hS.hmsg,
      seen := fun k hk hne => by
        by_cases hki : k = i
        · subst hki; simp only [update_self]; rfl
        · simp only [update_of_ne hki] at hne ⊢; exact hS.seen k hk hne,
      seenBad := fun k hk => by
        by_cases hki : k = i
        · subst hki; exact absurd hk hi
        · simp only [update_of_ne hki]; exact hS.seenBad k hk,
      topSeen := fun k hk => by
        by_cases hki : k = i
        · subst hki; simp
        · simp only [update_of_ne hki]; exact hS.topSeen k hk,
      bandTop := hS.bandTop, verdictBand := hS.verdictBand, top := hS.top, band := hS.band, fine := hS.fine,
      verdict := hS.verdict, badBand := hS.badBand, badVerdict := hS.badVerdict }
  exact ⟨h.roles, h.g, h.key, h.message,
    congrArg (fun f => update f i (some (trueCh H E a s t msg, t.trueOffsets))) h.seen,
    h.band, h.verdict, h.stopped, h.offJ, h.omega, h.ownOff, h.heardBad, h.heardNone,
    fun _ => ⟨msg, ho, hS1, hown, htag⟩, fun hn => absurd hset hn⟩

/-- **Step 2 is coupled.** -/
theorem couple_step2 (j : ℕ) (i : Signer) (m : Opening M) (u : State M × Extra M) (v : SimState M × Log)
    (hi : CInv H E c a s (piecesOf s c named) u v) :
    Coupled (fun r r' => r.1 = r'.1 ∧ CInv H E c a s (piecesOf s c named) r.2 r'.2) 1 0
      (lazyHost H E c a s (piecesOf s c named) (aKernel a.2 c) (.inr (.step2 j i m)) u)
      (hostO H E c a s named (.inr (.step2 j i m)) v) := by
  rw [lazyHost_of H E c a s _ _ _ u (not_settles_step2 j i m)]
  rcases ht : u.1.attempts[j]? with _ | t
  · have ht' := sim_none H E c a s named hi ht
    rw [hostIX_of H E c a s _ _ u (pure (none, u.1)) (by simp only [partiesI, ht]),
      hostO_of H E c a s named _ v (pure ((none, v.1), v.2)) (by simp only [simulator, ht']; rfl)]
    exact coupled_pure_pure _ _ _ _ ⟨rfl, cinv_book H E c a s named _ hi⟩
  obtain ⟨t', ht', hr⟩ := sim_some H E c a s named hi ht
  rcases hm : t.message i with _ | msg
  · have hm' : t'.message i = none := by rw [hr.message, hm]
    rw [hostIX_of H E c a s _ _ u (pure (none, u.1)) (by simp only [partiesI, ht, hm]),
      hostO_of H E c a s named _ v (pure ((none, v.1), v.2)) (by simp only [simulator, ht', hm']; rfl)]
    exact coupled_pure_pure _ _ _ _ ⟨rfl, cinv_book H E c a s named _ hi⟩
  have hm' : t'.message i = some msg := by rw [hr.message, hm]
  by_cases hC : ¬ c.At t.roles (roleOf i) ∧ t.seen i = none ∧ t.stopped i = false ∧
      (c.At t.roles (roleOf i.rev) ∨ t.message i.rev = some msg)
  swap
  · have hC' : ¬ (¬ c.At t'.roles (roleOf i) ∧ t'.seen i = none ∧ t'.stopped i = false ∧
        (c.At t'.roles (roleOf i.rev) ∨ t'.message i.rev = some msg)) := by
      rw [hr.roles, hr.seen, hr.stopped, hr.message]; exact hC
    rw [hostIX_of H E c a s _ _ u (pure (none, u.1)) (by simp only [partiesI, ht, hm]; rw [if_neg hC]),
      hostO_of H E c a s named _ v (pure ((none, v.1), v.2)) (by
        simp only [simulator, ht', hm']
        split
        · rename_i e1 _
          cases e1
          rw [if_neg hC']; rfl
        · rfl)]
    exact coupled_pure_pure _ _ _ _ ⟨rfl, cinv_book H E c a s named _ hi⟩
  have hset : Settled c t := settled_of hm hC.1 hC.2.2.2
  obtain ⟨msg', ho, hS, hown, htag⟩ := hr.settled hset
  obtain rfl : msg' = msg := by
    have := hS.hmsg i hC.1; rw [hm] at this; exact (Option.some.inj this).symm
  have hC' : ¬ c.At t'.roles (roleOf i) ∧ t'.seen i = none ∧ t'.stopped i = false ∧
      (c.At t'.roles (roleOf i.rev) ∨ t'.message i.rev = some msg') := by
    rw [hr.roles, hr.seen, hr.stopped, hr.message]; exact hC
  have hmsg' : t'.message i = some msg' := hm'
  have hkey : ∑ K, keyPieceAt (piecesOf s c named) t.roles K = (modq s.1, modq s.2) := sum_keyPieceAt_pieces c s named _
  have hx := shownT_eq H E a s (piecesOf s c named) t msg' c hS.g hkey
  set x := (shownT H E a s (piecesOf s c named) t msg' c).1 with hxdef
  set bad := c.At t.roles (roleOf i.rev) with hbad
  set m' : Opening M := if bad then m else (t.own i.rev, t.tag i.rev) with hm'def
  have hsim : (if c.At t'.roles (roleOf i.rev) then m else (t'.own i.rev, t'.tag i.rev)) = m' := by
    rw [hr.roles, hown, htag]
  by_cases hK : m'.2 = M.tag (t.key i.rev) m'.1 ∧ m'.1 = t.own i.rev
  swap
  · have hK' : ¬ ((if c.At t'.roles (roleOf i.rev) then m else (t'.own i.rev, t'.tag i.rev)).2 =
        M.tag (t'.key i.rev) (if c.At t'.roles (roleOf i.rev) then m else (t'.own i.rev, t'.tag i.rev)).1 ∧
        (if c.At t'.roles (roleOf i.rev) then m else (t'.own i.rev, t'.tag i.rev)).1 = t'.own i.rev) := by
      rw [hsim, hr.key, hown]; exact hK
    rw [hostIX_of H E c a s _ _ u (pure (none, u.1.put j (t.stop i))) (by
        simp only [partiesI, ht, hm]; rw [if_pos hC, if_neg hK]),
      hostO_of H E c a s named _ v (pure ((none, v.1.put j (t'.stop i)), v.2)) (by
        simp only [simulator, ht', hmsg', ho]; rw [if_pos hC', if_neg hK']; rfl)]
    exact coupled_pure_pure _ _ _ _ ⟨rfl, cinv_put H E c a s named hi ht _ _ _ (arel_stop H E c a s named hr i)⟩
  have hK' : (if c.At t'.roles (roleOf i.rev) then m else (t'.own i.rev, t'.tag i.rev)).2 =
      M.tag (t'.key i.rev) (if c.At t'.roles (roleOf i.rev) then m else (t'.own i.rev, t'.tag i.rev)).1 ∧
      (if c.At t'.roles (roleOf i.rev) then m else (t'.own i.rev, t'.tag i.rev)).1 = t'.own i.rev := by
    rw [hsim, hr.key, hown]; exact hK
  have hK2 : (if c.At t.roles (roleOf i.rev) then m else (t.own i.rev, t.tag i.rev)).1 = t.own i.rev := hK.2
  have hw : t.maskedW1 - (t.own i).1 - (if c.At t.roles (roleOf i.rev) then m else (t.own i.rev, t.tag i.rev)).1.1 =
      trueW1 a t := by rw [hK2]; exact unmask hS.mw i
  have hx1 : x.1.w1 = trueW1 a t := by rw [hx]
  have hx2 : x.1.offsets = t.trueOffsets := by rw [hx]
  have hx3 : (if c.At t'.roles (roleOf i.rev) then x.1.top else none) =
      (if bad then some (trueTop H E a s (piecesOf s c named) t msg' i) else none) := by
    rw [hr.roles]
    by_cases hb : bad
    · rw [if_pos hb, if_pos hb, hx]
      show Option.map _ (sender (lackedBy (c.role t.roles))) = _
      rw [sender_bad hb]; rfl
    · rw [if_neg hb, if_neg hb]
  rw [hostIX_of H E c a s _ _ u (pure (some (if bad then some (trueTop H E a s (piecesOf s c named) t msg' i) else none,
      if i = 0 ∧ c.At t.roles 0 then some (trueCh H E a s t msg').2.1 else none),
      u.1.put j { t with seen := update t.seen i (some (trueCh H E a s t msg', t.trueOffsets)) })) (by
        simp only [partiesI, ht, hm]; rw [if_pos hC, if_pos hK]
        simp only [digest_eq, challengeOf_eq, pw_pure_bind]
        rw [hw]; rfl),
    hostO_of H E c a s named _ v (pure ((some (if bad then some (trueTop H E a s (piecesOf s c named) t msg' i) else none,
      if i = 0 ∧ c.At t.roles 0 then some (trueCh H E a s t msg').2.1 else none),
      v.1.put j { t' with seen := update t'.seen i (some (trueCh H E a s t msg', t.trueOffsets)) }), v.2)) (by
        simp only [simulator, ht', hmsg', ho]; rw [if_pos hC', if_pos hK']
        simp only [lift, digest_eq, challengeOf_eq, pw_pure_bind]
        rw [hx3, hx1, hx2, hr.roles]; rfl)]
  exact coupled_pure_pure _ _ _ _ ⟨rfl, cinv_put H E c a s named hi ht _ _ _
    (arel_seen H E c a s named hr hset ho hS hown htag i hC.1)⟩
end Step2
end Nunatak.Band.Protocol
