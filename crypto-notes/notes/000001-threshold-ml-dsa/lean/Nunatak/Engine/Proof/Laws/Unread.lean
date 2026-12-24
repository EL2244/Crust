import Nunatak.Engine.Proof.Laws.DeliveryDefs
/-! # The view reads the hidden values at the plan's items alone

What the corrupt signer sees of the adder reads the hidden nonce pieces only at the plan's fresh nonces, the values of the
attempts only at the plan's attempts, and no key. So two drawn values with one read part give one view. -/
noncomputable section
namespace Nunatak.Engine.Laws
open Classical Finset Function Common Nunatak.Protocol
open Nunatak.Adder (Bit Local Slot Dealt)

variable {F : Field₂} {M : EtaMac}

namespace Setting
variable (S : Setting F M)

/-- Two hidden values agree on all that the adder reads: the pieces of the plan's fresh nonces, the pieces and the masks of
the plan's attempts, and the halves. -/
structure Agree (ω ω' : Hidden M) : Prop where
  nonce : ∀ k : Fin cap, k.val < S.rq.plan.fresh → ω.1.nonce k = ω'.1.nonce k
  attempt : ∀ a : Fin cap, a.val < S.rq.plan.attempts.length → ω.1.attempt a = ω'.1.attempt a
  eta : ∀ a : Fin cap, a.val < S.rq.plan.attempts.length → ω.1.eta a = ω'.1.eta a
  halves : ω.2 = ω'.2

/-- An attempt of a well-formed plan names a nonce of the plan. -/
theorem placeOf_lt (hOk : S.Ok) {a : ℕ} (ha : a < S.rq.plan.attempts.length) :
    S.rq.plan.placeOf a < S.rq.plan.nonces := by
  refine hOk.1.2.2.2.2.1 _ ?_
  unfold Plan.placeOf
  rw [List.getD_eq_getElem _ _ ha]
  exact List.getElem_mem ha

/-- The hidden piece of a nonce of the plan reads the hidden values only at the plan's fresh nonces. -/
theorem noncePiece_agree (hOk : S.Ok) {ω ω' : Hidden M}
    (hn : ∀ k : Fin cap, k.val < S.rq.plan.fresh → ω.1.nonce k = ω'.1.nonce k) {j : ℕ} (hj : j < S.rq.plan.nonces) :
    noncePiece (S.hiddenSeed ω) S.sid S.rq.plan j = noncePiece (S.hiddenSeed ω') S.sid S.rq.plan j := by
  unfold noncePiece
  by_cases hf : j < S.rq.plan.fresh
  · have ho : S.rq.plan.oldAt j = none := if_pos hf
    rw [ho]
    show (S.hiddenSeed ω S.sid).nonce (toCap j) = (S.hiddenSeed ω' S.sid).nonce (toCap j)
    rw [hidden_nonce, hidden_nonce]
    exact hn _ (lt_of_le_of_lt (Nat.mod_le _ _) hf)
  · have hl : j - S.rq.plan.fresh < S.rq.plan.old.length := by
      unfold Plan.nonces at hj; omega
    obtain ⟨⟨s', n⟩, ho, hne⟩ : ∃ x, S.rq.plan.oldAt j = some x ∧ x.1 ≠ S.sid :=
      ⟨S.rq.plan.old[j - S.rq.plan.fresh], by unfold Plan.oldAt; rw [if_neg hf, List.getElem?_eq_getElem hl],
        hOk.2 _ (List.getElem_mem hl)⟩
    have e : ∀ ω₁ : Hidden M, S.hiddenSeed ω₁ s' = S.old s' := fun _ => if_neg hne
    simp only [ho, e]

variable {S}

/-- The honest signer's index at an item of the plan. -/
theorem Agree.hidIndex (hOk : S.Ok) {ω ω' : Hidden M} (h : S.Agree ω ω') (s : Side) {k : Fin cap}
    (hk : k.val < S.rq.plan.items s) (c : Fin s.coords) : S.hidIndex ω s k c = S.hidIndex ω' s k c := by
  cases s
  · simp only [Setting.hidIndex, h.nonce k hk]
  · simp only [Setting.hidIndex, h.attempt k hk, h.eta k hk, S.noncePiece_agree hOk h.nonce (S.placeOf_lt hOk hk)]

/-- The dealt halves. -/
theorem Agree.dealt (hOk : S.Ok) {ω ω' : Hidden M} (h : S.Agree ω ω') : S.dealt ω = S.dealt ω' := by
  funext s k c
  rw [S.dealt_apply, S.dealt_apply]
  by_cases hk : k.val < S.rq.plan.items s
  · simp only [if_pos hk, h.hidIndex hOk s hk c, h.halves]
    rfl
  · simp only [if_neg hk]
    rfl

/-- The dealt halves that the corrupt signer sees. -/
theorem Agree.viewDealt (hOk : S.Ok) {ω ω' : Hidden M} (h : S.Agree ω ω') : S.viewDealt ω = S.viewDealt ω' := by
  unfold Setting.viewDealt; rw [h.dealt hOk]

/-- The honest signer's local values at an item of the plan. -/
theorem Agree.locAt (hOk : S.Ok) {ω ω' : Hidden M} (h : S.Agree ω ω') (s : Side) {k : Fin cap}
    (hk : k.val < S.rq.plan.items s) (c : Fin s.coords) : S.locAt ω s k c = S.locAt ω' s k c := by
  rw [S.locAt_eq, S.locAt_eq, h.hidIndex hOk s hk c, h.dealt hOk, h.halves]

/-- The halves of the nonce side. -/
theorem Agree.half_nonce (hB : Facts.Bridge) (hC : Facts.Causal) (hOk : S.Ok) {ω ω' : Hidden M} (h : S.Agree ω ω')
    (t : List (Opening .commit)) {o : ℕ} (ho : o < S.nonceOpenings) : S.half ω t o = S.half ω' t o := by
  funext k c
  rw [S.half_eq hB hC, S.half_eq hB hC, if_pos ho, if_pos ho]
  by_cases hkc : k.val < S.rq.plan.fresh ∧ c.val < 1280
  · rw [dif_pos hkc, dif_pos hkc, h.locAt hOk .nonce hkc.1]
    simp only [rAt_nonce]
  · rw [dif_neg hkc, dif_neg hkc]

/-- The bits of piece C. -/
theorem Agree.rAt (hB : Facts.Bridge) (hC : Facts.Causal) (hOk : S.Ok) {ω ω' : Hidden M} (h : S.Agree ω ω')
    (t : List (Opening .commit)) (s : Side) (k : Fin cap) (c : Fin s.coords) : S.rAt ω t s k c = S.rAt ω' t s k c := by
  refine S.rAt_congr ?_ s k c
  rw [sent_eq_ofFn, sent_eq_ofFn]
  exact congrArg List.ofFn (funext fun o => h.half_nonce hB hC hOk t o.2)

/-- Each half of the honest signer. -/
theorem Agree.half (hB : Facts.Bridge) (hC : Facts.Causal) (hOk : S.Ok) {ω ω' : Hidden M} (h : S.Agree ω ω')
    (t : List (Opening .commit)) (o : ℕ) : S.half ω t o = S.half ω' t o := by
  by_cases ho : o < S.nonceOpenings
  · exact h.half_nonce hB hC hOk t ho
  funext k c
  rw [S.half_eq hB hC, S.half_eq hB hC, if_neg ho, if_neg ho]
  by_cases hk : k.val < S.rq.plan.attempts.length
  · rw [if_pos hk, if_pos hk, h.locAt hOk .commit hk, h.rAt hB hC hOk t]
  · rw [if_neg hk, if_neg hk]

/-- All halves of the honest signer. -/
theorem Agree.halves_eq (hB : Facts.Bridge) (hC : Facts.Causal) (hOk : S.Ok) {ω ω' : Hidden M} (h : S.Agree ω ω')
    (t : List (Opening .commit)) : S.halves ω t = S.halves ω' t :=
  funext fun o => h.half hB hC hOk t o.val

/-- The halves sent so far. -/
theorem Agree.sent (hB : Facts.Bridge) (hC : Facts.Causal) (hOk : S.Ok) {ω ω' : Hidden M} (h : S.Agree ω ω')
    (t : List (Opening .commit)) (o : ℕ) : S.sent ω t o = S.sent ω' t o := by
  rw [sent_eq_ofFn, sent_eq_ofFn]
  exact congrArg List.ofFn (funext fun o' => h.half hB hC hOk t o'.val)

/-- Hidden values that agree and have the same tags give the same views. -/
theorem Agree.cons (hB : Facts.Bridge) (hC : Facts.Causal) (hOk : S.Ok) {ω ω' : Hidden M} (h : S.Agree ω ω')
    (ht : S.tags ω = S.tags ω') (t : List (Opening .commit)) (o : ℕ) (U : Tags M) (d : (s : Side) → Halves s)
    (m : List (Opening .commit)) : S.Cons t o U d m ω ↔ S.Cons t o U d m ω' := by
  unfold Cons
  rw [ht, h.viewDealt hOk, h.sent hB hC hOk t o]

/-- The high bits of an attempt of the plan. -/
theorem Agree.w1At (hOk : S.Ok) {ω ω' : Hidden M}
    (hn : ∀ k : Fin cap, k.val < S.rq.plan.fresh → ω.1.nonce k = ω'.1.nonce k) {a : Fin cap}
    (ha : a.val < S.rq.plan.attempts.length) (hp : ω.1.attempt a = ω'.1.attempt a) : S.w1At ω a = S.w1At ω' a := by
  have h1 : ∀ L, noncePiece (S.seeds ω L) S.sid S.rq.plan (S.rq.plan.placeOf a.val) =
      noncePiece (S.seeds ω' L) S.sid S.rq.plan (S.rq.plan.placeOf a.val) := by
    intro L
    unfold Setting.seeds
    split_ifs
    · rfl
    · rfl
    · exact S.noncePiece_agree hOk hn (S.placeOf_lt hOk ha)
  have h2 : ∀ L, (S.seeds ω L S.sid).attempt a = (S.seeds ω' L S.sid).attempt a := by
    intro L
    unfold Setting.seeds
    split_ifs
    · rfl
    · rfl
    · rw [hidden_attempt, hidden_attempt, hp]
  simp only [Setting.w1At, h1, h2]

variable (S)

/-- Drawn values with one read part give hidden values that agree. -/
theorem agree_build (e : ZMod (8 * q) ≃ Fin q × Fin 8) (κ κ' : Keys M) (f : Free) {r r' : Drawn}
    (h : S.readOf r = S.readOf r') : S.Agree (build e κ f r) (build e κ' f r') := by
  have h1 := congrArg (·.1) h
  have h2 := congrArg (·.2.1) h
  have h3 := congrArg (·.2.2.1) h
  have h4 := congrArg (·.2.2.2) h
  simp only [readOf] at h1 h2 h3 h4
  refine ⟨fun k hk => ?_, fun _ _ => rfl, fun a ha => ?_, ?_⟩
  · funext c
    have := congrFun h1 ⟨(k, c), hk⟩
    show e.symm (f.1 k c, (r.1 (k, c)).1) = e.symm (f.1 k c, (r'.1 (k, c)).1)
    rw [show (r.1 (k, c)).1 = (r'.1 (k, c)).1 from this]
  · funext c
    exact congrFun h2 ⟨(a, c), ha⟩
  · funext s
    cases s
    · funext k c; exact congrFun h3 (k, c)
    · funext a c; exact congrFun h4 (a, c)

/-- **The view reads the drawn values only through their read part.** -/
theorem seen_congr (hB : Facts.Bridge) (hC : Facts.Causal) (hOk : S.Ok) (e : ZMod (8 * q) ≃ Fin q × Fin 8) (f : Free)
    (t : List (Opening .commit)) {r r' : Drawn} (h : S.readOf r = S.readOf r') : S.seen e f t r = S.seen e f t r' := by
  have hA := S.agree_build (M := M) e 0 0 f h
  unfold seen
  rw [hA.viewDealt hOk, hA.halves_eq hB hC hOk t]
end Setting
end Nunatak.Engine.Laws
