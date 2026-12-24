import Nunatak.Band.Proof.Protocol.Local
/-! # What a step does not read

Before an attempt is settled, no step reads its hidden part: the piece `J` of its nonce and dithers, the opening of the
signer that holds `J` with its tag, and `ŵ₁`. And no step reads the key of `P*`'s signer but through the tag on `P*`'s
opening. So changing these before a step is changing them after it. -/
noncomputable section
namespace Nunatak.Band.Protocol
open Classical Finset Function Common
open Nunatak.Protocol (Party Roles Signer lackedBy roleOf pieceOf Corruption ModPair keyPieceAt Eta macKeys
  Challenge complete)
open LowerBounds.Exact (law)

variable {M : Mac}

/-- The hidden part of an attempt: the piece `J` of its nonce and of its dithers, the opening of the signer that holds `J`
and its tag, and `ŵ₁`. -/
abbrev Hid (M : Mac) := NoncePiece × Dither × (Eta × Omega) × M.F × Eta

/-- The attempt with its hidden part replaced. -/
def AttemptRec.hide (c : Corruption) (t : AttemptRec M) (h : Hid M) : AttemptRec M :=
  { t with
    X := update t.X (t.hidden c) h.1
    u := update t.u (t.hidden c) h.2.1
    own := fun k => if pieceOf k = t.hidden c then h.2.2.1 else t.own k
    tag := fun k => if pieceOf k = t.hidden c then h.2.2.2.1 else t.tag k
    maskedW1 := h.2.2.2.2 }

/-- The attempt with the key of `P*`'s signer replaced. -/
abbrev AttemptRec.rekey (c : Corruption) (t : AttemptRec M) (κ : M.F × M.F) : AttemptRec M :=
  { t with key := fun k => if roleOf k = c.role t.roles then κ else t.key k }

/-- A change of attempt `j` alone. -/
def onlyAt (j : ℕ) (g : AttemptRec M → AttemptRec M) : ℕ → AttemptRec M → AttemptRec M :=
  fun k t => if k = j then g t else t

/-- The ask settles attempt `j`. -/
def Settles (c : Corruption) (x : Ask M) (st : State M) (j : ℕ) : Prop :=
  ∃ i msg t, x = .step1 j i msg ∧ st.attempts[j]? = some t ∧ ¬ c.At t.roles (roleOf i) ∧ t.message i = none ∧
    (c.At t.roles (roleOf i.rev) ∨ t.message i.rev = some msg)

@[simp] theorem onlyAt_self (j : ℕ) (g : AttemptRec M → AttemptRec M) : onlyAt j g j = g := by
  funext t; simp [onlyAt]

theorem mapAt_onlyAt_get (j : ℕ) (g : AttemptRec M → AttemptRec M) (st : State M) :
    (mapAt (onlyAt j g) st).attempts[j]? = (st.attempts[j]?).map g := by
  rw [mapAt_get, onlyAt_self]

theorem mapAt_onlyAt_put (j : ℕ) (g : AttemptRec M → AttemptRec M) (st : State M) (t : AttemptRec M) :
    mapAt (onlyAt j g) (st.put j t) = (mapAt (onlyAt j g) st).put j (g t) := by
  rw [mapAt_put]; congr 1; simp [onlyAt]

/-- The partner of a corrupt signer is honest. -/
theorem honest_rev {c : Corruption} {roles : Roles} {i : Signer} (h : c.At roles (roleOf i)) :
    ¬ c.At roles (roleOf i.rev) := fun h' => by
  have e := h.2.symm.trans h'.2
  revert e; fin_cases i <;> decide

section Hide
variable (W : World) (c : Corruption) (a : Rho × Mat) (s : Pair) (piece : Party → ModPair)

set_option linter.unusedSimpArgs false in
set_option linter.unusedTactic false in
set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
/-- **A step that does not settle an attempt does not read its hidden part.** -/
theorem partiesI_hide (x : Ask M) (st : State M) (j : ℕ) (t : AttemptRec M) (hj : st.attempts[j]? = some t)
    (hx : touched x st = some j) (hu : ¬ Settled c t) (hseen : ∀ i, t.seen i = none) (hns : ¬ Settles c x st j)
    (h : Hid M) :
    partiesI W c a s piece (.inr x) (mapAt (onlyAt j (·.hide c h)) st) =
      (fun r => (r.1, mapAt (onlyAt j (·.hide c h)) r.2)) <$> partiesI W c a s piece (.inr x) st := by
  have hlt : j < st.attempts.length := (List.getElem?_eq_some_iff.1 hj).1
  cases x with
  | offsets y => simp [touched] at hx
  | prepare roles X u own keys tags =>
    simp only [touched, Option.some.injEq] at hx; omega
  | step1 j' i msg =>
    simp only [touched, Option.some.injEq] at hx; subst hx
    generalize hs' : mapAt (onlyAt j' (·.hide c h)) st = st'
    have hg : st'.attempts[j']? = some (t.hide c h) := by rw [← hs', mapAt_onlyAt_get, hj]; rfl
    simp only [partiesI, hg, hj]
    subst hs'
    have e1 : (t.hide c h).roles = t.roles := rfl
    have e2 : (t.hide c h).message = t.message := rfl
    simp only [e1, e2]
    by_cases h1 : ¬ c.At t.roles (roleOf i) ∧ t.message i = none
    · rw [if_pos h1, if_pos h1]
      have h2 : ¬ (c.At t.roles (roleOf i.rev) ∨ update t.message i (some msg) i.rev = some msg) := by
        intro h2
        refine hns ⟨i, msg, t, rfl, hj, h1.1, h1.2, ?_⟩
        rcases h2 with h2 | h2
        · exact Or.inl h2
        · exact Or.inr (by rwa [update_of_ne (rev_ne i)] at h2)
      have hb : ¬ c.At t.roles (roleOf i.rev) := fun hb => h2 (Or.inl hb)
      rw [if_neg h2, if_neg h2]
      simp only [if_neg hb, map_pure, mapAt_onlyAt_put]
      rfl
    · rw [if_neg h1, if_neg h1]; simp only [map_pure]
  | step2 j' i m =>
    simp only [touched, Option.some.injEq] at hx; subst hx
    generalize hs' : mapAt (onlyAt j' (·.hide c h)) st = st'
    have hg : st'.attempts[j']? = some (t.hide c h) := by rw [← hs', mapAt_onlyAt_get, hj]; rfl
    simp only [partiesI, hg, hj]
    subst hs'
    have e1 : (t.hide c h).roles = t.roles := rfl
    have e2 : (t.hide c h).message = t.message := rfl
    have e3 : (t.hide c h).seen = t.seen := rfl
    have e4 : (t.hide c h).stopped = t.stopped := rfl
    simp only [e1, e2, e3, e4]
    rcases hm : t.message i with _ | msg
    · simp only [map_pure]
    · simp only
      have hc : ¬ (¬ c.At t.roles (roleOf i) ∧ t.seen i = none ∧ t.stopped i = false ∧
          (c.At t.roles (roleOf i.rev) ∨ t.message i.rev = some msg)) := fun hc =>
        hu (settled_of hm hc.1 hc.2.2.2)
      rw [if_neg hc, if_neg hc]; simp only [map_pure]
  | step3 j' i m =>
    simp only [touched, Option.some.injEq] at hx; subst hx
    generalize hs' : mapAt (onlyAt j' (·.hide c h)) st = st'
    have hg : st'.attempts[j']? = some (t.hide c h) := by rw [← hs', mapAt_onlyAt_get, hj]; rfl
    simp only [partiesI, parties, hg, hj]
    subst hs'
    have e3 : (t.hide c h).seen = t.seen := rfl
    simp only [e3, hseen, map_pure]
  | step4 j' i m =>
    simp only [touched, Option.some.injEq] at hx; subst hx
    generalize hs' : mapAt (onlyAt j' (·.hide c h)) st = st'
    have hg : st'.attempts[j']? = some (t.hide c h) := by rw [← hs', mapAt_onlyAt_get, hj]; rfl
    simp only [partiesI, parties, hg, hj]
    subst hs'
    have e3 : (t.hide c h).seen = t.seen := rfl
    simp only [e3, hseen, map_pure]
  | step5 j' m =>
    simp only [touched, Option.some.injEq] at hx; subst hx
    generalize hs' : mapAt (onlyAt j' (·.hide c h)) st = st'
    have hg : st'.attempts[j']? = some (t.hide c h) := by rw [← hs', mapAt_onlyAt_get, hj]; rfl
    simp only [partiesI, parties, hg, hj]
    subst hs'
    have e3 : (t.hide c h).seen = t.seen := rfl
    simp only [e3, hseen, map_pure]
  | request r =>
    simp only [touched, Option.some.injEq] at hx; subst hx
    generalize hs' : mapAt (onlyAt r.attempt (·.hide c h)) st = st'
    have hg : st'.attempts[r.attempt]? = some (t.hide c h) := by rw [← hs', mapAt_onlyAt_get, hj]; rfl
    simp only [partiesI, hg, hj]
    subst hs'
    have e1 : (t.hide c h).roles = t.roles := rfl
    have e2 : (t.hide c h).message = t.message := rfl
    simp only [e1, e2]
    have hc : ¬ (c.At t.roles (roleOf r.signer) ∧ t.message r.signer.rev ≠ none) := fun hc => by
      obtain ⟨msg, hm⟩ := Option.ne_none_iff_exists'.1 hc.2
      exact hu (settled_of hm (honest_rev hc.1) (Or.inl (by rw [rev_rev]; exact hc.1)))
    rw [if_neg hc, if_neg hc]; simp only [map_pure]

section RekeyFacts
variable {c : Corruption} {t : AttemptRec M} {κ : M.F × M.F}
@[simp] theorem rekey_roles : (t.rekey c κ).roles = t.roles := rfl
@[simp] theorem rekey_own : (t.rekey c κ).own = t.own := rfl
@[simp] theorem rekey_message : (t.rekey c κ).message = t.message := rfl
@[simp] theorem rekey_seen : (t.rekey c κ).seen = t.seen := rfl
@[simp] theorem rekey_stopped : (t.rekey c κ).stopped = t.stopped := rfl
@[simp] theorem rekey_tag : (t.rekey c κ).tag = t.tag := rfl
@[simp] theorem rekey_maskedW1 : (t.rekey c κ).maskedW1 = t.maskedW1 := rfl
@[simp] theorem rekey_trueOffsets : (t.rekey c κ).trueOffsets = t.trueOffsets := rfl
@[simp] theorem rekey_topHeard : (t.rekey c κ).topHeard = t.topHeard := rfl
@[simp] theorem rekey_band : (t.rekey c κ).band = t.band := rfl
@[simp] theorem rekey_fineHeard : (t.rekey c κ).fineHeard = t.fineHeard := rfl
@[simp] theorem rekey_verdict : (t.rekey c κ).verdict = t.verdict := rfl
@[simp] theorem rekey_g : (t.rekey c κ).g = t.g := rfl
@[simp] theorem rekey_X : (t.rekey c κ).X = t.X := rfl
@[simp] theorem rekey_u : (t.rekey c κ).u = t.u := rfl
@[simp] theorem partAt_rekey (A : Mat) (piece : Party → ModPair) : partAt A piece (t.rekey c κ) = partAt A piece t := rfl
@[simp] theorem sentAt_rekey (A : Mat) (piece : Party → ModPair) : sentAt A piece (t.rekey c κ) = sentAt A piece t := rfl
@[simp] theorem sharedAt_rekey (A : Mat) (tv : Vec 6 Fq) (piece : Party → ModPair) :
    sharedAt A tv piece (t.rekey c κ) = sharedAt A tv piece t := rfl
@[simp] theorem assemble_rekey (A : Mat) (tv : Vec 6 Fq) : assemble A tv (t.rekey c κ) = assemble A tv t := rfl
@[simp] theorem stop_rekey (i : Signer) : (t.rekey c κ).stop i = (t.stop i).rekey c κ := rfl

/-- A key that keeps the tag on `P*`'s opening. -/
def KeepsTag (c : Corruption) (t : AttemptRec M) (κ : M.F × M.F) : Prop :=
  ∀ k, roleOf k = c.role t.roles → M.tag κ (t.own k) = M.tag (t.key k) (t.own k)

theorem rekey_check (h : KeepsTag c t κ) (k : Signer) (v : (Eta × Omega) × M.F) :
    (v.2 = M.tag ((t.rekey c κ).key k) v.1 ∧ v.1 = t.own k) ↔ (v.2 = M.tag (t.key k) v.1 ∧ v.1 = t.own k) := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, h2⟩
    rw [h1, h2]
    show M.tag (if roleOf k = c.role t.roles then κ else t.key k) (t.own k) = _
    split
    · rename_i hk; exact h k hk
    · rfl
  · rintro ⟨h1, h2⟩
    refine ⟨?_, h2⟩
    rw [h1, h2]
    show _ = M.tag (if roleOf k = c.role t.roles then κ else t.key k) (t.own k)
    split
    · rename_i hk; exact (h k hk).symm
    · rfl
end RekeyFacts
end Hide

theorem map_ite' {Q α β : Type} {R : Q → Type} (f : α → β) (c : Prop) [Decidable c] (p q : Prog Q R α) :
    f <$> (if c then p else q) = if c then f <$> p else f <$> q := by
  split <;> rfl

section Rekey
variable (W : World) (c : Corruption) (a : Rho × Mat) (s : Pair) (piece : Party → ModPair)

set_option linter.unusedSimpArgs false in
set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
/-- **No step reads the key of `P*`'s signer but through the tag on `P*`'s opening.** -/
theorem partiesI_rekey (x : Ask M) (st : State M) (j : ℕ) (t : AttemptRec M) (hj : st.attempts[j]? = some t)
    (hx : touched x st = some j) (κ : M.F × M.F) (hκ : KeepsTag c t κ) :
    partiesI W c a s piece (.inr x) (mapAt (onlyAt j (·.rekey c κ)) st) =
      (fun r => (r.1, mapAt (onlyAt j (·.rekey c κ)) r.2)) <$> partiesI W c a s piece (.inr x) st := by
  have hlt : j < st.attempts.length := (List.getElem?_eq_some_iff.1 hj).1
  cases x with
  | offsets y => simp [touched] at hx
  | prepare roles X u own keys tags =>
    simp only [touched, Option.some.injEq] at hx; omega
  | step1 j' i msg =>
    simp only [touched, Option.some.injEq] at hx; subst hx
    generalize hs' : mapAt (onlyAt j' (·.rekey c κ)) st = st'
    have hg : st'.attempts[j']? = some (t.rekey c κ) := by rw [← hs', mapAt_onlyAt_get, hj]; rfl
    simp only [partiesI, hg, hj]
    subst hs'
    by_cases h1 : ¬ c.At t.roles (roleOf i) ∧ t.message i = none
    · have hA := h1.1
      have hB := h1.2
      simp only [hA, hB, not_false_eq_true, true_and, if_true]
      by_cases h2 : c.At t.roles (roleOf i.rev) ∨ update t.message i (some msg) i.rev = some msg
      · simp only [h2, if_true]
        simp only [map_bind, map_pure, mapAt_table, mapAt_log]
        congr 1; funext ⟨ζ, T⟩
        simp only [map_bind, map_pure, mapAt_mk, onlyAt_self]
        try rfl
      · simp only [h2, if_false]
        simp only [map_pure, mapAt_onlyAt_put]
        try rfl
    · simp only [h1, if_false, map_pure]
  | step2 j' i m =>
    simp only [touched, Option.some.injEq] at hx; subst hx
    generalize hs' : mapAt (onlyAt j' (·.rekey c κ)) st = st'
    have hg : st'.attempts[j']? = some (t.rekey c κ) := by rw [← hs', mapAt_onlyAt_get, hj]; rfl
    simp only [partiesI, hg, hj]
    subst hs'
    simp only [rekey_roles, rekey_message, rekey_seen, rekey_stopped, rekey_own, rekey_tag, rekey_maskedW1,
      rekey_trueOffsets, sentAt_rekey, stop_rekey, rekey_check hκ]
    rcases hm : t.message i with _ | msg
    · simp only [map_pure]
    simp only
    by_cases hc : ¬ c.At t.roles (roleOf i) ∧ t.seen i = none ∧ t.stopped i = false ∧
        (c.At t.roles (roleOf i.rev) ∨ t.message i.rev = some msg)
    · simp only [hc, not_false_eq_true, and_true, true_and, if_true]
      by_cases hb : c.At t.roles (roleOf i.rev)
      · simp only [hb, if_true]
        by_cases hk : m.2 = M.tag (t.key i.rev) m.1 ∧ m.1 = t.own i.rev
        · simp only [hk, and_self, if_true, map_bind, map_pure, mapAt_onlyAt_put]; try rfl
        · simp only [hk, if_false, map_pure, mapAt_onlyAt_put]
      · simp only [hb, if_false]
        by_cases hk : t.tag i.rev = M.tag (t.key i.rev) (t.own i.rev)
        · simp only [hk, and_self, if_true, map_bind, map_pure, mapAt_onlyAt_put]; try rfl
        · simp only [hk, false_and, if_false, map_pure, mapAt_onlyAt_put]
    · simp only [hc, if_false, map_pure]
  | step3 j' i m =>
    simp only [touched, Option.some.injEq] at hx; subst hx
    generalize hs' : mapAt (onlyAt j' (·.rekey c κ)) st = st'
    have hg : st'.attempts[j']? = some (t.rekey c κ) := by rw [← hs', mapAt_onlyAt_get, hj]; rfl
    simp only [partiesI, parties, hg, hj]
    subst hs'
    simp only [rekey_roles, rekey_message, rekey_seen, rekey_stopped, rekey_own, rekey_tag, rekey_maskedW1,
      rekey_trueOffsets, rekey_topHeard, rekey_band, rekey_fineHeard, rekey_verdict, rekey_g, rekey_X, rekey_u,
      partAt_rekey, sentAt_rekey, sharedAt_rekey, assemble_rekey]
    clear hg
    split
    all_goals ((try split_ifs) <;> first
      | rfl
      | (simp only [map_ite', map_pure, map_bind, mapAt_onlyAt_put]; rfl)
      | (simp only [*, not_false_eq_true, not_true_eq_false, and_true, true_and, and_false, false_and, if_true,
          if_false, map_ite', map_pure, map_bind, mapAt_onlyAt_put]; done)
      | (simp only [*, not_false_eq_true, not_true_eq_false, and_true, true_and, and_false, false_and, if_true,
          if_false, map_ite', map_pure, map_bind, mapAt_onlyAt_put]; rfl))
  | step4 j' i m =>
    simp only [touched, Option.some.injEq] at hx; subst hx
    generalize hs' : mapAt (onlyAt j' (·.rekey c κ)) st = st'
    have hg : st'.attempts[j']? = some (t.rekey c κ) := by rw [← hs', mapAt_onlyAt_get, hj]; rfl
    simp only [partiesI, parties, hg, hj]
    subst hs'
    simp only [rekey_roles, rekey_message, rekey_seen, rekey_stopped, rekey_own, rekey_tag, rekey_maskedW1,
      rekey_trueOffsets, rekey_topHeard, rekey_band, rekey_fineHeard, rekey_verdict, rekey_g, rekey_X, rekey_u,
      partAt_rekey, sentAt_rekey, sharedAt_rekey, assemble_rekey]
    clear hg
    split
    all_goals ((try split_ifs) <;> first
      | rfl
      | (simp only [map_ite', map_pure, map_bind, mapAt_onlyAt_put]; rfl)
      | (simp only [*, not_false_eq_true, not_true_eq_false, and_true, true_and, and_false, false_and, if_true,
          if_false, map_ite', map_pure, map_bind, mapAt_onlyAt_put]; done)
      | (simp only [*, not_false_eq_true, not_true_eq_false, and_true, true_and, and_false, false_and, if_true,
          if_false, map_ite', map_pure, map_bind, mapAt_onlyAt_put]; rfl))
  | step5 j' m =>
    simp only [touched, Option.some.injEq] at hx; subst hx
    generalize hs' : mapAt (onlyAt j' (·.rekey c κ)) st = st'
    have hg : st'.attempts[j']? = some (t.rekey c κ) := by rw [← hs', mapAt_onlyAt_get, hj]; rfl
    simp only [partiesI, parties, hg, hj]
    subst hs'
    simp only [rekey_roles, rekey_message, rekey_seen, rekey_stopped, rekey_own, rekey_tag, rekey_maskedW1,
      rekey_trueOffsets, rekey_topHeard, rekey_band, rekey_fineHeard, rekey_verdict, rekey_g, rekey_X, rekey_u,
      partAt_rekey, sentAt_rekey, sharedAt_rekey, assemble_rekey]
    clear hg
    split
    all_goals ((try split_ifs) <;> first
      | rfl
      | (simp only [map_ite', map_pure, map_bind, mapAt_onlyAt_put]; rfl)
      | (simp only [*, not_false_eq_true, not_true_eq_false, and_true, true_and, and_false, false_and, if_true,
          if_false, map_ite', map_pure, map_bind, mapAt_onlyAt_put]; done)
      | (simp only [*, not_false_eq_true, not_true_eq_false, and_true, true_and, and_false, false_and, if_true,
          if_false, map_ite', map_pure, map_bind, mapAt_onlyAt_put]; rfl))
  | request r =>
    simp only [touched, Option.some.injEq] at hx; subst hx
    generalize hs' : mapAt (onlyAt r.attempt (·.rekey c κ)) st = st'
    have hg : st'.attempts[r.attempt]? = some (t.rekey c κ) := by rw [← hs', mapAt_onlyAt_get, hj]; rfl
    simp only [partiesI, hg, hj]
    subst hs'
    have e : dealer W c a s piece (t.rekey c κ) r = dealer W c a s piece t r := rfl
    simp only [e, map_ite', map_pure, map_bind]
end Rekey
end Nunatak.Band.Protocol
