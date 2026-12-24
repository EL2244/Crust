import Nunatak.Proof.Protocol.Hosts
/-! # Facts about the steps of the parties

Every step keeps the keys and the batch record of each prepared attempt, so a recorded value that passes its check keeps
passing. -/
noncomputable section
namespace Nunatak.Protocol
variable [EarlyRule]
set_option linter.unusedSectionVars false
open Classical Finset Function Common
open LowerBounds.Exact (law)

section Leaves
variable {Q : Type} {R : Q → Type} {α β : Type}
theorem leaves_bind {P : β → Prop} (p : Prog Q R α) {f : α → Prog Q R β} (h : ∀ a, Leaves P (f a)) :
    Leaves P (p >>= f) := by
  induction p with
  | ret a => exact h a
  | draw q k ih => exact fun b => ih b
  | ask x k ih => exact fun v => ih v
theorem leaves_pure {P : α → Prop} {a : α} (h : P a) : Leaves P (pure a : Prog Q R α) := h
theorem leaves_map {P : β → Prop} (p : Prog Q R α) {f : α → β} (h : ∀ a, P (f a)) : Leaves P (f <$> p) :=
  leaves_bind p fun a => leaves_pure (h a)
theorem leaves_mono {P P' : α → Prop} {p : Prog Q R α} (hp : Leaves P p) (h : ∀ a, P a → P' a) : Leaves P' p := by
  induction p with
  | ret a => exact h a hp
  | draw q k ih => exact fun b => ih b (hp b)
  | ask x k ih => exact fun v => ih v (hp v)
theorem leaves_law {P : α → Prop} {p : LowerBounds.Exact.Plain α} (hp : Leaves P p) : ∀ a ∈ (law p).support, P a := by
  intro a ha
  rw [LowerBounds.Exact.law_eq, PMF.mem_support_map_iff] at ha
  obtain ⟨r, hr, rfl⟩ := ha
  exact lawWith_leaves hp () r hr
end Leaves

variable {M : EtaMac}

/-- Every attempt of `st` is in `st'` with the same keys and batch record. -/
def Kept (st st' : State M) : Prop :=
  ∀ (j : ℕ) (t : AttemptRec M), st.attempts[j]? = some t → ∃ t', st'.attempts[j]? = some t' ∧ t'.key = t.key ∧ t'.batch = t.batch

theorem Kept.refl (st : State M) : Kept st st := by unfold Kept; exact fun _ t h => ⟨t, h, rfl, rfl⟩
theorem Kept.trans {st st' st'' : State M} (h : Kept st st') (h' : Kept st' st'') : Kept st st'' := by
  unfold Kept at *
  intro j t e
  obtain ⟨t', e', k', b'⟩ := h j t e
  obtain ⟨t'', e'', k'', b''⟩ := h' j t' e'
  exact ⟨t'', e'', k''.trans k', b''.trans b'⟩

theorem find_attempt {st : State M} {j : ℕ} {t : AttemptRec M} {n : NonceRec} (h : st.find j = some (t, n)) :
    st.attempts[j]? = some t := by
  unfold State.find at h
  cases e : st.attempts[j]? with
  | none => simp [e] at h
  | some t0 =>
    simp only [e, Option.bind_some, Option.map_eq_some_iff] at h
    obtain ⟨n0, -, h⟩ := h
    cases h; rfl

theorem kept_put {st : State M} {j : ℕ} {t : AttemptRec M} {n : NonceRec} (h : st.find j = some (t, n))
    {t' : AttemptRec M} (n' : NonceRec) (more : Log) (hk : t'.key = t.key) (hb : t'.batch = t.batch) :
    Kept st (st.put j t' n' more) := by
  unfold Kept
  intro i u e
  have hj := find_attempt h
  have hlt : j < st.attempts.length := (List.getElem?_eq_some_iff.1 hj).1
  simp only [State.put]
  by_cases hij : i = j
  · subst hij
    rw [hj] at e; cases e
    exact ⟨t', List.getElem?_set_self hlt, hk, hb⟩
  · exact ⟨u, by rw [List.getElem?_set_ne (Ne.symm hij)]; exact e, rfl, rfl⟩

theorem kept_with_attempts {st : State M} (more : List (AttemptRec M)) (b : List BatchRec)
    (nn : List NonceRec) (g : Log) : Kept st ⟨b, nn, st.attempts ++ more, g⟩ := by
  unfold Kept
  intro i u e
  exact ⟨u, by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 e).1]; exact e, rfl, rfl⟩

theorem Kept.endSession_right {st st' : State M} (h : Kept st st') (p : Party) : Kept st (st'.endSession p) := h

theorem Kept.abort_right {st st' : State M} (h : Kept st st') (c : Corruption) (roles : Roles) (i : Signer) :
    Kept st (st'.abort c roles i) := by
  unfold State.abort; split
  · exact h
  · exact h.endSession_right _

theorem Rec.Passes.kept {st st' : State M} (h : Kept st st') {r : Rec M} (hr : r.Passes st) : r.Passes st' := by
  unfold Kept at h
  cases r with
  | eta j i e τ =>
    obtain ⟨t, ht, e1⟩ := hr
    obtain ⟨t', ht', k', -⟩ := h j t ht
    exact ⟨t', ht', by rw [k']; exact e1⟩
  | vec j i ch v τ =>
    obtain ⟨t, ht, e1⟩ := hr
    obtain ⟨t', ht', k', b'⟩ := h j t ht
    exact ⟨t', ht', by rw [e1]; simp only [expectedTag, k', b']⟩

section Steps
variable (W : World) (c : Corruption) (a : Rho × Mat) (s : Pair) (piece : Party → ModPair)

set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
attribute [local irreducible] State.abort State.endSession in
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4000 in
theorem parties_kept_batch (st : State M) (roles : _) (keys : _) (tags : _) :
    Leaves (fun r => Kept st r.2) (parties W c a s piece (.inr (.batch roles keys tags)) st) := by
  simp only [parties]
  repeat' (first
      | split
      | refine leaves_bind _ fun _ => ?_
      | refine leaves_map _ fun _ => ?_
      | exact leaves_pure (Kept.refl _)
      | exact leaves_pure (kept_put (by assumption) _ _ (by rfl) (by rfl))
      | exact leaves_pure (kept_with_attempts _ _ _ _)
      | exact Kept.refl _
      | exact kept_put (by assumption) _ _ (by rfl) (by rfl)
      | exact leaves_pure (Kept.abort_right (Kept.refl _) _ _ _)
      | exact leaves_pure (Kept.abort_right (kept_put (by assumption) _ _ (by rfl) (by rfl)) _ _ _)
      | exact leaves_pure (Kept.endSession_right (Kept.refl _) _))

set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
attribute [local irreducible] State.abort State.endSession in
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4000 in
theorem parties_kept_nonce (st : State M) (b : _) (X : _) :
    Leaves (fun r => Kept st r.2) (parties W c a s piece (.inr (.nonce b X)) st) := by
  simp only [parties]
  repeat' (first
      | split
      | refine leaves_bind _ fun _ => ?_
      | refine leaves_map _ fun _ => ?_
      | exact leaves_pure (Kept.refl _)
      | exact leaves_pure (kept_put (by assumption) _ _ (by rfl) (by rfl))
      | exact leaves_pure (kept_with_attempts _ _ _ _)
      | exact Kept.refl _
      | exact kept_put (by assumption) _ _ (by rfl) (by rfl)
      | exact leaves_pure (Kept.abort_right (Kept.refl _) _ _ _)
      | exact leaves_pure (Kept.abort_right (kept_put (by assumption) _ _ (by rfl) (by rfl)) _ _ _)
      | exact leaves_pure (Kept.endSession_right (Kept.refl _) _))

set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
attribute [local irreducible] State.abort State.endSession in
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4000 in
theorem parties_kept_prepare (st : State M) (b : _) (k : _) (P : _) (eta : _) (keys : _) (tags : _) :
    Leaves (fun r => Kept st r.2) (parties W c a s piece (.inr (.prepare b k P eta keys tags)) st) := by
  simp only [parties]
  repeat' (first
      | split
      | refine leaves_bind _ fun _ => ?_
      | refine leaves_map _ fun _ => ?_
      | exact leaves_pure (Kept.refl _)
      | exact leaves_pure (kept_put (by assumption) _ _ (by rfl) (by rfl))
      | exact leaves_pure (kept_with_attempts _ _ _ _)
      | exact Kept.refl _
      | exact kept_put (by assumption) _ _ (by rfl) (by rfl)
      | exact leaves_pure (Kept.abort_right (Kept.refl _) _ _ _)
      | exact leaves_pure (Kept.abort_right (kept_put (by assumption) _ _ (by rfl) (by rfl)) _ _ _)
      | exact leaves_pure (Kept.endSession_right (Kept.refl _) _))

set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
attribute [local irreducible] State.abort State.endSession in
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4000 in
theorem parties_kept_step1 (st : State M) (j : _) (msg : _) :
    Leaves (fun r => Kept st r.2) (parties W c a s piece (.inr (.step1 j msg)) st) := by
  simp only [parties]
  repeat' (first
      | split
      | refine leaves_bind _ fun _ => ?_
      | refine leaves_map _ fun _ => ?_
      | exact leaves_pure (Kept.refl _)
      | exact leaves_pure (kept_put (by assumption) _ _ (by rfl) (by rfl))
      | exact leaves_pure (kept_with_attempts _ _ _ _)
      | exact Kept.refl _
      | exact kept_put (by assumption) _ _ (by rfl) (by rfl)
      | exact leaves_pure (Kept.abort_right (Kept.refl _) _ _ _)
      | exact leaves_pure (Kept.abort_right (kept_put (by assumption) _ _ (by rfl) (by rfl)) _ _ _)
      | exact leaves_pure (Kept.endSession_right (Kept.refl _) _))

set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
attribute [local irreducible] State.abort State.endSession in
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4000 in
theorem parties_kept_step2 (st : State M) (j : _) (msg : _) (m : _) :
    Leaves (fun r => Kept st r.2) (parties W c a s piece (.inr (.step2 j msg m)) st) := by
  simp only [parties]
  repeat' (first
      | split
      | refine leaves_bind _ fun _ => ?_
      | refine leaves_map _ fun _ => ?_
      | exact leaves_pure (Kept.refl _)
      | exact leaves_pure (kept_put (by assumption) _ _ (by rfl) (by rfl))
      | exact leaves_pure (kept_with_attempts _ _ _ _)
      | exact Kept.refl _
      | exact kept_put (by assumption) _ _ (by rfl) (by rfl)
      | exact leaves_pure (Kept.abort_right (Kept.refl _) _ _ _)
      | exact leaves_pure (Kept.abort_right (kept_put (by assumption) _ _ (by rfl) (by rfl)) _ _ _)
      | exact leaves_pure (Kept.endSession_right (Kept.refl _) _))

set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
attribute [local irreducible] State.abort State.endSession in
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4000 in
theorem parties_kept_step3 (st : State M) (j : _) (m : _) :
    Leaves (fun r => Kept st r.2) (parties W c a s piece (.inr (.step3 j m)) st) := by
  simp only [parties]
  repeat' (first
      | split
      | refine leaves_bind _ fun _ => ?_
      | refine leaves_map _ fun _ => ?_
      | exact leaves_pure (Kept.refl _)
      | exact leaves_pure (kept_put (by assumption) _ _ (by rfl) (by rfl))
      | exact leaves_pure (kept_with_attempts _ _ _ _)
      | exact Kept.refl _
      | exact kept_put (by assumption) _ _ (by rfl) (by rfl)
      | exact leaves_pure (Kept.abort_right (Kept.refl _) _ _ _)
      | exact leaves_pure (Kept.abort_right (kept_put (by assumption) _ _ (by rfl) (by rfl)) _ _ _)
      | exact leaves_pure (Kept.endSession_right (Kept.refl _) _))

set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
attribute [local irreducible] State.abort State.endSession in
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4000 in
theorem parties_kept_step4 (st : State M) (j : _) (m : _) :
    Leaves (fun r => Kept st r.2) (parties W c a s piece (.inr (.step4 j m)) st) := by
  simp only [parties]
  repeat' (first
      | split
      | refine leaves_bind _ fun _ => ?_
      | refine leaves_map _ fun _ => ?_
      | exact leaves_pure (Kept.refl _)
      | exact leaves_pure (kept_put (by assumption) _ _ (by rfl) (by rfl))
      | exact leaves_pure (kept_with_attempts _ _ _ _)
      | exact Kept.refl _
      | exact kept_put (by assumption) _ _ (by rfl) (by rfl)
      | exact leaves_pure (Kept.abort_right (Kept.refl _) _ _ _)
      | exact leaves_pure (Kept.abort_right (kept_put (by assumption) _ _ (by rfl) (by rfl)) _ _ _)
      | exact leaves_pure (Kept.endSession_right (Kept.refl _) _))

set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
attribute [local irreducible] State.abort State.endSession in
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4000 in
theorem parties_kept_step5 (st : State M) (j : _) (m : _) :
    Leaves (fun r => Kept st r.2) (parties W c a s piece (.inr (.step5 j m)) st) := by
  simp only [parties]
  repeat' (first
      | split
      | refine leaves_bind _ fun _ => ?_
      | refine leaves_map _ fun _ => ?_
      | exact leaves_pure (Kept.refl _)
      | exact leaves_pure (kept_put (by assumption) _ _ (by rfl) (by rfl))
      | exact leaves_pure (Kept.abort_right (Kept.refl _) _ _ _))

set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
attribute [local irreducible] State.abort State.endSession in
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4000 in
theorem parties_kept_close (st : State M) (j : _) :
    Leaves (fun r => Kept st r.2) (parties W c a s piece (.inr (.close j)) st) := by
  simp only [parties]
  repeat' (first
      | split
      | refine leaves_bind _ fun _ => ?_
      | refine leaves_map _ fun _ => ?_
      | exact leaves_pure (Kept.refl _)
      | exact leaves_pure (kept_put (by assumption) _ _ (by rfl) (by rfl))
      | exact leaves_pure (kept_with_attempts _ _ _ _)
      | exact Kept.refl _
      | exact kept_put (by assumption) _ _ (by rfl) (by rfl)
      | exact leaves_pure (Kept.abort_right (Kept.refl _) _ _ _)
      | exact leaves_pure (Kept.abort_right (kept_put (by assumption) _ _ (by rfl) (by rfl)) _ _ _)
      | exact leaves_pure (Kept.endSession_right (Kept.refl _) _))

set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
attribute [local irreducible] State.abort State.endSession in
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4000 in
theorem parties_kept_skip (st : State M) (j : _) (m : _) :
    Leaves (fun r => Kept st r.2) (parties W c a s piece (.inr (.skip j m)) st) := by
  simp only [parties]
  repeat' (first
      | split
      | refine leaves_bind _ fun _ => ?_
      | refine leaves_map _ fun _ => ?_
      | exact leaves_pure (Kept.refl _)
      | exact leaves_pure (kept_put (by assumption) _ _ (by rfl) (by rfl))
      | exact leaves_pure (kept_with_attempts _ _ _ _)
      | exact Kept.refl _
      | exact kept_put (by assumption) _ _ (by rfl) (by rfl)
      | exact leaves_pure (Kept.abort_right (Kept.refl _) _ _ _)
      | exact leaves_pure (Kept.abort_right (kept_put (by assumption) _ _ (by rfl) (by rfl)) _ _ _)
      | exact leaves_pure (Kept.endSession_right (Kept.refl _) _))

set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
attribute [local irreducible] State.abort State.endSession in
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4000 in
theorem parties_kept_abandon (st : State M) (p : _) :
    Leaves (fun r => Kept st r.2) (parties W c a s piece (.inr (.abandon p)) st) := by
  simp only [parties]
  repeat' (first
      | split
      | refine leaves_bind _ fun _ => ?_
      | refine leaves_map _ fun _ => ?_
      | exact leaves_pure (Kept.refl _)
      | exact leaves_pure (kept_put (by assumption) _ _ (by rfl) (by rfl))
      | exact leaves_pure (kept_with_attempts _ _ _ _)
      | exact Kept.refl _
      | exact kept_put (by assumption) _ _ (by rfl) (by rfl)
      | exact leaves_pure (Kept.abort_right (Kept.refl _) _ _ _)
      | exact leaves_pure (Kept.abort_right (kept_put (by assumption) _ _ (by rfl) (by rfl)) _ _ _)
      | exact leaves_pure (Kept.endSession_right (Kept.refl _) _))

/-- Each step of the parties keeps every prepared attempt with its keys and batch record. -/
theorem parties_kept (x : W.Q ⊕ Ask M) (st : State M) :
    Leaves (fun r => Kept st r.2) (parties W c a s piece x st) := by
  rcases x with y | x
  · exact leaves_map _ fun _ => Kept.refl _
  cases x
  case batch roles keys tags => exact parties_kept_batch W c a s piece st roles keys tags
  case nonce b X => exact parties_kept_nonce W c a s piece st b X
  case prepare b k P eta keys tags => exact parties_kept_prepare W c a s piece st b k P eta keys tags
  case step1 j msg => exact parties_kept_step1 W c a s piece st j msg
  case step2 j msg m => exact parties_kept_step2 W c a s piece st j msg m
  case step3 j m => exact parties_kept_step3 W c a s piece st j m
  case step4 j m => exact parties_kept_step4 W c a s piece st j m
  case step5 j m => exact parties_kept_step5 W c a s piece st j m
  case close j => exact parties_kept_close W c a s piece st j
  case skip j m => exact parties_kept_skip W c a s piece st j m
  case abandon p => exact parties_kept_abandon W c a s piece st p

theorem refuse_kept {x : Ask M} {st : State M} {r : Ask.Reply x × State M} (h : refuse x st = some r) : Kept st r.2 := by
  cases x <;> simp only [refuse, Option.map_eq_some_iff, reduceCtorEq] at h
  case step2 j msg m =>
    obtain ⟨⟨t, n⟩, hf, rfl⟩ := h
    exact Kept.endSession_right (kept_put (t' := { t with message := update t.message 1 (some msg) }) hf _ _ rfl rfl) _
  all_goals (obtain ⟨⟨t, n⟩, hf, rfl⟩ := h; exact Kept.endSession_right (Kept.refl _) _)

/-- Each step of the ideal parties keeps every prepared attempt with its keys and batch record. -/
theorem partiesI_kept (x : W.Q ⊕ Ask M) (st : State M) :
    Leaves (fun r => Kept st r.2) (partiesI W c a s piece x st) := by
  rcases x with y | x
  · exact parties_kept W c a s piece _ st
  simp only [partiesI]
  split
  · exact leaves_pure (refuse_kept (by assumption))
  · exact parties_kept W c a s piece _ st

theorem Corruption.not_at_two {c : Corruption} {roles : Roles} {i j : Role} (h : c.At roles i) (h' : c.At roles j) :
    i = j := h.2.symm.trans h'.2

/-- On a false value whose tag fails, the real parties do what the ideal ones do. -/
theorem parties_refuse {x : Ask M} {st : State M} {rec : Rec M} {r0 : Ask.Reply x × State M}
    (h1 : falseRec c a.2 piece x st = some rec) (h2 : ¬ rec.Passes st) (h3 : refuse x st = some r0) :
    parties W c a s piece (.inr x) st = pure r0 := by
  cases x
  case step2 j msg m =>
    simp only [falseRec] at h1
    cases hf : st.find j with
    | none => simp [hf] at h1
    | some tn =>
      obtain ⟨t, n⟩ := tn
      simp only [hf] at h1
      split_ifs at h1 with hc
      cases h1
      simp only [refuse, hf, Option.map_some, Option.some.injEq] at h3
      subst h3
      obtain ⟨hc1, hm, hs, -⟩ := hc
      have hc2 : ¬ c.At n.roles 2 := fun e => absurd (Corruption.not_at_two hc1 e) (by decide)
      have hpass : ¬ m.2 = M.tag (t.key 0).2.2 m.1 := fun e => h2 ⟨t, find_attempt hf, e⟩
      simp [parties, hf, received, State.abort, hc1, hc2, hm, hs, hpass]
  case step3 j m =>
    simp only [falseRec] at h1
    cases hf : st.find j with
    | none => simp [hf] at h1
    | some tn =>
      obtain ⟨t, n⟩ := tn
      simp only [hf] at h1
      split_ifs at h1 with hc
      cases h1
      simp only [refuse, hf, Option.map_some, Option.some.injEq] at h3
      subst h3
      obtain ⟨hc2, hm, hl, hs, -⟩ := hc
      obtain ⟨msg, hmsg⟩ := Option.ne_none_iff_exists'.1 hm
      have hc1 : ¬ c.At n.roles 1 := fun e => absurd (Corruption.not_at_two hc2 e) (by decide)
      have hpass : ¬ m.2.1 = M.tag (t.key 1).2.2 m.1 := fun e => h2 ⟨t, find_attempt hf, e⟩
      simp [parties, hf, received, State.abort, hc1, hc2, hmsg, hl, hs, hpass]
  case step4 j m =>
    simp only [falseRec] at h1
    cases hf : st.find j with
    | none => simp [hf] at h1
    | some tn =>
      obtain ⟨t, n⟩ := tn
      simp only [hf] at h1
      cases hm : t.message 1 with
      | none => simp [hm] at h1
      | some msg =>
        cases hch : t.challenge 1 with
        | none => simp [hm, hch] at h1
        | some ch =>
          simp only [hm, hch] at h1
          split_ifs at h1 with hc
          cases h1
          simp only [refuse, hf, Option.map_some, Option.some.injEq] at h3
          subst h3
          obtain ⟨hc1, hl, hs, -⟩ := hc
          have hc2 : ¬ c.At n.roles 2 := fun e => absurd (Corruption.not_at_two hc1 e) (by decide)
          have hpass : ¬ m.2 = expectedTag t ch.2.2 0 m.1 := fun e => h2 ⟨t, find_attempt hf, e⟩
          simp [parties, hf, received, State.abort, hc1, hc2, hm, hch, hl, hs, hpass]
  case step5 j m =>
    simp only [falseRec] at h1
    cases hf : st.find j with
    | none => simp [hf] at h1
    | some tn =>
      obtain ⟨t, n⟩ := tn
      simp only [hf] at h1
      rcases m with _ | ⟨lo, psi, tag, u, mask⟩
      · simp at h1
      cases hm : t.message 0 with
      | none => simp [hm] at h1
      | some msg =>
        cases hch : t.challenge 0 with
        | none => simp [hm, hch] at h1
        | some ch =>
          cases hh : t.topHeard with
          | none => simp [hm, hch, hh] at h1
          | some hi =>
            simp only [hm, hch, hh] at h1
            split_ifs at h1 with hc
            cases h1
            simp only [refuse, hf, Option.map_some, Option.some.injEq] at h3
            subst h3
            obtain ⟨hc2, hl, hs, -⟩ := hc
            have hc1 : ¬ c.At n.roles 1 := fun e => absurd (Corruption.not_at_two hc2 e) (by decide)
            have hpass : ¬ tag = expectedTag t ch.2.2 1 (psi, joinBits hi lo) := fun e => h2 ⟨t, find_attempt hf, e⟩
            simp [parties, hf, received, State.abort, hc1, hc2, hm, hch, hh, hl, hs, hpass]
  all_goals simp [falseRec] at h1
end Steps
end Nunatak.Protocol
