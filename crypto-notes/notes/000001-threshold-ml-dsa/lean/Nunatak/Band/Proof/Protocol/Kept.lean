import Nunatak.Band.Proof.Protocol.Defs
/-! # Every step keeps the keys and openings of each prepared attempt

So a recorded false opening that passes its check keeps passing, and the point of `G` of an attempt never moves. -/
noncomputable section
namespace Nunatak.Band.Protocol
open Classical Finset Function Common
open Nunatak.Protocol (Party Roles Signer lackedBy roleOf pieceOf Corruption ModPair keyPieceAt Eta macKeys
  Challenge complete)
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
theorem leaves_of_forall {P : α → Prop} (p : Prog Q R α) (h : ∀ a, P a) : Leaves P p := by
  induction p with
  | ret a => exact h a
  | draw q k ih => exact fun b => ih b
  | ask x k ih => exact fun v => ih v
theorem leaves_law {P : α → Prop} {p : LowerBounds.Exact.Plain α} (hp : Leaves P p) : ∀ a ∈ (law p).support, P a := by
  intro a ha
  rw [LowerBounds.Exact.law_eq, PMF.mem_support_map_iff] at ha
  obtain ⟨r, hr, rfl⟩ := ha
  exact lawWith_leaves hp () r hr
end Leaves

variable {M : Mac}

/-- Every attempt of `st` is in `st'` with the same roles, openings and keys. -/
def Kept (st st' : State M) : Prop :=
  ∀ (j : ℕ) (t : AttemptRec M), st.attempts[j]? = some t →
    ∃ t', st'.attempts[j]? = some t' ∧ t'.key = t.key ∧ t'.own = t.own ∧ t'.roles = t.roles

theorem Kept.refl (st : State M) : Kept st st := fun _ t h => ⟨t, h, rfl, rfl, rfl⟩
theorem Kept.trans {st st' st'' : State M} (h : Kept st st') (h' : Kept st' st'') : Kept st st'' := by
  intro j t e
  obtain ⟨t', e', k', o', r'⟩ := h j t e
  obtain ⟨t'', e'', k'', o'', r''⟩ := h' j t' e'
  exact ⟨t'', e'', k''.trans k', o''.trans o', r''.trans r'⟩

theorem kept_set {l : List (AttemptRec M)} {j : ℕ} {t t' : AttemptRec M} (h : l[j]? = some t) (hk : t'.key = t.key)
    (ho : t'.own = t.own) (hr : t'.roles = t.roles) (T : Table) (T' : Table) (g g' : Log) :
    Kept ⟨T, l, g⟩ ⟨T', l.set j t', g'⟩ := by
  intro i u e
  have hlt : j < l.length := (List.getElem?_eq_some_iff.1 h).1
  by_cases hij : i = j
  · subst hij
    change l[i]? = some u at e
    rw [h] at e; cases e
    exact ⟨t', List.getElem?_set_self hlt, hk, ho, hr⟩
  · exact ⟨u, by rw [List.getElem?_set_ne (Ne.symm hij)]; exact e, rfl, rfl, rfl⟩

theorem kept_put {st : State M} {j : ℕ} {t t' : AttemptRec M} (h : st.attempts[j]? = some t) (hk : t'.key = t.key)
    (ho : t'.own = t.own) (hr : t'.roles = t.roles) : Kept st (st.put j t') :=
  kept_set h hk ho hr st.table st.table st.log st.log

theorem kept_of {st st' : State M} {j : ℕ} {t t' : AttemptRec M} (h : st.attempts[j]? = some t)
    (e : st'.attempts = st.attempts.set j t') (hk : t'.key = t.key) (ho : t'.own = t.own) (hr : t'.roles = t.roles) :
    Kept st st' := by
  intro i u ei
  have hlt : j < st.attempts.length := (List.getElem?_eq_some_iff.1 h).1
  rw [e]
  by_cases hij : i = j
  · subst hij
    rw [h] at ei; cases ei
    exact ⟨t', List.getElem?_set_self hlt, hk, ho, hr⟩
  · exact ⟨u, by rw [List.getElem?_set_ne (Ne.symm hij)]; exact ei, rfl, rfl, rfl⟩

theorem kept_table (st : State M) (T : Table) : Kept st { st with table := T } := fun _ t h => ⟨t, h, rfl, rfl, rfl⟩

theorem kept_append (st : State M) (more : List (AttemptRec M)) : Kept st { st with attempts := st.attempts ++ more } :=
  fun _ u e => ⟨u, by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 e).1]; exact e, rfl, rfl, rfl⟩

section Steps
variable (W : World) (c : Corruption) (a : Rho × Mat) (s : Pair) (piece : Party → ModPair)

set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
/-- Each step of the real parties keeps every prepared attempt with its roles, openings and keys. -/
theorem parties_kept (x : W.Q ⊕ Ask M) (st : State M) :
    Leaves (fun r => Kept st r.2) (parties W c a s piece x st) := by
  rcases x with y | x
  · exact leaves_map _ fun _ => Kept.refl _
  cases x <;> simp only [parties]
  all_goals repeat' (first
      | split
      | refine leaves_bind _ fun _ => ?_
      | refine leaves_map _ fun _ => ?_
      | exact leaves_pure (Kept.refl _)
      | exact leaves_pure (kept_table _ _)
      | exact leaves_pure (kept_append _ _)
      | exact leaves_pure (kept_of (by assumption) (by rfl) (by rfl) (by rfl) (by rfl))
      | exact Kept.refl _)

set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
/-- Each step of the ideal parties keeps every prepared attempt with its roles, openings and keys. -/
theorem partiesI_kept (x : W.Q ⊕ Ask M) (st : State M) :
    Leaves (fun r => Kept st r.2) (partiesI W c a s piece x st) := by
  rcases x with y | x
  · exact parties_kept W c a s piece _ st
  cases x
  case step1 =>
    simp only [partiesI]
    repeat' (first
      | split
      | refine leaves_bind _ fun _ => ?_
      | refine leaves_map _ fun _ => ?_
      | exact leaves_pure (Kept.refl _)
      | exact leaves_pure (kept_of (by assumption) (by rfl) (by rfl) (by rfl) (by rfl))
      | exact Kept.refl _)
  case step2 =>
    simp only [partiesI]
    repeat' (first
      | split
      | refine leaves_bind _ fun _ => ?_
      | refine leaves_map _ fun _ => ?_
      | exact leaves_pure (Kept.refl _)
      | exact leaves_pure (kept_of (by assumption) (by rfl) (by rfl) (by rfl) (by rfl))
      | exact Kept.refl _)
  case request =>
    simp only [partiesI]
    repeat' (first
      | split
      | refine leaves_bind _ fun _ => ?_
      | exact leaves_pure (Kept.refl _))
  all_goals exact parties_kept W c a s piece _ st
end Steps

theorem Guessed.kept {st st' : State M} (h : Kept st st') {z : ℕ × Signer × Omega} (hz : Guessed st z) : Guessed st' z := by
  obtain ⟨t, ht, e⟩ := hz
  obtain ⟨t', ht', -, o', -⟩ := h z.1 t ht
  exact ⟨t', ht', by rw [o']; exact e⟩

theorem Rec.Passes.kept {st st' : State M} (h : Kept st st') {r : Rec M} (hr : r.Passes st) : r.Passes st' := by
  obtain ⟨t, ht, e⟩ := hr
  obtain ⟨t', ht', k', -, -⟩ := h r.j t ht
  exact ⟨t', ht', by rw [k']; exact e⟩
end Nunatak.Band.Protocol
