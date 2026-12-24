import Nunatak.Band.Proof.Protocol.UntilBad
/-! # Steps change one attempt

A step of the parties reads and writes the attempt that it names and no other. So changing other attempts before a step
is changing them after it. -/
noncomputable section
namespace Nunatak.Band.Protocol
open Classical Finset Function Common
open Nunatak.Protocol (Party Roles Signer lackedBy roleOf pieceOf Corruption ModPair keyPieceAt Eta macKeys
  Challenge complete)
open LowerBounds.Exact (law)

variable {M : Mac}

/-- Changes each attempt by a function of its number. -/
def mapAt (f : ℕ → AttemptRec M → AttemptRec M) (st : State M) : State M :=
  { st with attempts := st.attempts.mapIdx f }

section MapAt
variable (f : ℕ → AttemptRec M → AttemptRec M)

@[simp] theorem mapAt_table (st : State M) : (mapAt f st).table = st.table := rfl
@[simp] theorem mapAt_log (st : State M) : (mapAt f st).log = st.log := rfl
theorem mapAt_get (st : State M) (j : ℕ) : (mapAt f st).attempts[j]? = (st.attempts[j]?).map (f j) := by
  simp [mapAt, List.getElem?_mapIdx]

theorem mapIdx_set (l : List (AttemptRec M)) (j : ℕ) (t : AttemptRec M) :
    (l.set j t).mapIdx f = (l.mapIdx f).set j (f j t) := by
  apply List.ext_getElem?
  intro k
  simp only [List.getElem?_mapIdx, List.getElem?_set]
  by_cases hk : j = k
  · subst hk; simp [List.length_mapIdx]
  · simp [hk]

theorem mapAt_put (st : State M) (j : ℕ) (t : AttemptRec M) :
    mapAt f (st.put j t) = (mapAt f st).put j (f j t) := by
  simp only [mapAt, State.put, mapIdx_set]

theorem mapAt_mk (st : State M) (T : Table) (j : ℕ) (t : AttemptRec M) (L : Log) :
    mapAt f ⟨T, st.attempts.set j t, L⟩ = ⟨T, (mapAt f st).attempts.set j (f j t), L⟩ := by
  simp only [mapAt, mapIdx_set]

theorem mapAt_withTable (st : State M) (T : Table) : mapAt f { st with table := T } = { mapAt f st with table := T } :=
  rfl

theorem mapAt_append (st : State M) (t : AttemptRec M) :
    mapAt f { st with attempts := st.attempts ++ [t] } =
      { mapAt f st with attempts := (mapAt f st).attempts ++ [f st.attempts.length t] } := by
  simp [mapAt, List.mapIdx_append]
end MapAt

section Local
variable (W : World) (c : Corruption) (a : Rho × Mat) (s : Pair) (piece : Party → ModPair)

/-- The attempt that an ask reads and writes, if any. -/
def touched : Ask M → State M → Option ℕ
  | .offsets _, _ => none
  | .prepare .., st => some st.attempts.length
  | .step1 j .., _ => some j
  | .step2 j .., _ => some j
  | .step3 j .., _ => some j
  | .step4 j .., _ => some j
  | .step5 j .., _ => some j
  | .request r, _ => some r.attempt

set_option linter.unusedSimpArgs false in
set_option linter.unusedTactic false in
set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
/-- **Steps change one attempt.** Changing the attempts that a step does not touch, before it, is changing them after it. -/
theorem partiesI_local (x : Ask M) (st : State M) (f : ℕ → AttemptRec M → AttemptRec M)
    (hf : ∀ j, touched x st = some j → f j = id) :
    partiesI W c a s piece (.inr x) (mapAt f st) =
      (fun r => (r.1, mapAt f r.2)) <$> partiesI W c a s piece (.inr x) st := by
  cases x with
  | offsets y =>
    generalize hs' : mapAt f st = st'
    simp only [partiesI, parties]
    subst hs'
    simp only [map_bind, map_pure, mapAt_table, mapAt_withTable]
  | prepare roles X u own keys tags =>
    have hl := hf _ rfl
    generalize hs' : mapAt f st = st'
    simp only [partiesI, parties]
    subst hs'
    simp only [map_bind, map_pure, mapAt, List.mapIdx_append, List.mapIdx_cons, List.mapIdx_nil, zero_add, hl, id_eq]
  | step1 j i msg =>
    have hj' := hf j rfl
    generalize hs' : mapAt f st = st'
    have hg : st'.attempts[j]? = st.attempts[j]? := by rw [← hs', mapAt_get, hj']; simp
    simp only [partiesI, hg]
    subst hs'
    rcases hj : st.attempts[j]? with _ | t
    · simp only [map_pure]
    simp only
    split_ifs
    all_goals first
      | (simp only [map_pure, mapAt_put, hj', id_eq]; done)
      | (simp only [map_bind, map_pure, mapAt_table, mapAt_log]
         congr 1; funext ⟨ζ, T⟩
         simp only [map_bind, map_pure, mapAt_mk, hj', id_eq])
  | step2 j i m =>
    have hj' := hf j rfl
    generalize hs' : mapAt f st = st'
    have hg : st'.attempts[j]? = st.attempts[j]? := by rw [← hs', mapAt_get, hj']; simp
    simp only [partiesI, hg]
    subst hs'
    rcases hj : st.attempts[j]? with _ | t
    · simp only [map_pure]
    simp only
    split
    all_goals ((try split_ifs) <;> simp only [map_pure, map_bind, mapAt_put, hj', id_eq])
  | step3 j i m =>
    have hj' := hf j rfl
    generalize hs' : mapAt f st = st'
    have hg : st'.attempts[j]? = st.attempts[j]? := by rw [← hs', mapAt_get, hj']; simp
    simp only [partiesI, parties, hg]
    subst hs'
    rcases hj : st.attempts[j]? with _ | t
    · simp only [map_pure]
    simp only
    split
    all_goals ((try split_ifs) <;> simp only [map_pure, mapAt_put, hj', id_eq])
  | step4 j i m =>
    have hj' := hf j rfl
    generalize hs' : mapAt f st = st'
    have hg : st'.attempts[j]? = st.attempts[j]? := by rw [← hs', mapAt_get, hj']; simp
    simp only [partiesI, parties, hg]
    subst hs'
    rcases hj : st.attempts[j]? with _ | t
    · simp only [map_pure]
    simp only
    split
    all_goals ((try split_ifs) <;> simp only [map_pure, mapAt_put, hj', id_eq])
  | step5 j m =>
    have hj' := hf j rfl
    generalize hs' : mapAt f st = st'
    have hg : st'.attempts[j]? = st.attempts[j]? := by rw [← hs', mapAt_get, hj']; simp
    simp only [partiesI, parties, hg]
    subst hs'
    rcases hj : st.attempts[j]? with _ | t
    · simp only [map_pure]
    simp only
    split
    all_goals ((try split_ifs) <;> simp only [map_pure, mapAt_put, hj', id_eq])
  | request r =>
    have hj' := hf r.attempt rfl
    generalize hs' : mapAt f st = st'
    have hg : st'.attempts[r.attempt]? = st.attempts[r.attempt]? := by rw [← hs', mapAt_get, hj']; simp
    simp only [partiesI, hg]
    subst hs'
    rcases hj : st.attempts[r.attempt]? with _ | t
    · simp only [map_pure]
    simp only
    split_ifs <;> simp only [map_pure, map_bind]
end Local
end Nunatak.Band.Protocol
