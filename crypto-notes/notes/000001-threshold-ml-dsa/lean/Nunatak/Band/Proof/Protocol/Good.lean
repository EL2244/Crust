import Nunatak.Band.Proof.Protocol.Defer
/-! # Steps commute with allowed changes of every attempt

A change of the attempt that a step touches is *allowed* if the step commutes with it from every state that has that
attempt. Changes of all attempts, each allowed where the step touches, commute with the step. -/
noncomputable section
namespace Nunatak.Band.Protocol
open Classical Finset Function Common
open Nunatak.Protocol (Party Roles Signer lackedBy roleOf pieceOf Corruption ModPair keyPieceAt Eta macKeys
  Challenge complete)
open LowerBounds.Exact (law)

variable {M : Mac}

section Good
variable (W : World) (c : Corruption) (a : Rho × Mat) (s : Pair) (piece : Party → ModPair)

/-- The step commutes with the change `g` of attempt `j`, from every state whose attempt `j` is `t`. -/
def JGood (x : Ask M) (j : ℕ) (t : AttemptRec M) (g : AttemptRec M → AttemptRec M) : Prop :=
  ∀ st' : State M, st'.attempts[j]? = some t →
    partiesI W c a s piece (.inr x) (mapAt (onlyAt j g) st') =
      (fun r => (r.1, mapAt (onlyAt j g) r.2)) <$> partiesI W c a s piece (.inr x) st'

theorem touched_mapAt (x : Ask M) (st : State M) (f : ℕ → AttemptRec M → AttemptRec M) :
    touched x (mapAt f st) = touched x st := by
  cases x <;> simp [touched, mapAt]

theorem fnOf_set_self (fs : List (AttemptRec M → AttemptRec M)) (j : ℕ) : fnOf (fs.set j id) j = id := by
  simp only [fnOf, List.getD_eq_getElem?_getD]
  by_cases hj : j < fs.length
  · simp [List.getElem?_set_self hj]
  · simp [hj]

theorem fnOf_past (fs : List (AttemptRec M → AttemptRec M)) (j : ℕ) (hj : fs.length ≤ j) : fnOf fs j = id := by
  simp [fnOf, List.getD_eq_getElem?_getD, List.getElem?_eq_none hj]

/-- **Allowed changes of every attempt commute with the step.** -/
theorem partiesI_good (x : Ask M) (st : State M) (fs : List (AttemptRec M → AttemptRec M))
    (hlen : fs.length = st.attempts.length)
    (hj : ∀ j, touched x st = some j → (h : j < fs.length) → ∀ t, st.attempts[j]? = some t →
      JGood W c a s piece x j t fs[j]) :
    partiesI W c a s piece (.inr x) (mapAt (fnOf fs) st) =
      (fun r => (r.1, mapAt (fnOf fs) r.2)) <$> partiesI W c a s piece (.inr x) st := by
  rcases ht : touched x st with _ | j
  · exact partiesI_local W c a s piece x st _ (by simp [ht])
  by_cases hlt : j < fs.length
  · obtain ⟨t, htj⟩ : ∃ t, st.attempts[j]? = some t :=
      ⟨st.attempts[j]'(by omega), List.getElem?_eq_getElem (by omega)⟩
    have hst' : (mapAt (fnOf (fs.set j id)) st).attempts[j]? = some t := by
      rw [mapAt_get, fnOf_set_self, htj]; rfl
    rw [fnOf_split fs j hlt, hj j ht hlt t htj _ hst',
      partiesI_local W c a s piece x st _ (fun k hk => by rw [ht] at hk; cases hk; exact fnOf_set_self fs j)]
    simp only [Functor.map_map]
    congr 1; funext r
    rw [← fnOf_split fs j hlt]
  · exact partiesI_local W c a s piece x st _ (fun k hk => by
      rw [ht] at hk; cases hk; exact fnOf_past fs _ (by omega))

/-- The identity change is allowed. -/
theorem jgood_id (x : Ask M) (j : ℕ) (t : AttemptRec M) : JGood W c a s piece x j t id := by
  intro st' _
  have e : ∀ st'' : State M, mapAt (onlyAt j (id : AttemptRec M → AttemptRec M)) st'' = st'' := by
    intro st''
    have h1 : onlyAt j (id : AttemptRec M → AttemptRec M) = fun _ t => t := by
      funext k t; simp only [onlyAt]; split <;> rfl
    rw [h1]
    simp only [mapAt]
    congr 1
    apply List.ext_getElem?
    intro k
    simp [List.getElem?_mapIdx]
  simp only [e]
  exact (id_map _).symm
end Good
end Nunatak.Band.Protocol
