import Gyre.Async.Witness.Control.EndsBase
import Gyre.Async.Witness.Model.Seeds

namespace Gyre.Async

namespace Wit

def committeeLow : Committee ℕ := ⟨[0, 1, 3], 1, 2⟩

def committeeMany : Committee ℕ := ⟨[0, 3, 5], 1, 3⟩

theorem seedsFixKey_needs_t : (ctxE false plan0).Fails (Faults.only .committeeLowT)
    ((ctxE false plan0).SeedsFixKey Faults.none) :=
  fails_of_run goodE preFreeE (ps := keygenPhasesE ++ reshareEncrypted committeeLow [0, 1] [3])
    (t := fun σ => holdsB σ fun o => decide (o.body.committee = committeeLow) && ([1, 2, 3].all (encryptedAt o) &&
      decide (chunkBy (ctxE false plan0) o [1, 2] ≠ keygenS1)))
    (by decide +kernel) fun _ h hS => by
      obtain ⟨o, ho, e⟩ := holdsB_sound h
      have k := (hS bitsOkE o ho).1
      rw [of_decide_eq_true (Bool.and_eq_true_iff.1 e).1] at k
      exact absurd k (by decide)

theorem seedsFixKey_needs_few : (ctxE false plan0).Fails (Faults.only .approveAnyCommittee)
    ((ctxE false plan0).SeedsFixKey Faults.none) :=
  fails_of_run goodE preFreeE (ps := keygenPhasesE ++ reshareEncrypted committeeMany [0] [2, 3])
    (t := fun σ => holdsB σ fun o => decide (o.body.committee = committeeMany) && [1, 2, 3].all (encryptedAt o))
    (by decide +kernel) fun _ h hS => by
      obtain ⟨o, ho, e⟩ := holdsB_sound h
      have k := (hS bitsOkE o ho).2.1
      rw [of_decide_eq_true (Bool.and_eq_true_iff.1 e).1] at k
      exact absurd k (by decide)

end Wit

end Gyre.Async
