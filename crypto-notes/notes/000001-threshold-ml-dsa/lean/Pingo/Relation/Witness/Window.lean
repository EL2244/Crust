import Pingo.Relation.Witness.Free

/-! # The window on proved scores, with one cheater among three active signers -/
noncomputable section
namespace Pingo.Relation.Witness
open Finset Coin Scores

def one : Fin row.T := ⟨1, by decide⟩
def two : Fin row.T := ⟨2, by decide⟩

/-- The honest scores, 20 and -9. -/
def scoreOf (i : Fin row.T) : ℤ := if i = one then 20 else -9

/-- The cheater at place 0 sends the score `o` with the proof of the scene, and the others show their scores. -/
def attempt (o : Score) : Proofs row where
  c := c
  matrix _ := matrix
  shift _ := 3100000000
  sent j := if j = owner then o else shown (scoreOf j) (mask j bits)
  bits _ := bits
  pieces _ := pieces
  masked _ := honest.sent

def active : Finset (Fin row.T) := {owner, one, two}
def sincere : Finset (Fin row.T) := {one, two}

/-- The bits of a coin whose chain has `k` leading ones. -/
def coinBits (k : ℕ) : CoinBits row.nE :=
  (((fun _ => false, fun _ => false), (fun _ => false, fun _ => false)), fun i => decide (i.val < k))

theorem others : active \ sincere = {owner} := by decide +kernel

theorem early_eq (o : Score) : (attempt o).early owner = some (early 1) := by
  simp only [Proofs.early, attempt]; rw [values_sent honest rfl]; rfl

theorem tested (o : Score) (E : ℤ) :
    total (masked E active (attempt o).rho) active (attempt o).sent = E + 11 + (5981 + o) := by
  have h01 : owner ≠ one := by decide +kernel
  have h02 : owner ≠ two := by decide +kernel
  have h12 : one ≠ two := by decide +kernel
  have m : (attempt o).rho owner = 5981 := by simp only [Proofs.rho, attempt]; rw [mask_eq]; rfl
  simp only [total, masked, active]
  rw [sum_insert (by simp [h01, h02]), sum_insert (by simp [h12]), sum_singleton,
    sum_insert (by simp [h01, h02]), sum_insert (by simp [h12]), sum_singleton, m]
  simp only [attempt, Proofs.rho, if_true, if_neg h01.symm, if_neg h02.symm, shown, scoreOf, if_neg h12.symm]
  push_cast
  ring

/-- The premises on the window other than the proof and the test, with the bounds -2 and 14. -/
def Framed (o : Score) : Prop := row.Values ∧ row.Sizes ∧ sincere ⊆ active ∧
  (∀ i ∈ sincere, (attempt o).sent i = shown (scoreOf i) ((attempt o).rho i)) ∧
  ((-2 : ℤ) : WithTop ℤ) ≤ ∑ j ∈ active \ sincere, least row c matrix 3100000000 ((attempt o).early j) ∧
  ∑ j ∈ active \ sincere, largest row c matrix 3100000000 ((attempt o).early j) ≤ ((14 : ℤ) : WithBot ℤ) ∧
  (|∑ i ∈ sincere, scoreOf i + 14| : ℤ) * delta ≤ 7.3 ∧ (|∑ i ∈ sincere, scoreOf i + -2| : ℤ) * delta ≤ 7.3

theorem framed (o : Score) : Framed o := by
  have sum : ∑ i ∈ sincere, scoreOf i = 11 := by decide +kernel
  refine ⟨Coin.Proof.rowValues row List.mem_cons_self, Coin.Proof.rowSizes.2 row List.mem_cons_self, by decide +kernel,
    fun i hi => ?_, ?_, ?_, ?_, ?_⟩
  · have : i ≠ owner := by revert i; decide +kernel
    simp only [attempt, Proofs.rho, if_neg this]
  · rw [others, sum_singleton, early_eq]; exact ends_met.1.ge
  · rw [others, sum_singleton, early_eq]; exact ends_met.2.le
  · rw [sum]; norm_num; linarith [delta_lt]
  · rw [sum]; norm_num; linarith [delta_lt]

/-- All premises on the window hold together, with a proof that passes and a passed test. -/
theorem window_met : Framed 2224 ∧ (∀ j ∈ active \ sincere, (attempt 2224).Passes j) ∧
    row.InWindow (total (masked (row.coin (coinBits 2)) active (attempt 2224).rho) active (attempt 2224).sent) := by
  refine ⟨framed _, fun j hj => ?_, ?_⟩
  · obtain ⟨-, -, a, b, c, d, -⟩ := honest_meets
    rw [others, mem_singleton] at hj
    subst hj
    exact ⟨a, b, c, d⟩
  · rw [tested]; unfold Row.InWindow; decide +kernel

/-- With no proof behind the cheater's score, the test passes on a chain of ones only. -/
theorem proof_needed : Framed 6000 ∧
    row.InWindow (total (masked (row.coin (coinBits 12)) active (attempt 6000).rho) active (attempt 6000).sent) ∧
    ¬ones (coinBits 12).2 < row.nE := by
  refine ⟨framed _, ?_, by decide +kernel⟩
  rw [tested]; unfold Row.InWindow; decide +kernel

end Pingo.Relation.Witness
