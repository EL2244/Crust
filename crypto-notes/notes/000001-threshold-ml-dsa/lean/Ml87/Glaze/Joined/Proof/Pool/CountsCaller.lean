import Ml87.Glaze.Joined.Proof.Pool.CountsTools
-- A copy of `Glaze.Joined.Proof.Pool.CountsCaller` at the constants of ML-DSA-87.
/-! # What the caller costs -/
noncomputable section
namespace Glaze.Game.Joined.Hybrid
open Common hiding Vec
open Common.Threshold Common.KeyOnly Classical JointTest
open Glaze.Game.Hybrid (Paid)
variable {Γ : Setting} (ν : PMF (Option Trial)) (C : Finset (Party Γ.ρ))
namespace Count

/-- Calls of `H` are free. -/
def topCost : Mid Γ ⊕ Bytes → ℕ | .inl x => cost x | .inr _ => 0
/-- The price of a call of `operate`. -/
def callCost : (Bytes ⊕ Ora Γ) ⊕ Ask Γ → ℕ
  | .inl (.inr (.mask ..)) => 1
  | .inr (.prove ..) | .inr (.check ..) => 4
  | .inr (.join ..) | .inr (.enter ..) => 32
  | .inr (.spin ..) => 512
  | _ => 0
theorem mid_paid (x : Mid Γ) {n : ℕ} (h : cost x ≤ n) : Paid topCost (mid x) n := one _ h
theorem hash_paid (x : Bytes) : Paid (topCost (Γ := Γ)) (hash x) 0 := one _ le_rfl
theorem oracles_paid (y : Bytes ⊕ Ora Γ ⊕ Ora₂ Γ) : Paid topCost (oracles y) (if y.isLeft then 0 else 1) := by
  rcases y with y | z | z
  · exact hash_paid _
  · cases z <;> exact mid_paid _ (by simp [cost])
  · exact mid_paid _ le_rfl
variable (row : Γ.OnLines)
include row
theorem operated (k : Public) (i : Party Γ.ρ) (x : Op Γ) (s : Vault Γ) : Paid callCost (operate k i x s) (weight 1 0 0 4 512 x) := by
  cases x with
  | hash x => exact map (one _ le_rfl)
  | ora z => cases z <;> exact map (one _ le_rfl)
  | join id S B =>
    refine seq 32 32 (show 64 ≤ 512 by decide) (one _ le_rfl) fun _ => ?_
    split
    · exact free (draw _) fun _ => rest (one _ le_rfl) fun _ => trivial
    · trivial
  | tag id => exact map (one _ (Nat.zero_le _))
  | commit id S B b =>
    refine free (draw _) fun _ => free (one _ le_rfl) fun _ => rest (one _ le_rfl) fun _ => rest (loop_free fun _ => ?_) fun _ => trivial
    split
    · exact free (draw _) fun _ => free (one _ le_rfl) fun _ => trivial
    · trivial
  | «open» id b v => trivial
  | score id S B n c =>
    refine free (one _ le_rfl) fun _ => ?_
    split
    · exact map (draw _)
    · trivial
  | prove id n ct c o => exact free (one _ le_rfl) fun _ => map (one _ (show 4 ≤ 512 by decide))
  | link id g => exact map (one _ le_rfl)
  | check id x => exact map (one _ le_rfl)
  | respond id S n ct label x os ls =>
    exact rest (map (members (N_le row) 1 (show 25 ≤ 512 by decide) fun _ => one _ le_rfl)) fun _ => trivial
theorem operating_paid (k : Public) (i : Party Γ.ρ) (marked : Party Γ.ρ → Bool) (x : Op Γ) (s : Vault Γ) :
    Paid topCost (operating k i marked x s) (weight 1 0 0 4 512 x) := by
  have other := operated row k i x s
  cases x with
  | respond id S n ct label x os ls => exact map (map (members (N_le row) 1 (show 25 ≤ 512 by decide) fun _ => mid_paid _ le_rfl))
  | _ =>
    refine via (fun y => ?_) other
    rcases y with (y | z) | a
    · exact hash_paid _
    · cases z <;> exact mid_paid _ le_rfl
    · cases a <;> exact mid_paid _ le_rfl
theorem within_paid (k : Public) (i : Party Γ.ρ) (run : ℕ) (marked : Party Γ.ρ → Bool) (x : Command (types Γ) ⊕ In Γ) (s : Own Γ) :
    Paid topCost (within k i run marked x s) 612 :=
  map (serve (operating_paid row k i marked) (controlled row k i run x s.1) _)
theorem stepping_paid (k : Public) (i : Party Γ.ρ) (run : ℕ) (x : Command (types Γ) ⊕ In₂ Γ) (s : Own Γ) :
    Paid topCost (stepping k i run x s) (2 ^ 10) := by
  have plain (marked x) : Paid topCost (within k i run marked x s) (2 ^ 10) := (within_paid row ..).mono (by norm_num)
  have pool (id : Sid) (x : In₂ Γ) : Paid topCost (do
      if (← mid (.look i id)) = none then pure (Said₂.inner .refused, s) else
      (·.getD (.inner .refused), s) <$> mid (.pool i (take 64 (← hash k.pk.encode)) id x)) 64 :=
    free (mid_paid _ le_rfl) fun _ => by
      split
      · trivial
      · exact free (hash_paid _) fun _ => map (mid_paid _ le_rfl)
  rcases x with t | x
  · exact map (plain ..)
  cases x with
  | list id S B =>
    simp only [stepping]; split
    · trivial
    · exact rest (plain ..) fun _ => by split; exacts [map (mid_paid _ le_rfl), trivial]
  | ready id => exact seq 64 612 (by norm_num) (pool ..) fun _ => map (within_paid row ..)
  | toss id x | link id x | check id x => exact (pool ..).mono (by norm_num)
  | commit | reveal | score | answer => exact map (plain ..)
  | prove id b n sum path seeds os => exact rest (plain ..) fun _ => by split; exacts [map (mid_paid _ le_rfl), trivial]
theorem calling_paid (Qa Qs : ℕ) (k : Public) (x : Move (pooled Γ ν)) (g) :
    Paid topCost (calling ν C Qa Qs k x g) (if x.isOracle then 1 else 2 ^ 10) := by
  cases x with
  | oracle y => exact map ((oracles_paid y).mono (by split <;> simp [Move.isOracle]))
  | corrupt i => trivial
  | ideal c x => exact map (mid_paid _ (by simp [cost, Move.isOracle]))
  | step i run x => rw [calling]; split; exacts [map (stepping_paid row ..), trivial]
end Count
open Count

theorem costs : Costs := by
  intro Γ ν C n A row _ _ cnt
  refine map (serve (c := topCost) (fun x T => ?_) (free (draw _) fun a => free (draw _) fun d => ?_) _)
  · rcases x with x | x
    · exact map (one _ le_rfl)
    · rw [keeps]; split; exacts [trivial, map (draw _)]
  refine free (loop_free fun _ => loop_free fun _ => mid_paid _ le_rfl) fun K => rest ?_ fun r => ?_
  · exact (serve (calling_paid ν C row _ _ _) (two 1 (2 ^ 10) (cnt _).1 (cnt _).2) _).mono (by omega)
  · exact via oracles_paid (rest (rest (accepted (a := 0) (fun _ => one _ le_rfl) ..) fun _ => trivial) fun _ => trivial)

end Glaze.Game.Joined.Hybrid
