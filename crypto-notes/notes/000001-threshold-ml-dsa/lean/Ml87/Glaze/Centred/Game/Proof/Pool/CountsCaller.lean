import Ml87.Glaze.Centred.Game.Proof.Pool.CountsTools
-- A copy of `Glaze.Centred.Game.Proof.Pool.CountsCaller` at the constants of ML-DSA-87.
/-! # What the caller costs -/
noncomputable section
namespace Glaze.Game.Hybrid
open Common hiding Vec
open Common.Threshold Common.KeyOnly Classical JointTest
variable {Γ : Setting} (C : Finset (Party Γ.ρ))
namespace Count

/-- Calls of `H` are free. -/
def topCost : Mid Γ ⊕ Bytes → ℕ | .inl x => cost x | .inr _ => 0
/-- The price of a call of `operate`. -/
def callCost : (Bytes ⊕ Ora Γ) ⊕ Ask Γ → ℕ
  | .inl (.inr (.mask ..)) | .inr (.twist ..) | .inr (.prove ..) | .inr (.check ..) => 1
  | .inr (.join ..) | .inr (.enter ..) => 32
  | _ => 0
theorem mid_paid (x : Mid Γ) {n : ℕ} (h : cost x ≤ n) : Paid topCost (mid x) n := one _ h
theorem hash_paid (x : Bytes) : Paid (topCost (Γ := Γ)) (hash x) 0 := one _ le_rfl
theorem oracles_paid (y : Bytes ⊕ Ora Γ ⊕ Ora₂ Γ) : Paid topCost (oracles y) (if y.isLeft then 0 else 1) := by
  rcases y with y | z | z
  · exact hash_paid _
  · cases z <;> exact mid_paid _ (by simp [cost])
  · exact mid_paid _ le_rfl
theorem operated (hN : Γ.ρ.N ≤ 25) (hK : ∀ r, (Γ.row r).K ≤ 388) (k : Public) (i : Party Γ.ρ) (x : Op Γ) (s : Vault Γ) :
    Paid callCost (operate k i x s) (weight 1 0 0 1 388 x) := by
  cases x with
  | hash x => exact map (one _ le_rfl)
  | ora z => cases z <;> exact map (one _ le_rfl)
  | join id S B =>
    refine seq 32 32 (show 64 ≤ 388 by decide) (one _ le_rfl) fun _ => ?_
    split
    · refine free (draw _) fun _ => ?_
      dsimp only; split
      · exact rest (one _ le_rfl) fun _ => trivial
      · trivial
    · trivial
  | tag id => exact map (one _ (Nat.zero_le _))
  | commit id S B b =>
    refine free (draw _) fun _ => free (one _ le_rfl) fun _ => rest (loop_le 388 1 (hK _) le_rfl fun _ => ?_) fun _ => trivial
    refine rest (one _ le_rfl) fun _ => ?_
    split
    · exact free (draw _) fun _ => free (one _ le_rfl) fun _ => trivial
    · trivial
  | «open» id b v => trivial
  | score id S B n c =>
    refine free (one _ le_rfl) fun _ => ?_
    split
    · exact map (draw _)
    · trivial
  | prove id n ct c o => exact map (one _ (show 1 ≤ 388 by decide))
  | check id x => exact map (one _ le_rfl)
  | respond id S n ct c os =>
    exact rest (rest (members hN 1 (show 25 ≤ 388 by decide) fun _ => one _ le_rfl) fun _ => trivial) fun _ => trivial
variable (hN : Γ.ρ.N ≤ 25) (hK : ∀ r, (Γ.row r).K ≤ 388)
include hN hK
theorem operating_paid (k : Public) (i : Party Γ.ρ) (sent : Party Γ.ρ → Option Four) (x : Op Γ) (s : Vault Γ) :
    Paid topCost (operating k i sent x s) (weight 1 0 0 1 388 x) := by
  have other := operated hN hK k i x s
  cases x with
  | respond id S n ct c os => exact map (rest (members hN 1 (show 25 ≤ 388 by decide) fun _ => mid_paid _ le_rfl) fun _ => trivial)
  | _ =>
    refine via (fun y => ?_) other
    rcases y with (y | z) | a
    · exact hash_paid _
    · cases z <;> exact mid_paid _ le_rfl
    · cases a <;> exact mid_paid _ le_rfl
theorem within_paid (k : Public) (i : Party Γ.ρ) (run : ℕ) (sent : Party Γ.ρ → Option Four) (x : Command (types Γ) ⊕ In Γ) (s : Own Γ) :
    Paid topCost (within k i run sent x s) 413 :=
  map (serve (operating_paid hN hK k i sent) (controlled hN hK k i run x s.1) _)
theorem stepping_paid (k : Public) (i : Party Γ.ρ) (run : ℕ) (x : Command (types Γ) ⊕ In₂ Γ) (s : Own Γ) :
    Paid topCost (stepping k i run x s) (2 ^ 10) := by
  have plain (sent x) : Paid topCost (within k i run sent x s) (2 ^ 10) := (within_paid hN hK ..).mono (by norm_num)
  have pool (id : B32) (x : In₂ Γ) : Paid topCost (do
      if (← mid (.look i id)) = none then pure (Said₂.inner .refused, s) else
      (·.getD (.inner .refused), s) <$> mid (.pool i (take 64 (← hash k.pk.encode)) id x)) 64 :=
    free (mid_paid _ le_rfl) fun _ => by
      split
      · trivial
      · exact free (hash_paid _) fun _ => map (mid_paid _ le_rfl)
  rcases x with t | x
  · exact map (plain ..)
  cases x with
  | pool1 id S B => exact rest (plain ..) fun _ => by split; exacts [map (mid_paid _ le_rfl), trivial]
  | pool7 id x => exact seq 64 413 (by norm_num) (pool ..) fun _ => map (within_paid hN hK ..)
  | pool2 id x | pool3 id x | pool4 id x | pool5 id x | pool6 id x => exact (pool ..).mono (by norm_num)
  | commit | reveal | score => exact map (plain ..)
  | prove id b n os => exact rest (plain ..) fun _ => by split; exacts [trivial, map (mid_paid _ le_rfl)]
  | answer id b replies =>
    refine free (free (mid_paid _ le_rfl) fun _ => ?_) fun _ => map (plain ..)
    split
    · exact free (mid_paid _ le_rfl) fun _ => trivial
    · trivial
theorem calling_paid (Qa Qs Qr : ℕ) (k : Public) (x : Move (scheme₂ Γ)) (g) :
    Paid topCost (calling C Qa Qs Qr k x g) (if x.isOracle then 1 else 2 ^ 10) := by
  cases x with
  | oracle y => exact map ((oracles_paid y).mono (by split <;> simp [Move.isOracle]))
  | corrupt i => trivial
  | ideal c x => exact map (mid_paid _ (by simp [cost, Move.isOracle]))
  | step i run x => rw [calling]; split; exacts [map (stepping_paid hN hK ..), trivial]
end Count
open Hybrid.Count

theorem costs : Costs := by
  intro Γ C n Qr A row sized _ cnt
  obtain ⟨hN, hK⟩ := sized_le row sized
  refine map (serve (c := topCost) (fun x T => ?_) (free (draw _) fun a => free (draw _) fun d => ?_) _)
  · rcases x with x | x
    · exact map (one _ le_rfl)
    · rw [keeps]; split; exacts [trivial, map (draw _)]
  refine free (loop_free fun _ => loop_free fun _ => mid_paid _ le_rfl) fun K => rest ?_ fun r => ?_
  · exact (serve (calling_paid C hN hK _ _ _ _) (two 1 (2 ^ 10) (cnt _).1 (cnt _).2) _).mono (by omega)
  · exact via oracles_paid (rest (rest (accepted (a := 0) (fun _ => one _ le_rfl) ..) fun _ => trivial) fun _ => trivial)

end Glaze.Game.Hybrid
