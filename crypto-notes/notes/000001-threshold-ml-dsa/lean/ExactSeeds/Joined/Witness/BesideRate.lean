import ExactSeeds.Joined.Witness.SetupSigns
import ExactSeeds.Joined.Witness.BesideCounts
/-! # The rate of signatures from a bound on the distance, and the session among nine holders beside corrupt ones -/
noncomputable section
namespace ExactSeeds.Joined.Witness
open Classical Finset Function Common Setup
open ExactSeeds.Proof (muOf)
open ExactSeeds.Proof.Loop (capped cappedPass_eq expected_eq law_sample_seq law_pure)
open Prep.Witness

/-- An outcome near that of the loop delivers as often as a stock pass signs, less the terms. -/
theorem rate_of_near {Γ : Profile} {G : Shares.Engine Γ} {J : Setup Γ G} (y : J.D.Order) {H : Bytes → Out} {a : Rho × Mat} {s : Pair}
    {msg : Bytes} {p : PMF Completes.Outcome} {ε : ℝ} {k : ℕ} (pos : 0 < k) (B : ℕ) (h1 : size s.1 ≤ 4) (h2 : size s.2 ≤ 4)
    (near : statDist p (do
      let o ← Batch.openings J.D.batch y.r
      if ∀ i < k, o.Gives J.D.batch 0 y.r .low i then
        Completes.expected H a s msg fun mu => firstSome (Completes.cappedPass (LowerBounds.Exact.fixedHash H) Γ.σ a.2 s mu) k
      else pure (none, ∅, ∅)) ≤ ε) :
    Further.chance H a.2 s (muOf H (.of a (image a.2 s)) msg) - (0.195356 * Γ.σ.delta + wide B a.2) - short y k - ε ≤
      (p.toOuterMeasure {o | Delivered H a s msg o}).toReal := by
  rw [statDist_comm] at near
  have gap := (event_le_add_statDist _ _ {o | Delivered H a s msg o}).trans (add_le_add le_rfl near)
  refine sub_le_iff_le_add.2 (le_trans (sub_le_iff_le_add.2 (sub_le_iff_le_add.2
    ((Shares.Witness.capped_often H Γ.σ B a.2 _ h1 h2).trans (add_le_add ?_ le_rfl)))) gap)
  rw [short, ← ENNReal.toReal_add (event_ne_top _ _) (event_ne_top _ _)]
  refine ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨event_ne_top _ _, event_ne_top _ _⟩) ?_
  rw [← mean_ind, ← mean_ind, show ∀ (p : PMF Batch.Opened) (f : Batch.Opened → PMF Completes.Outcome), p >>= f = p.bind f from
    fun _ _ => rfl, mean_bind, ← mean_add, ← mean_const (Batch.openings J.D.batch y.r) (mean (nonce 5) _)]
  refine mean_mono _ fun o _ => ?_
  by_cases all : ∀ i < k, o.Gives J.D.batch 0 y.r .low i
  · refine le_trans ?_ le_self_add
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero pos.ne'
    rw [if_pos all, expected_eq, mean_map, firstSome_succ, cappedPass_eq, bind_assoc, law_sample_seq, mean_bind]
    refine mean_mono _ fun y _ => ?_
    rw [pure_bind]
    cases e : capped H Γ.σ a.2 s _ y with
    | none => exact (ind_neg (not_not.2 rfl)).le.trans zero_le
    | some σ =>
      rw [Option.elim_some, law_pure, mean_pure]
      exact ind_mono fun _ => Proof.delivered_of h2 e
  · exact (mean_ind_le_one _ _).trans (le_add_left (ind_pos all).ge)

variable (b : Bool) (C : Finset (Fin 9)) (plus : SeedEngine.Sets (Fin 9) 4) (within : C ⊆ plus.1) (A : Mat) (msg : Bytes)
theorem beside_capped (H pk lead salt) : ∃ n, Capped n ∧ Keeps ((session b C plus within A msg).signBeside H C pk lead salt) n := by
  have keeps := beside_keeps H C pk (session b C plus within A msg) lead salt (L := 151)
    (fun ν z e => by cases e; exact ⟨Full.shape _ false 0, (Full.last_eq _ false 0).le⟩) (levels_le b C plus within)
  refine ⟨_, capped_flat ?_, keeps⟩
  have e₁ : stepCalls (setup b C plus within A) = 2 + 9 * 406 :=
    (by decide : 2 + Fintype.card (Fin 9) * SeedEngine.parts 28 = 2 + 9 * 406)
  have e₂ : (session b C plus within A msg).y.r.attempts.length = 32 := rfl
  have e₃ : (nine b).N = 9 := rfl
  rw [e₁, e₂, e₃]
  norm_num
end ExactSeeds.Joined.Witness
