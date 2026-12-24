import Common.Ladder.Proof.OracleLaw
/-! # A witness and two controls for the claims on SelfTargetMSIS

At the bound `(q - 1)/2` every vector is short. There a solver that calls nothing wins the game with two hash calls for
sure, so the solver that the reduction makes of it wins the published game almost surely. A solver of the published
game that does not call its oracle wins with at most the largest mass of a challenge, at any bound. The two
distributions of challenges are not equal, so their distance needs a term. -/
noncomputable section
namespace Common.Ladder
open Classical Function
open scoped ENNReal

def lazySolver (_ : Rho × Mat) (_ : Vec 6 Fq) : P World.Target := pure (List.replicate 64 0, 0, 0)
def Wins : Prop := World.rom.stmsis 4190208 4190208 lazySolver = 1 ∧
  1 - 4 / 2 ^ 384 ≤ stmsisOne ballLaw 4190208 (toOne lazySolver)
def Guessing : Prop := ∀ (κ : PMF (Fin 256 → ℤ)) (ε : ℝ) ζ B, 0 ≤ ε → (∀ c, κ c ≤ .ofReal ε) →
  (∀ A t, (B A t).Calls (fun _ => true) 0) → stmsisOne κ ζ B ≤ ε
def Unequal : Prop := ballLaw ≠ uniformBall

theorem size_half {n : ℕ} (v : Vec n Fq) : size (centred v) ≤ 4190208 := size_le_iff.2 fun i => by
  have := ZMod.natAbs_valMinAbs_le (v i); simpa [q, centred] using this
theorem wins : Wins := by
  have h : World.rom.stmsis 4190208 4190208 lazySolver = 1 := by
    have : World.rom.stmsis 4190208 4190208 lazySolver = (Env.random fun _ : Bytes => unif Out).Pr
        (sample (unif (Rho × Mat)) >>= fun a => sample (unif (Vec 6 Fq)) >>= fun t =>
          Solved 4190208 a.2 t <$> core (lazySolver a t)) := by
      simp only [core, map_bind, map_pure]; rfl
    rw [this, pr_random, win_eq_one, ENNReal.toReal_one]
    intro r hr
    simp only [lawWith_map, core, lazySolver, pure_bind, lawWith_bind, lawWith_pure,
      PMF.mem_support_bind_iff, PMF.mem_support_map_iff, PMF.mem_support_pure_iff] at hr
    obtain ⟨a, -, t, -, _, ⟨b, -, rfl⟩, rfl⟩ := hr
    exact ⟨List.length_replicate, size_half _, size_half _⟩
  refine ⟨h, ?_⟩
  have := (oneOracle 4190208 0 lazySolver (by norm_num) fun _ _ => trivial).1
  rw [h] at this
  have e : (((0 : ℕ) : ℝ) + 2) ^ 2 = 4 := by norm_num
  rw [e] at this; linarith
theorem guessing : Guessing := by
  intro κ ε ζ B hε hκ hB
  rw [stmsisOne, pr_one]
  refine ENNReal.toReal_le_of_le_ofReal hε ?_
  rw [win_sample_bind]
  refine mean_le _ fun A _ => ?_
  rw [win_sample_bind]
  refine mean_le _ fun t _ => ?_
  obtain ⟨ν, hν⟩ := exists_sample (hB A t)
  rw [win, (hν.left _ _ _ _), ← win, win_sample_bind]
  refine mean_le _ fun ⟨mu, u, z, c⟩ _ => ?_
  rw [win_bind, lawWith_call, oneHost_none _ rfl]
  refine (mean_map κ _ _).trans_le (le_trans (mean_mono _ fun c' _ => ?_) ((mean_ind_eq κ c).trans_le (hκ c)))
  rw [win_pure]
  exact ind_mono fun h => h.2.2.2
theorem unequal : Unequal := fun h => by
  have z : sampleInBall (fun _ => 255) = 0 := by decide +kernel
  have h1 : (0 : Fin 256 → ℤ) ∈ ballLaw.support := (PMF.mem_support_map_iff _ _ _).2 ⟨_, by simp, z⟩
  have h2 : (0 : Fin 256 → ℤ) ∉ Ball := by simp [Ball]
  have h3 : Ball.Nonempty := ⟨sampleInBall 0, by
    simp only [Ball, Finset.mem_filter, Fintype.mem_piFinset]; decide +kernel⟩
  have key : ∀ (s : Finset (Fin 256 → ℤ)) (hs : s.Nonempty) (x), x ∉ s →
      x ∉ (if h : s.Nonempty then PMF.uniformOfFinset s h else pure 0).support := fun s hs x hx hm => by
    rw [dif_pos hs] at hm; exact hx ((PMF.mem_support_uniformOfFinset_iff hs _).1 hm)
  rw [h] at h1
  exact key Ball h3 0 h2 h1
end Common.Ladder
