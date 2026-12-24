import Quantum.Lift.Statement.OneOracle
import Quantum.Lift.Proof.Label
import Common.Ladder.Proof.OracleLaw
/-! # FIPS 204's two steps meet the premises, and the two games are the two forms of SelfTargetMSIS -/
noncomputable section
namespace Quantum.Lifting
open Classical Common Common.Ladder Common.Challenge Finset
open scoped ENNReal
attribute [local irreducible] Ball Common.sampleInBall
variable (rank : ℕ → Fin 256 → ℤ)

theorem short_head (o : Out) : (fips rank).short ((fips rank).head o) = take 48 o := by
  refine List.ext_getElem (List.length_ofFn.trans (take_len o).symm) fun i h₁ h₂ => ?_
  simp only [fips, TwoStep.head, take, List.getElem_ofFn, List.getElem_take]
  rfl
theorem name_named {a : World.Target} (h : a.1.length = 64) : (fips rank).name (named a) = some (a.1, spread a.2.1) := by
  simp only [fips, named, parse_append h, Option.map_some]
theorem fips_apart : (fips rank).Apart where
  short := List.ofFn_injective
  name x x' m h h' := by
    obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 h
    obtain ⟨y', hy', e⟩ := Option.map_eq_some_iff.1 h'
    rw [(parse_spec hy).2, (parse_spec hy').2, (Prod.mk.inj e).1, spread_inj (Prod.mk.inj e).2]
  none y := by
    cases e : parse (List.ofFn y) with
    | none => exact congrArg (Option.map _) e
    | some z => exact absurd (parse_len e) (by simp)
theorem card_Ball_le : #Ball * (2 ^ 158 + 1) ≤ 256 ^ 48 := by
  rw [card_Ball, Nat.choose_eq_descFactorial_div_factorial]; decide +kernel
theorem ball_ge (c : Fin 256 → ℤ) : (1 - 1 / 2 ^ 400) * (uniformBall c).toReal ≤ (ballLaw c).toReal := by
  rw [uniformBall_eq]
  by_cases hc : c ∈ Ball
  · have hb0 : (#Ball : ℝ≥0∞) ≠ 0 := by exact_mod_cast Ball_nonempty.card_pos.ne'
    have h1 : Common.mean (unif Out) (fun o => ind (Suffices o ∧ sampleInBall o = c)) =
        (Common.mean (unif Out) fun o => ind (Suffices o)) * (#Ball : ℝ≥0∞)⁻¹ := by
      rw [← mass_suffices hc, mul_assoc, ENNReal.mul_inv_cancel hb0 (by simp), mul_one]
    have h2 : 1 - 1 / 2 ^ 400 ≤ Common.mean (unif Out) fun o => ind (Suffices o) :=
      tsub_le_iff_right.2 ((mean_ind_add_not _ _).ge.trans (add_le_add le_rfl runs_out))
    have h3 : (1 - 1 / 2 ^ 400) * (#Ball : ℝ≥0∞)⁻¹ ≤ ballLaw c := by
      rw [ballLaw_apply]
      exact ((mul_le_mul_left h2 _).trans h1.ge).trans (mean_mono _ fun _ _ => ind_mono And.right)
    have := ENNReal.toReal_mono (ballLaw.apply_ne_top c) h3
    rw [ENNReal.toReal_mul, ENNReal.toReal_sub_of_le (by rw [one_div]; exact ENNReal.inv_le_one.2 (one_le_pow₀ one_le_two)) (by simp)] at this
    rw [PMF.uniformOfFinset_apply_of_mem _ hc]
    simpa using this
  · rw [PMF.uniformOfFinset_apply_of_notMem _ hc]; simp
theorem fips_near (bij : Set.BijOn rank (Set.Iio #Ball) Ball) : (fips rank).Near uniformBall (1 / 2 ^ 400) (1 / 2 ^ 158) where
  ε0 := by positivity
  ε1 := (div_lt_one (by positivity)).2 (one_lt_pow₀ one_lt_two (by simp))
  δ0 := by positivity
  ball := ball_ge
  label c := by
    have b : (#Ball : ℝ) * (2 ^ 158 + 1) ≤ (256 ^ 48 : ℕ) := by exact_mod_cast card_Ball_le
    rw [uniformBall_eq]
    exact TwoStep.label_near finFunctionFinEquiv Ball_nonempty bij (le_trans (Nat.le_mul_of_pos_right _ (by positivity)) card_Ball_le)
      (by rw [one_div, ← div_eq_inv_mul, le_div_iff₀ (by positivity)]; linarith) c
variable (ζ : ℕ) (B : Rho × Mat → Vec 6 Fq → P World.Target)
theorem tie_two (hζ : 1 ≤ ζ) : World.rom.stmsis ζ ζ B = (fips rank).two named (unif _) (good ζ) (seeded B) := by
  have e (A : Mat) (t : Vec 6 Fq) (p : P World.Target) : Solved ζ A (-t) <$> core p = p >>= fun a => call (named a) >>= fun o =>
      call ((fips rank).short ((fips rank).head o)) >>= fun o' =>
        pure (((fips rank).name (named a)).isSome ∧ good ζ (A, t) a ((fips rank).ball o')) := by
    simp only [core, challengeOf, map_bind, map_pure, bind_assoc, pure_bind, short_head]
    refine congrArg (p >>= ·) (funext fun a => congrArg (_ >>= ·) (funext fun o => congrArg (_ >>= ·) (funext fun o' =>
      congrArg pure (propext ⟨fun h => ⟨by rw [name_named rank h.1]; rfl, h.1, ?_, h.2.1, ?_⟩, fun h => ⟨h.2.1, h.2.2.2.1, ?_⟩⟩))))
    · have := h.2.2; rwa [scale_neg, sub_neg_eq_add] at this
    · exact size_le_iff.2 fun k => (natAbs_sampleInBall_le _ k).trans hζ
    · rw [scale_neg, sub_neg_eq_add]; exact h.2.2.1
  have : World.rom.stmsis ζ ζ B = (Env.random fun _ : Bytes => unif Out).Pr
      (sample (unif (Rho × Mat)) >>= fun a => sample (unif (Vec 6 Fq)) >>= fun t => Solved ζ a.2 t <$> core (B a t)) := by
    simp only [core, map_bind, map_pure]; rfl
  rw [this, TwoStep.two, pr_random, pr_random, win_sample_bind, win_sample_bind]
  simp only [seeded, TwoStep.verdict, bind_assoc, win_sample_bind]
  refine congrArg _ (((mean_unif_prod _).trans ((mean_comm ..).trans (congrArg _ (funext fun A => ?_)))).trans (mean_unif_prod _).symm)
  refine (mean_comm ..).trans ?_
  simp only [← e]
  exact (mean_unif_equiv (Equiv.neg _) fun t => Common.mean (unif Rho) fun rho =>
    win (randomHost fun _ : Bytes => unif Out) (Solved ζ A t <$> core (B (rho, A) t)) fun _ => none).symm
theorem tie_one {K : Type} [Fintype K] [Nonempty K] (E : K → Equiv.Perm Seed) (κ : PMF (Fin 256 → ℤ)) :
    (fips rank).one named (unif _) (good ζ) κ (((fips rank).merge named E).run (seeded B)) ≤ stmsisOne κ ζ (toOneQ rank E B) := by
  rw [TwoStep.one, stmsisOne, pr_random, pr_random, win_sample_bind, win_sample_bind]
  simp only [win_sample_bind]
  refine ENNReal.toReal_mono (mean_ne_top _ fun _ => mean_le_one _ fun _ => win_le_one ..) ((mean_unif_prod _).trans_le
    (mean_mono _ fun A _ => mean_mono _ fun t _ => ?_))
  simp only [toOneQ, bind_assoc, pure_bind, win_bind _ (Layer.run ..)]
  refine ENNReal.tsum_le_tsum fun r => mul_le_mul_right ?_ _
  obtain ⟨⟨⟨mu, w1, z⟩, c⟩, T⟩ := r
  by_cases h : mu.length = 64
  · rw [name_named rank (a := (mu, w1, z)) h]
    simp only [good, h, true_and, and_assoc, show spread w1 - (A.app z + scale c t) + A.app z + scale c t = spread w1 by abel]
    exact le_rfl
  · split
    · simp only [good, h, false_and, win_bind, win_pure, if_false, mul_zero, tsum_zero, zero_le]
    · simp only [win_pure, if_false, zero_le]
end Quantum.Lifting
