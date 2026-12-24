import Common.Ladder.Statement.Plant
import Common.Ladder.Proof.Shifts
import Common.Ladder.Proof.LowPart
import Common.Tools.StatDistBind
/-! # Planting one target in all keys: the game -/
noncomputable section
namespace Common.Ladder
open Classical Finset Function
open scoped ENNReal BigOperators
variable {W : World} {N : ℕ}

theorem mean_unif_ofReal {α : Type} [Fintype α] [Nonempty α] {f : α → ℝ} (h0 : ∀ a, 0 ≤ f a) :
    mean (unif α) (fun a => .ofReal (f a)) = .ofReal (𝔼 a, f a) := by
  rw [mean_unif, expect_eq_sum_div_card, card_univ, ENNReal.ofReal_div_of_pos (by exact_mod_cast Fintype.card_pos),
    ENNReal.ofReal_natCast, ENNReal.ofReal_sum_of_nonneg fun a _ => h0 a]
theorem plantGap_nonneg (A : Mat) : 0 ≤ plantGap A := expect_nonneg fun _ _ => statDist_nonneg _ _
theorem plantGap_le_one (A : Mat) : plantGap A ≤ 1 := expect_le univ_nonempty fun _ _ => statDist_le_one _ _
theorem size_wideShift {g : Vec 5 ℤ} (hg : g ∈ wideShift.support) : size g ≤ 4089 :=
  Ladder.size_le_iff.2 fun i => by have := boxInt_range hg i; omega

/-- Uniform keys against planted keys, for one matrix. -/
theorem uniform_le_planted (A : Mat) (φ : (Fin N → Vec 6 Fq) → ℝ≥0∞) (h1 : ∀ k, φ k ≤ 1) :
    mean (each N fun _ => unif (Vec 6 Fq)) φ ≤
      mean (unif (Vec 6 Fq)) (fun t => mean (each N fun _ => wideShift.bind (plantedKey A t)) φ) +
        N * .ofReal (plantGap A) := by
  rw [plantGap, ← mean_unif_ofReal fun _ => statDist_nonneg _ _, ← mean_mul, ← mean_add]
  refine le_mean _ fun t _ => (mean_le_add_excess _ _ h1).trans (add_le_add le_rfl ((excess_each N _ _).trans_eq ?_))
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ofReal_statDist, excess_comm]

/-- A forgery under a planted key solves the instance of the target. -/
theorem planted_le (hW : W.Consistent) (ω : ℕ) (B : ManyOnly W N) (a : Rho × Mat) (t : Vec 6 Fq) (st : W.env.σ) :
    mean (each N fun _ => wideShift.bind (plantedKey a.2 t))
        (fun k => win W.env.answer (forgesAny (fun _ => True) ω B a k) st) ≤
      win W.env.answer (toStmsisPlant B a t >>= fun r => challengeOf W.hash r.1 r.2.1 >>= fun c =>
        pure (r.1.length = 64 ∧ size (centred r.2.2) ≤ 724481 ∧ size (centred
          ((fun k => (523776 * (r.2.1 k).val : Fq)) - (a.2.app r.2.2 - scale c.2 t))) ≤ 724481)) st := by
  rw [each_bind (fun _ => wideShift) fun _ => plantedKey a.2 t, mean_bind]
  simp only [toStmsisPlant, forgesAny, bind_assoc, pure_bind, win_sample_bind]
  refine mean_mono _ fun g hg => mean_mono _ fun k hk => win_bind_mono _ _ _ fun f _ => ?_
  have hg := size_wideShift (each_support hg f.1.1)
  have hk : high (k f.1.1) = high (t + a.2.app (modq (g f.1.1))) := high_refill (each_support hk f.1.1)
  refine accepts_le hW ω _ _ _ _ _ (fun mu w1 c' c => mu.length = 64 ∧
    size (centred (f.1.2.2.z - scale c' (modq (g f.1.1)))) ≤ 724481 ∧ size (centred ((fun k => (523776 * (w1 k).val : Fq)) -
      (a.2.app (f.1.2.2.z - scale c' (modq (g f.1.1))) - scale c t))) ≤ 724481) fun mu o hmu hz _ => ⟨hmu, ?_, ?_⟩
  · exact (Ladder.size_sub _ _).trans ((Nat.add_le_add (Nat.le_of_lt_succ hz) (size_scale_modq o _)).trans (by omega))
  · have e := solves a (t + a.2.app (modq (g f.1.1))) f.1.2.2 o
    rw [Ladder.app_sub, app_scale, sub_sub, add_comm, ← Ladder.scale_add]
    simpa only [PK.of, hk] using e

theorem plantedAll : Planted := fun W N ω B hW => by
  have fin : mean (W.env.law W.matrix) (fun a => ENNReal.ofReal (plantGap a.2)) ≠ ⊤ :=
    mean_ne_top _ fun a => ENNReal.ofReal_le_one.2 (plantGap_le_one _)
  unfold uniformKeys World.stmsis65 World.stmsis World.Pr World.plantLoss Env.Pr
  rw [← ENNReal.toReal_natCast, ← ENNReal.toReal_mul]
  refine toReal_le_add (law_ne_top _ _) (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) fin) ?_
  rw [law_true, law_true, Env.law, mean_bind, ← mean_mul]
  refine le_trans (mean_mono W.env.start (g := fun s => win W.env.answer _ s) fun s _ => ?_) (mean_add _ _ _).le
  rw [win_bind, win_bind, mean_map, ← mean_mul]
  refine le_trans (mean_mono (lawWith W.env.answer W.matrix s) (g := fun r => win W.env.answer _ r.2) fun r _ => ?_)
    (mean_add _ _ _).le
  rw [win_sample_bind, win_sample_bind]
  exact (uniform_le_planted r.1.2 _ fun _ => win_le_one _ _ _).trans
    (add_le_add (mean_mono _ fun t _ => planted_le hW ω B r.1 t r.2) le_rfl)

theorem plantLoss_unif {W : World} (e : W.env.law W.matrix = unif (Rho × Mat)) : World.plantLoss W = 𝔼 A, plantGap A := by
  rw [World.plantLoss, e, ← mean_map (unif (Rho × Mat)) Prod.snd fun A => ENNReal.ofReal (plantGap A), unif_snd,
    mean_unif_ofReal plantGap_nonneg, ENNReal.toReal_ofReal (expect_nonneg fun _ _ => plantGap_nonneg _)]
theorem law_sample' {Q α : Type} {R : Q → Type} (E : Env Q R) (p : PMF α) : E.law (sample p) = p := by
  simp only [Env.law, lawWith_sample, PMF.map_comp]
  exact (congrArg _ (funext fun _ => PMF.map_id p)).trans (PMF.bind_const _ _)
theorem plantedSize_of (h : 𝔼 A, plantGap A ≤ 1 / 2 ^ 190) : PlantedSize := by
  refine ⟨h, (plantLoss_unif (law_sample' _ _)).trans_le h, fun Z V ν => (plantLoss_unif (law_sample' _ _)).trans_le h,
    fun H E => ?_⟩
  have e : (World.plain H E).env.law (World.plain H E).matrix = (unif Rho).map fun rho => (rho, E rho) :=
    ((Same.sample_map (unif Rho) (fun rho => (rho, E rho)) pure).symm.law _).trans
      ((congrArg _ (bind_pure _)).trans (law_sample' _ _))
  rw [World.plantLoss, e, mean_map, mean_unif_ofReal fun _ => plantGap_nonneg _,
    ENNReal.toReal_ofReal (expect_nonneg fun _ _ => plantGap_nonneg _)]
end Common.Ladder
