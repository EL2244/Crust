import Moulin.Proof.Engine.RunStop
import MoulinUnaided.Carries.Proof.Engine.RunLost
import MoulinUnaided.Carries.Proof.Engine.RunWatch
open Common Shared.Circuit.Stock Moulin.Base
noncomputable section
namespace Moulin.Engine
open Classical Finset
open scoped ENNReal
variable {G : Setup} {F : Face G} {α : Type} {H : Bytes → Out} {U : Upper F} {ρ : Rules G} {s : Crs G}
  {π : Trapdoor G} {event : α → U.σ → Prop}
theorem real_le_hybridC (hS : SoundnessC) (hG : G.Ok) (hρ : ρ.Ok) {base coins takes} {lay} (hU : IdealRules H U base coins takes lay)
    (he : ∀ f w c, event f (coins w c) ↔ event f w) (hs : (s.withTrapdoor π).Rings) (A : Att F α) (u : U.σ) :
    earnsC H U ρ (s.withTrapdoor π) (realC ρ (s.withTrapdoor π)) (fun f _ u => if event f u then 1 else 0) A .empty u ≤
      earnsC H U ρ (s.withTrapdoor π) (hybridC ρ (s.withTrapdoor π) π 0) (fun f _ u => if event f u then 1 else 0) A .empty u +
      ((if s.Binding then 0 else 1) + ρ.nb * (pow2 (-130.74) + long false s)) + if ∀ r, π.Short (G.on r) then 0 else 1 := by
  have h1 : earnsC H U ρ (s.withTrapdoor π) (realC ρ (s.withTrapdoor π)) (fun f _ u => if event f u then 1 else 0) A .empty u ≤ 1 :=
    earns_le_oneC _ _ _ _ _ _ (fun _ _ _ => by split_ifs <;> simp) _ _ _
  split_ifs with hb hπ
  · rw [zero_add, add_zero]
    refine (real_le_watchedC (π := π) hU he A u).trans ((watched_leC A u).trans (add_le_add le_rfl ?_))
    refine (sum_le_card_nsmul _ _ _ fun i _ => lost_leC hS hG hρ hs hb hπ i A u).trans ?_
    rw [card_range, nsmul_eq_mul]; rfl
  · exact le_add_left h1
  all_goals exact le_add_right (le_add_left (le_add_right h1))
theorem stopsC (hS : SoundnessC) (hK : Kernels) (hR : Rows) (hT : Tails) : StopsC := by
  rintro G F α H ρ 𝒜 U event ⟨hG, hρ, base, coins, takes, hU, he⟩
  have h1 (μ) : mean (lawH 0 crs) (onPlantC H U ρ 𝒜 μ fun f _ u => if event f u then 1 else 0) ≤ 1 :=
    mean_le_one _ fun _ => mean_le_one _ fun _ => mean_le_one _ fun _ =>
      earns_le_oneC _ _ _ _ _ _ (fun _ _ _ => by split_ifs <;> simp) _ _ _
  have h2 : mean (lawH 0 crs) (onPlantC H U ρ 𝒜 (fun s _ => realC ρ s) fun f _ u => if event f u then 1 else 0) ≤
      mean (lawH 0 crs) (onPlantC H U ρ 𝒜 (fun s π => hybridC ρ s π 0) fun f _ u => if event f u then 1 else 0) +
      (1 / 2 ^ 93000 + ρ.nb * pow2 (-130.7)) + G.n / 2 ^ 295 := by
    calc _ ≤ mean (lawH 0 crs) fun s => onPlantC H U ρ 𝒜 (fun s π => hybridC ρ s π 0)
          (fun f _ u => if event f u then 1 else 0) s + ((if s.Binding then 0 else 1) + ρ.nb * (pow2 (-130.74) + long false s)) +
          G.n / 2 ^ 295 := mean_mono _ fun s hs => ?_
      _ ≤ _ := ?_
    · refine (mean_mono _ fun r _ => mean_mono _ fun π hπ =>
        real_le_hybridC hS hG hρ hU he (rings_planted (rings_string hs) hπ) _ r.2).trans ?_
      simp only [mean_add, mean_const]
      exact add_le_add le_rfl (hR G hG)
    · simp only [mean_add, mean_const, mean_mul]
      refine add_le_add (add_le_add le_rfl (add_le_add (hK G) (mul_le_mul_right ?_ _))) le_rfl
      exact (add_le_add le_rfl ((hT G).1 false)).trans sound_tail_le
  have h3 (n : ℕ) : (2 : ℝ≥0∞) ^ n ≠ 0 := pow_ne_zero _ two_ne_zero
  have h4 : (1 / 2 ^ 93000 : ℝ≥0∞) ≠ ⊤ := ENNReal.div_ne_top ENNReal.one_ne_top (h3 _)
  have h5 : (ρ.nb * pow2 (-130.7) : ℝ≥0∞) ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.ofReal_ne_top
  have h6 : (G.n / 2 ^ 295 : ℝ≥0∞) ≠ ⊤ := ENNReal.div_ne_top (ENNReal.natCast_ne_top _) (h3 _)
  have h7 := ne_top_of_le_ne_top ENNReal.one_ne_top (h1 fun s π => hybridC ρ s π 0)
  have h8 := ENNReal.add_ne_top.2 ⟨h4, h5⟩
  have h9 := ENNReal.add_ne_top.2 ⟨h7, h8⟩
  rw [gameAtC, planted_eqC, planted_eqC]
  refine (ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨h9, h6⟩) h2).trans_eq ?_
  rw [ENNReal.toReal_add h9 h6, ENNReal.toReal_add h7 h8, ENNReal.toReal_add h4 h5, ENNReal.toReal_div, ENNReal.toReal_div,
    ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_pow, pow2, ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_natCast, ENNReal.toReal_natCast, ENNReal.toReal_one, ENNReal.toReal_ofNat, soundnessError]
end Moulin.Engine
