import MoulinUnaided.Carries.Proof.Shared.RunLost
import MoulinUnaided.Carries.Proof.Shared.RunWatch
import MoulinUnaided.Proof.Shared.RunStop
open _root_.Common Shared.Circuit.Stock Moulin.Base Moulin.Engine
noncomputable section
namespace MoulinUnaided.Engine.Shared
open Classical Finset
open scoped ENNReal
variable {G : Setup} {F : Face G} {α : Type} {H : Bytes → Out} {U : Upper F} {ρ : Rules G} {ν : Naming G} {s : Crs ν.N}
  {π : Trapdoor ν.N} {event : α → U.σ → Prop}
theorem real_le_hybridC (hS : SoundnessC) (hG : G.Ok) (hν : ν.Ok) (hρ : ρ.Ok) {C : U.σ → U.σ → Prop}
    (hU : Alike H event C) (hs : (s.withTrapdoor π).Rings) (A : Att F α) (u : U.σ) :
    earnsC H U ρ (ν.str (s.withTrapdoor π)) (realC ρ) (fun f _ u => if event f u then 1 else 0) A .empty u ≤
      earnsC H U ρ (ν.str (s.withTrapdoor π)) (hybridC ρ (ν.str (s.withTrapdoor π)) (ν.keys π) 0)
        (fun f _ u => if event f u then 1 else 0) A .empty u +
      ((if s.Binding then 0 else 1) + ρ.nb * (pow2 (-130.74) + long false s)) + if Covered ν π then 0 else 1 := by
  have h1 : earnsC H U ρ (ν.str (s.withTrapdoor π)) (realC ρ) (fun f _ u => if event f u then 1 else 0) A .empty u ≤ 1 :=
    earns_le_oneC _ _ _ _ _ _ (fun _ _ _ => by split_ifs <;> simp) _ _ _
  split_ifs with hb hπ
  · rw [zero_add, add_zero]
    refine (real_le_watchedC (π := ν.keys π) hU A u).trans ((watched_leC A u).trans (add_le_add le_rfl ?_))
    refine (sum_le_card_nsmul _ _ _ fun i _ => lost_leC hS hG hρ (rings_str ν hs) (fun _ => hb) (hπ.planted hν)
      (fun t => (long_names false t).le) i A u).trans ?_
    rw [card_range, nsmul_eq_mul]
  · exact le_add_left h1
  all_goals exact le_add_right (le_add_left (le_add_right h1))
theorem stops_coreC (hS : SoundnessC) (hK : Kernels) (hR : Rows) (hT : Tails) (hν : ν.Ok) (hG : G.Ok) (hρ : ρ.Ok)
    {C : U.σ → U.σ → Prop} (hU : Alike H event C) (𝒜 : Adv F ν α) : plantedC ν H ρ 𝒜 U event (fun _ _ => realC ρ) ≤
      gameAtC ν H ρ 𝒜 U event 0 none false + soundnessError ρ.nb + 128 * #ν.cover / 2 ^ 295 := by
  have h1 (μ) : mean (lawH 0 crs) (onPlantC ν H U ρ 𝒜 μ fun f _ u => if event f u then 1 else 0) ≤ 1 :=
    Moulin.Base.mean_le_one _ fun _ => Moulin.Base.mean_le_one _ fun _ => Moulin.Base.mean_le_one _ fun _ =>
      earns_le_oneC _ _ _ _ _ _ (fun _ _ _ => by split_ifs <;> simp) _ _ _
  have h2 : mean (lawH 0 crs) (onPlantC ν H U ρ 𝒜 (fun _ _ => realC ρ) fun f _ u => if event f u then 1 else 0) ≤
      mean (lawH 0 crs) (onPlantC ν H U ρ 𝒜 (fun s π => hybridC ρ (ν.str s) (ν.keys π) 0)
        fun f _ u => if event f u then 1 else 0) +
      (1 / 2 ^ 93000 + ρ.nb * pow2 (-130.7)) + 128 * #ν.cover / 2 ^ 295 := by
    calc _ ≤ mean (lawH 0 crs) fun s => onPlantC ν H U ρ 𝒜 (fun s π => hybridC ρ (ν.str s) (ν.keys π) 0)
          (fun f _ u => if event f u then 1 else 0) s + ((if s.Binding then 0 else 1) + ρ.nb * (pow2 (-130.74) + long false s)) +
          128 * #ν.cover / 2 ^ 295 := Moulin.Base.mean_mono _ fun s hs => ?_
      _ ≤ _ := ?_
    · refine (Moulin.Base.mean_mono _ fun r _ => Moulin.Base.mean_mono _ fun π hπ =>
        real_le_hybridC hS hG hν hρ hU (rings_planted (rings_string hs) hπ) _ r.2).trans ?_
      simp only [Moulin.Base.mean_add, Moulin.Base.mean_const]
      refine add_le_add le_rfl (le_of_eq_of_le ?_ (hR ν.N ν.cover hν.1))
      exact congrArg _ (funext fun π => if_congr Iff.rfl rfl rfl)
    · simp only [Moulin.Base.mean_add, Moulin.Base.mean_const, Moulin.Base.mean_mul]
      refine add_le_add (add_le_add le_rfl (add_le_add (hK ν.N) (mul_le_mul_right ?_ _))) le_rfl
      exact (add_le_add le_rfl ((hT ν.N).1 false)).trans sound_tail_le
  have h3 (n : ℕ) : (2 : ℝ≥0∞) ^ n ≠ 0 := pow_ne_zero _ two_ne_zero
  have h4 : (1 / 2 ^ 93000 : ℝ≥0∞) ≠ ⊤ := ENNReal.div_ne_top ENNReal.one_ne_top (h3 _)
  have h5 : (ρ.nb * pow2 (-130.7) : ℝ≥0∞) ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.ofReal_ne_top
  have h6 : (128 * #ν.cover / 2 ^ 295 : ℝ≥0∞) ≠ ⊤ :=
    ENNReal.div_ne_top (ENNReal.mul_ne_top ENNReal.ofNat_ne_top (ENNReal.natCast_ne_top _)) (h3 _)
  have h7 := ne_top_of_le_ne_top ENNReal.one_ne_top (h1 fun s π => hybridC ρ (ν.str s) (ν.keys π) 0)
  have h8 := ENNReal.add_ne_top.2 ⟨h4, h5⟩
  have h9 := ENNReal.add_ne_top.2 ⟨h7, h8⟩
  rw [gameAtC, planted_eqC, planted_eqC]
  refine (ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨h9, h6⟩) h2).trans_eq ?_
  rw [ENNReal.toReal_add h9 h6, ENNReal.toReal_add h7 h8, ENNReal.toReal_add h4 h5, ENNReal.toReal_div, ENNReal.toReal_div,
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_pow, pow2, ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_natCast, ENNReal.toReal_natCast, ENNReal.toReal_one, ENNReal.toReal_ofNat, ENNReal.toReal_ofNat, soundnessError]
theorem stopsC (hS : SoundnessC) (hK : Kernels) (hR : Rows) (hT : Tails) : StopsC :=
  fun _ _ _ _ _ _ 𝒜 _ _ ⟨hν, hG, hρ, _, _, _, hU, he⟩ => stops_coreC hS hK hR hT hν hG hρ (alike_of_lawful hU he) 𝒜
end MoulinUnaided.Engine.Shared
