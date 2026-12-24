import Ml87.Glaze.Moulin.Proof.Engine.RunStop
import Ml87.Glaze.Moulin.Proof.Engine.Tail
import Ml87.Glaze.MoulinUnaided.Proof.Shared.RunLost
-- A copy of `MoulinUnaided.Proof.Shared.RunStop`, cut to what is used here, with no constant changed.
open _root_.Common Shared.Circuit.Stock Moulin.Base Moulin.Engine
noncomputable section
namespace MoulinUnaided.Engine.Shared
open Classical Finset
open scoped ENNReal
variable {G : Setup} {F : Face G} {α : Type} {H : Bytes → Out} {U : Upper F} {ρ : Rules G} {ν : Naming G} {s : Crs ν.N}
  {π : Trapdoor ν.N} {event : α → U.σ → Prop}
variable (ν π) in
def Covered : Prop := (∀ c g e, In 16 ((π c g).1 e) ∧ In 16 ((π c g).2 e)) ∧ ∀ B ∈ ν.cover, ∀ g,
  ∑ c ∈ B, (len2 (π c g).1 + len2 (π c g).2) ≤ 4050 ^ 2
theorem Covered.planted (hν : ν.Ok) (h : Covered ν π) : Planted (ν.str (s.withTrapdoor π)) (ν.keys π) := fun t ht => by
  obtain ⟨h1, h2, -, B, hB, h3⟩ := hν.2 t ht
  have h0 {ι : Type} [Fintype ι] (v : ι → O) : 0 ≤ len2 v := sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  refine ⟨⟨fun c => h.1 _, fun g => le_trans ?_ (h.2 B hB g)⟩, fun c hc g i => ?_⟩
  · rw [show ∑ c ∈ t.old ∩ G.C, (len2 (ν.keys π t c g).1 + len2 (ν.keys π t c g).2) =
        ∑ n ∈ (t.old ∩ G.C).image (ν.name t), (len2 (π n g).1 + len2 (π n g).2) from
      (sum_image (f := fun n => len2 (π n g).1 + len2 (π n g).2) (h1.mono (coe_subset.2 inter_subset_left))).symm]
    exact sum_le_sum_of_subset_of_nonneg (image_subset_iff.2 h3) fun _ _ _ => add_nonneg (h0 _) (h0 _)
  · have := (ν.name t c).isLt; have := g.isLt
    have h32 : 32 * (ν.name t c).val + g.val < 32 * ν.N.n := by omega
    simp only [Naming.str, Naming.keys, Crs.withTrapdoor, h2 c hc, h32, and_self, if_true]
theorem long_names (exact : Bool) (t : Moulin.Engine.Task G) : long exact (ν.str (s.withTrapdoor π) t) = long exact s := by
  rw [Tail.long_eq, Tail.long_eq]; rfl
theorem real_le_hybrid (hS : Soundness) (hG : G.Ok) (hν : ν.Ok) (hρ : ρ.Ok) {C : U.σ → U.σ → Prop}
    (hU : Alike H event C) (hs : (s.withTrapdoor π).Rings) (A : Att F α) (u : U.σ) :
    earns H U ρ (ν.str (s.withTrapdoor π)) (real ρ) (fun f _ u => if event f u then 1 else 0) A .empty u ≤
      earns H U ρ (ν.str (s.withTrapdoor π)) (hybrid ρ (ν.str (s.withTrapdoor π)) (ν.keys π) 0)
        (fun f _ u => if event f u then 1 else 0) A .empty u +
      ((if s.Binding then 0 else 1) + ρ.nb * (pow2 (-130.74) + long false s)) + if Covered ν π then 0 else 1 := by
  have h1 : earns H U ρ (ν.str (s.withTrapdoor π)) (real ρ) (fun f _ u => if event f u then 1 else 0) A .empty u ≤ 1 :=
    earns_le_one _ _ _ _ _ _ (fun _ _ _ => by split_ifs <;> simp) _ _ _
  split_ifs with hb hπ
  · rw [zero_add, add_zero]
    refine (real_le_watched (π := ν.keys π) hU A u).trans ((watched_le A u).trans (add_le_add le_rfl ?_))
    refine (sum_le_card_nsmul _ _ _ fun i _ => lost_le hS hG hρ (rings_str ν hs) (fun _ => hb) (hπ.planted hν)
      (fun t => (long_names false t).le) i A u).trans ?_
    rw [card_range, nsmul_eq_mul]
  · exact le_add_left h1
  all_goals exact le_add_right (le_add_left (le_add_right h1))
theorem stops_core (hS : Soundness) (hK : Kernels) (hR : Rows) (hT : Tails) (hν : ν.Ok) (hG : G.Ok) (hρ : ρ.Ok)
    {C : U.σ → U.σ → Prop} (hU : Alike H event C) (𝒜 : Adv F ν α) : planted ν H ρ 𝒜 U event (fun _ _ => real ρ) ≤
      gameAt ν H ρ 𝒜 U event 0 none false + soundnessError ρ.nb + 128 * #ν.cover / 2 ^ 295 := by
  have h1 (μ) : mean (lawH 0 crs) (onPlant ν H U ρ 𝒜 μ fun f _ u => if event f u then 1 else 0) ≤ 1 :=
    Moulin.Base.mean_le_one _ fun _ => Moulin.Base.mean_le_one _ fun _ => Moulin.Base.mean_le_one _ fun _ =>
      earns_le_one _ _ _ _ _ _ (fun _ _ _ => by split_ifs <;> simp) _ _ _
  have h2 : mean (lawH 0 crs) (onPlant ν H U ρ 𝒜 (fun _ _ => real ρ) fun f _ u => if event f u then 1 else 0) ≤
      mean (lawH 0 crs) (onPlant ν H U ρ 𝒜 (fun s π => hybrid ρ (ν.str s) (ν.keys π) 0)
        fun f _ u => if event f u then 1 else 0) +
      (1 / 2 ^ 93000 + ρ.nb * pow2 (-130.7)) + 128 * #ν.cover / 2 ^ 295 := by
    calc _ ≤ mean (lawH 0 crs) fun s => onPlant ν H U ρ 𝒜 (fun s π => hybrid ρ (ν.str s) (ν.keys π) 0)
          (fun f _ u => if event f u then 1 else 0) s + ((if s.Binding then 0 else 1) + ρ.nb * (pow2 (-130.74) + long false s)) +
          128 * #ν.cover / 2 ^ 295 := Moulin.Base.mean_mono _ fun s hs => ?_
      _ ≤ _ := ?_
    · refine (Moulin.Base.mean_mono _ fun r _ => Moulin.Base.mean_mono _ fun π hπ =>
        real_le_hybrid hS hG hν hρ hU (rings_planted (rings_string hs) hπ) _ r.2).trans ?_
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
  have h7 := ne_top_of_le_ne_top ENNReal.one_ne_top (h1 fun s π => hybrid ρ (ν.str s) (ν.keys π) 0)
  have h8 := ENNReal.add_ne_top.2 ⟨h4, h5⟩
  have h9 := ENNReal.add_ne_top.2 ⟨h7, h8⟩
  rw [gameAt, planted_eq, planted_eq]
  refine (ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨h9, h6⟩) h2).trans_eq ?_
  rw [ENNReal.toReal_add h9 h6, ENNReal.toReal_add h7 h8, ENNReal.toReal_add h4 h5, ENNReal.toReal_div, ENNReal.toReal_div,
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_pow, pow2, ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_natCast, ENNReal.toReal_natCast, ENNReal.toReal_one, ENNReal.toReal_ofNat, ENNReal.toReal_ofNat, soundnessError]
theorem stops (hS : Soundness) (hK : Kernels) (hR : Rows) (hT : Tails) : Stops :=
  fun _ _ _ _ _ _ 𝒜 _ _ ⟨hν, hG, hρ, _, _, _, hU, he⟩ => stops_core hS hK hR hT hν hG hρ (alike_of_lawful hU he) 𝒜
end MoulinUnaided.Engine.Shared
