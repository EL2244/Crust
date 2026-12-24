import Block.Engine.Proof.EndLaw
import Block.Engine.Proof.EndRel
import Moulin.Proof.Engine.EndJoin
open Common Moulin.Base
noncomputable section
namespace MoulinBlock.Engine
export Moulin.Engine (End.lawM_true End.lwe_nonneg End.mean_add_const End.mem_eltP End.mem_familyP End.there_back
  End.twice)
end MoulinBlock.Engine
namespace MoulinBlock.Engine.End
open Classical Finset
open _root_.Common (each)
open scoped ENNReal
variable {G : Setup} {F : Face G} {α β ι : Type}

theorem rings {s : Crs G} (h : s ∈ (stringP G).support) : s.Rings := by
  simp only [stringP, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at h
  obtain ⟨_, -, _, -, _, -, _, -, _, -, Ae, hA, W, hW, rfl⟩ := h
  exact ⟨fun i e => mem_eltP (mem_familyP (mem_familyP hA i) e),
    fun j g e => mem_eltP (mem_familyP (mem_familyP (mem_familyP hW j) g) e)⟩

variable {H : Bytes → Out} {ρ : Rules G} {𝒜 : Adv F α} {U : Upper F} {event : α → U.σ → Prop}
theorem won_le (hI : Isolates) (hs : Setting H ρ U event) (i back) {own own' : Code G} {c ε : ℝ} (hc : 0 ≤ c)
    (hε : 0 ≤ ε) {e : Crs G → ℝ≥0∞} (he : ∀ (s : Crs G) π, e (s.withTrapdoor π) = e s) (hm : mean (stringP G) e ≤ .ofReal ε)
    (h : ∀ (D : Scene G) j, D.Ok j → Dom (.ofReal c) (e D.s) (D.run j own) (D.run j own')) :
    won H ρ 𝒜 U event i back own ≤ c * won H ρ 𝒜 U event i back own' + ε := by
  unfold won PrM
  rw [← ENNReal.toReal_ofReal hc, ← ENNReal.toReal_ofReal hε, ← ENNReal.toReal_mul]
  rw [← ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (PMF.apply_ne_top _ _)) ENNReal.ofReal_ne_top]
  refine ENNReal.toReal_mono (ENNReal.add_ne_top.2
    ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top (PMF.apply_ne_top _ _), ENNReal.ofReal_ne_top⟩) (le_trans ?_ (add_le_add le_rfl hm))
  rw [lawM_true, lawM_true, lawM_string, ← mean_mul, ← mean_add]
  refine mean_mono _ fun s hs' => ?_
  obtain ⟨σ, pre, hub, g, hg, hp, law⟩ := hI G F α H ρ 𝒜 U event hs i back s (rings hs')
  rw [law, law, ← mean_mul, mean_add_const]
  refine mean_mono _ ?_
  rintro (_ | y) hy
  · exact zero_le
  · obtain ⟨ok, π, hπ⟩ := hp y hy
    have := h y.1 y.2.1 ok σ hub y.2.2 g hg
    rwa [hπ, he] at this
variable (H ρ 𝒜 U event) in
def hops (i : ℕ) (back : Bool) : ℝ := lwe H 1 Q 1 3 (toCk ρ 𝒜 U event i back) +
  ∑ j ∈ univ \ G.C, lwe H 16 Q0 6 38 (toRk ρ 𝒜 U event i back j) + lwe H 1 Q 1 1 (toUk ρ 𝒜 U event i back) +
  lwe H 1 Q 1 657 (toSk ρ 𝒜 U event i back)
theorem hops_nonneg (i back) : 0 ≤ hops H ρ 𝒜 U event i back :=
  add_nonneg (add_nonneg (add_nonneg (lwe_nonneg ..) (sum_nonneg fun _ _ => lwe_nonneg ..)) (lwe_nonneg ..)) (lwe_nonneg ..)
theorem tail_mean (hT : Tails) (G : Setup) :
    mean (stringP G) (fun s => long true s + pow2 (-139)) ≤ .ofReal (7 * 2 ^ (-139 : ℝ)) := by
  rw [← mean_add_const, ← lawH_string (H := 0)]
  refine (add_le_add ((hT G).1 true) le_rfl).trans_eq ?_
  rw [pow2, pow2, ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by positivity)
    (by positivity), show (-138 : ℝ) = -139 + 1 by norm_num, Real.rpow_add_one two_ne_zero]
  congr 1; ring
theorem one_run (h5 : Isolates) (h6 : Covers) (h7 : Forms) (h8 : Tails) (h9 : Hops) (h10 : Redraws)
    (hs : Setting H ρ U event) (i : ℕ) : won H ρ 𝒜 U event i false (fun D => D.party) ≤
      twice ^ 2 * won H ρ 𝒜 U event i true (fun D => D.party) +
      twice ^ 2 * (hops H ρ 𝒜 U event i false + hops H ρ 𝒜 U event i true + 2 * (7 * 2 ^ (-139 : ℝ))) := by
  obtain ⟨a1, a2, a3, a4⟩ := h9 G F α H ρ 𝒜 U event hs i false
  obtain ⟨b1, b2, b3, b4⟩ := h9 G F α H ρ 𝒜 U event hs i true
  rw [← h10 G F α H ρ 𝒜 U event hs i] at b4
  have ex (x : ℝ) : 1 ≤ Real.exp (2 ^ x) := Real.one_le_exp (by positivity)
  refine there_back (ex _) (ex _) (by positivity)
    (won_le h5 hs i false (Real.exp_pos _).le le_rfl (e := 0) (fun _ _ => rfl) (by simp [mean]) fun D j ok => (h6 G D j ok).1)
    a1 (won_le h5 hs i false (Real.exp_pos _).le (by positivity) (fun _ _ => rfl) (tail_mean h8 G)
      fun D j ok => (h7 G D j ok).1) a2 a3 a4 b4 b3 b2
    (won_le h5 hs i true (Real.exp_pos _).le (by positivity) (e := fun s => grow (-83) * (long true s + pow2 (-139)))
      (fun _ _ => rfl) ?_ fun D j ok => (h7 G D j ok).2) b1
    (won_le h5 hs i true (Real.exp_pos _).le le_rfl (e := 0) (fun _ _ => rfl) (by simp [mean]) fun D j ok => (h6 G D j ok).2)
  rw [mean_mul, ENNReal.ofReal_mul (Real.exp_pos _).le, grow]
  gcongr; exact tail_mean h8 G
end MoulinBlock.Engine.End
