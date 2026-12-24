import Moulin.Proof.Engine.EndJoin
import MoulinUnaided.Carries.Proof.Model.Rules
open Common Moulin.Base
noncomputable section
namespace Moulin.Engine.End
open Classical Finset
open _root_.Common (each)
open scoped ENNReal
variable {G : Setup} {F : Face G} {α β ι : Type}

variable {H : Bytes → Out} {ρ : Rules G} {𝒜 : Adv F α} {U : Upper F} {event : α → U.σ → Prop}
theorem won_leC (hI : IsolatesC) (hs : Setting H ρ U event) (i back) {own own' : Code G} {c ε : ℝ} (hc : 0 ≤ c)
    (hε : 0 ≤ ε) {e : Crs G → ℝ≥0∞} (he : ∀ (s : Crs G) π, e (s.withTrapdoor π) = e s) (hm : mean (stringP G) e ≤ .ofReal ε)
    (h : ∀ (D : Scene G) j, D.Ok j → Dom (.ofReal c) (e D.s) (D.run j own) (D.run j own')) :
    wonC H ρ 𝒜 U event i back own ≤ c * wonC H ρ 𝒜 U event i back own' + ε := by
  unfold wonC PrM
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
def hopsC (i : ℕ) (back : Bool) : ℝ := lwe H 1 Q 1 3 (toCkC ρ 𝒜 U event i back) +
  ∑ j ∈ univ \ G.C, lwe H 16 Q0 6 38 (toRkC ρ 𝒜 U event i back j) + lwe H 1 Q 1 1 (toUkC ρ 𝒜 U event i back) +
  lwe H 1 Q 1 177 (toSkC ρ 𝒜 U event i back)
theorem hops_nonnegC (i back) : 0 ≤ hopsC H ρ 𝒜 U event i back :=
  add_nonneg (add_nonneg (add_nonneg (lwe_nonneg ..) (sum_nonneg fun _ _ => lwe_nonneg ..)) (lwe_nonneg ..)) (lwe_nonneg ..)
theorem one_runC (h5 : IsolatesC) (h6 : CoversC) (h7 : FormsC) (h8 : Tails) (h9 : HopsC) (h10 : RedrawsC)
    (hs : Setting H ρ U event) (i : ℕ) : wonC H ρ 𝒜 U event i false (fun D => D.partyC) ≤
      twice ^ 2 * wonC H ρ 𝒜 U event i true (fun D => D.partyC) +
      twice ^ 2 * (hopsC H ρ 𝒜 U event i false + hopsC H ρ 𝒜 U event i true + 2 * (7 * 2 ^ (-139 : ℝ))) := by
  obtain ⟨a1, a2, a3, a4⟩ := h9 G F α H ρ 𝒜 U event hs i false
  obtain ⟨b1, b2, b3, b4⟩ := h9 G F α H ρ 𝒜 U event hs i true
  rw [← h10 G F α H ρ 𝒜 U event hs i] at b4
  have ex (x : ℝ) : 1 ≤ Real.exp (2 ^ x) := Real.one_le_exp (by positivity)
  refine there_back (ex _) (ex _) (by positivity)
    (won_leC h5 hs i false (Real.exp_pos _).le le_rfl (e := 0) (fun _ _ => rfl) (by simp [mean]) fun D j ok => (h6 G D j ok).1)
    a1 (won_leC h5 hs i false (Real.exp_pos _).le (by positivity) (fun _ _ => rfl) (tail_mean h8 G)
      fun D j ok => (h7 G D j ok).1) a2 a3 a4 b4 b3 b2
    (won_leC h5 hs i true (Real.exp_pos _).le (by positivity) (e := fun s => grow (-83) * (long true s + pow2 (-139)))
      (fun _ _ => rfl) ?_ fun D j ok => (h7 G D j ok).2) b1
    (won_leC h5 hs i true (Real.exp_pos _).le le_rfl (e := 0) (fun _ _ => rfl) (by simp [mean]) fun D j ok => (h6 G D j ok).2)
  rw [mean_mul, ENNReal.ofReal_mul (Real.exp_pos _).le, grow]
  gcongr; exact tail_mean h8 G
end Moulin.Engine.End
