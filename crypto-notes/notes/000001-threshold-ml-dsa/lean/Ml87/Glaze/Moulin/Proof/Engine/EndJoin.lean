import Ml87.Glaze.Moulin.Proof.Engine.EndLaw
import Ml87.Glaze.Moulin.Proof.Engine.RulesSpec
import Ml87.Glaze.Moulin.Proof.Engine.EndRel
import Ml87.Glaze.Moulin.Proof.Engine.FactsStrandRing
-- A copy of `Moulin.Proof.Engine.EndJoin`, cut to what is used here, with no constant changed.
open Common Moulin.Base
noncomputable section
namespace Moulin.Engine.End
open Classical Finset
open _root_.Common (each)
open scoped ENNReal
variable {G : Setup} {F : Face G} {α β ι : Type}

theorem mem_each {n : ℕ} {μ : Fin n → PMF β} {v : Fin n → β} (h : v ∈ (each n μ).support) (i : Fin n) :
    v i ∈ (μ i).support := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    obtain ⟨a, ha, h⟩ := (PMF.mem_support_bind_iff ..).1 h
    obtain ⟨u, hu, h⟩ := (PMF.mem_support_bind_iff ..).1 h
    obtain rfl := (PMF.mem_support_pure_iff ..).1 h
    exact i.cases ha fun i => ih hu i
theorem mem_familyP [Fintype ι] {μ : ι → PMF β} {v : ι → β} (h : v ∈ (familyP μ).support) (i : ι) :
    v i ∈ (μ i).support := by
  obtain ⟨u, hu, rfl⟩ := (PMF.mem_support_map_iff ..).1 h
  simpa using mem_each hu (Fintype.equivFin ι i)
theorem mem_eltP {μ : PMF ℤ} {x : O} (h : x ∈ (eltP 16 μ).support) : In 16 x := by
  obtain ⟨u, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 h
  exact In_poly (by norm_num) _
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
theorem lwe_nonneg (d N k m D) : 0 ≤ lwe H d N k m D := abs_nonneg _
variable (H ρ 𝒜 U event) in
def hops (i : ℕ) (back : Bool) : ℝ := lwe H 1 Q 1 3 (toCk ρ 𝒜 U event i back) +
  ∑ j ∈ univ \ G.C, lwe H 16 Q0 6 38 (toRk ρ 𝒜 U event i back j) + lwe H 1 Q 1 1 (toUk ρ 𝒜 U event i back) +
  lwe H 1 Q 1 177 (toSk ρ 𝒜 U event i back)
theorem hops_nonneg (i back) : 0 ≤ hops H ρ 𝒜 U event i back :=
  add_nonneg (add_nonneg (add_nonneg (lwe_nonneg ..) (sum_nonneg fun _ _ => lwe_nonneg ..)) (lwe_nonneg ..)) (lwe_nonneg ..)
theorem there_back {a b ε m r f s0 s1 s2 s3 s2' s1' s0' f' r' m' k l u v k' l' u' v' : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hε : 0 ≤ ε) (h1 : m ≤ a * r + 0) (h2 : |r - f| ≤ k) (h3 : f ≤ b * s0 + ε) (h4 : |s0 - s1| ≤ l) (h5 : |s1 - s2| ≤ u)
    (h6 : |s2 - s3| ≤ v) (h7 : |s2' - s3| ≤ v') (h8 : |s1' - s2'| ≤ u') (h9 : |s0' - s1'| ≤ l') (h10 : s0' ≤ b * f' + b * ε)
    (h11 : |r' - f'| ≤ k') (h12 : r' ≤ a * m' + 0) :
    m ≤ (a * b) ^ 2 * m' + (a * b) ^ 2 * (k + l + u + v + (k' + l' + u' + v') + 2 * ε) := by
  have n (x y : ℝ) (h : |x| ≤ y) : 0 ≤ y := (abs_nonneg x).trans h
  have := n _ _ h2; have := n _ _ h4; have := n _ _ h5; have := n _ _ h6
  have := n _ _ h7; have := n _ _ h8; have := n _ _ h9; have := n _ _ h11
  rw [abs_le] at h2 h4 h5 h6 h7 h8 h9 h11
  have e1 : s0' ≤ b * (a * m' + (k' + ε)) := h10.trans (by rw [← mul_add]; exact mul_le_mul_of_nonneg_left (by linarith) (by linarith))
  have e2 : f ≤ b * (b * (a * m' + (k' + ε)) + (l + u + v + l' + u' + v')) + ε := h3.trans (by gcongr; linarith)
  have e3 : m ≤ a * (b * (b * (a * m' + (k' + ε)) + (l + u + v + l' + u' + v')) + (ε + k)) := by
    refine h1.trans ?_; rw [add_zero]; gcongr; linarith
  have c1 : a * b * b ≤ (a * b) ^ 2 := by rw [sq]; gcongr; nlinarith
  have c2 : a * b ≤ a * b * b := le_mul_of_one_le_right (by positivity) hb
  have c3 : a ≤ a * b := le_mul_of_one_le_right (by positivity) hb
  calc m ≤ (a * b) ^ 2 * m' + (a * b * b * (k' + ε) + a * b * (l + u + v + l' + u' + v') + a * (ε + k)) := by
        refine e3.trans_eq (by ring)
    _ ≤ (a * b) ^ 2 * m' + ((a * b) ^ 2 * (k' + ε) + (a * b) ^ 2 * (l + u + v + l' + u' + v') + (a * b) ^ 2 * (ε + k)) := by
        gcongr <;> linarith
    _ = _ := by ring
theorem tail_mean (hT : Tails) (G : Setup) :
    mean (stringP G) (fun s => long true s + pow2 (-139)) ≤ .ofReal (7 * 2 ^ (-139 : ℝ)) := by
  rw [← mean_add_const, ← lawH_string (H := 0)]
  refine (add_le_add ((hT G).1 true) le_rfl).trans_eq ?_
  rw [pow2, pow2, ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by positivity)
    (by positivity), show (-138 : ℝ) = -139 + 1 by norm_num, Real.rpow_add_one two_ne_zero]
  congr 1; ring
def twice : ℝ := Real.exp (2 ^ (-94 : ℝ)) * Real.exp (2 ^ (-83 : ℝ))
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
end Moulin.Engine.End
