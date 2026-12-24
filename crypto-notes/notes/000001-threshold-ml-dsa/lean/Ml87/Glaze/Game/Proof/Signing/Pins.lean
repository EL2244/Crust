import Ml87.Glaze.Game.Proof.Signing.Plan
import Ml87.Glaze.Common.Smoothing.Proof.Image
-- A copy of `Glaze.Game.Proof.Signing.Pins` at the constants of ML-DSA-87.
/-! # The image is nearly independent of few coefficients -/
noncomputable section
namespace Glaze.Game.Signing
open Common hiding Vec
open Common.Subgaussian Common.Smoothing JointTest Classical Real Prem
open Finset hiding image pi
open scoped ENNReal Matrix
namespace Pins
variable {κ ι : Type} [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι] {w : ι → ℝ} {ε : ℝ}

omit [DecidableEq ι] in
theorem mean_pi_split {β : Type} (p : ι → PMF β) (P : ι → Prop) [DecidablePred P] (g : (ι → β) → ℝ≥0∞) :
    mean (pi p) g = mean (pi fun i : {i // P i} => p i) fun a => mean (pi fun i : {i // ¬ P i} => p i) fun b =>
      g fun i => if h : P i then a ⟨i, h⟩ else b ⟨i, h⟩ := by
  simp only [mean, ← ENNReal.tsum_mul_left, pi_apply]
  rw [← (Equiv.piEquivPiSubtypeProd P fun _ => β).symm.tsum_eq, ENNReal.tsum_prod']
  refine tsum_congr fun a => tsum_congr fun b => ?_
  rw [← mul_assoc, ← Fintype.prod_subtype_mul_prod_subtype P]
  refine congrArg₂ (· * ·) (congrArg₂ (· * ·) ?_ ?_) rfl
  · exact prod_congr rfl fun i _ => congrArg (p i) (dif_pos i.2)
  · exact prod_congr rfl fun i _ => congrArg (p i) (dif_neg i.2)
theorem pi_gauss (hw : ∀ i, 0 < w i) (u : ι → ℝ) (x : ι → ℤ) :
    pi (fun i => gauss (w i) (u i)) x = .ofReal (wt (fun i => w i ^ 2) u x / ∑' y, wt (fun i => w i ^ 2) u y) := by
  have e : ∑' y, wt (fun i => w i ^ 2) u y = ∏ i, ∑' n : ℤ, N (w i ^ 2) (n - u i) :=
    (hasSum_pi_prod (g := fun i n => N (w i ^ 2) ((n : ℝ) - u i)) (fun _ _ => cs_N_nonneg _ _)
      fun i => summable_N (pow_pos (hw i) 2) _).tsum_eq
  rw [e, wt, ← prod_div_distrib, ENNReal.ofReal_prod_of_nonneg fun i _ =>
    div_nonneg (cs_N_nonneg _ _) (tsum_nonneg fun _ => cs_N_nonneg _ _), pi_apply]
  exact prod_congr rfl fun i _ => gauss_eq_N (hw i) _ _
/-- A small dual sum makes the image nearly uniform. -/
theorem image_within (M : Matrix κ ι Fq) (hw : ∀ i, 0 < w i) (u : ι → ℝ) (e1 : ε < 1)
    (h : epsM M (fun i => dualVar (w i ^ 2)) ≤ ε) (t : κ → Fq) :
    Within (.ofReal ((1 + ε) / (1 - ε))) (mean (pi fun i => gauss (w i) (u i)) fun x => ind (M *ᵥ red x = t))
      (.ofReal ((q : ℝ) ^ Fintype.card κ)⁻¹) := by
  have hv (i) : 0 < w i ^ 2 := pow_pos (hw i) 2
  have all (c) := (coset_bound M hv u c).trans h
  have e0 : 0 ≤ ε := (abs_nonneg _).trans (all t)
  obtain ⟨lo, hi⟩ := coset_law M _ u e1 all t
  have hK : (0 : ℝ) < (q : ℝ) ^ Fintype.card κ := pow_pos (by norm_num [q]) _
  have hr : 0 < (1 + ε) / (1 - ε) := div_pos (by linarith) (by linarith)
  rw [← mean_map _ (fun x => M *ᵥ red x) fun y => ind (y = t), mean_ind_eq, map_apply_eq M hv u _ (pi_gauss hw u)]
  generalize (q : ℝ) ^ Fintype.card κ = K at hK lo hi
  generalize cosetSum M _ u t / _ = r at lo hi
  refine ⟨?_, ?_⟩ <;> rw [← ENNReal.ofReal_mul hr.le] <;> refine ENNReal.ofReal_le_ofReal ?_
  · rw [← div_eq_mul_inv, le_div_iff₀ hK]; linarith
  · rw [div_le_iff₀ (by linarith)] at lo
    rw [inv_le_iff_one_le_mul₀ hK, div_mul_eq_mul_div, div_mul_eq_mul_div, one_le_div (by linarith)]
    linarith
/-- The same beside any value that reads the places in `P` alone. -/
theorem pinned_within (M : Matrix κ ι Fq) (P : Finset ι) (hw : ∀ i, 0 < w i) (u : ι → ℝ) (e1 : ε < 1)
    (h : ∑ a : κ → Fq, ∏ i with i ∉ P, th (dualVar (w i ^ 2)) ((Mᵀ *ᵥ a) i) - 1 ≤ ε) (Φ : (ι → ℤ) → ℝ≥0∞)
    (hΦ : ∀ x x', (∀ i ∈ P, x i = x' i) → Φ x = Φ x') (t : κ → Fq) :
    Within (.ofReal ((1 + ε) / (1 - ε))) (mean (pi fun i => gauss (w i) (u i)) fun x => ind (M *ᵥ red x = t) * Φ x)
      (.ofReal ((q : ℝ) ^ Fintype.card κ)⁻¹ * mean (pi fun i => gauss (w i) (u i)) Φ) := by
  rw [mean_pi_split _ (· ∈ P), mean_pi_split _ (· ∈ P) Φ, ← mean_mul]
  refine Run.Passing.within_mean _ fun a => ?_
  have same (b : {i // i ∉ P} → ℤ) : Φ (fun i => if h : i ∈ P then a ⟨i, h⟩ else b ⟨i, h⟩) =
      Φ fun i => if h : i ∈ P then a ⟨i, h⟩ else 0 := hΦ _ _ fun i hi => by simp only [dif_pos hi]
  have split (b : {i // i ∉ P} → ℤ) : M *ᵥ red (fun i => if h : i ∈ P then a ⟨i, h⟩ else b ⟨i, h⟩) =
      M.submatrix id (fun i : {i // i ∈ P} => i.1) *ᵥ red a + M.submatrix id (fun i : {i // i ∉ P} => i.1) *ᵥ red b := by
    funext c
    simp only [Matrix.mulVec, dotProduct, Pi.add_apply, red, Matrix.submatrix_apply, id]
    rw [← Fintype.sum_subtype_add_sum_subtype (· ∈ P)]
    exact congrArg₂ (· + ·) (sum_congr (by congr!) fun i _ => by rw [dif_pos i.2]) (sum_congr rfl fun i _ => by rw [dif_neg i.2])
  simp only [same, split, mean_mul_const, mean_const, ← eq_sub_iff_add_eq']
  refine (Within.mul (image_within _ (fun i : {i // i ∉ P} => hw i) (fun i => u i) e1 (le_trans (le_of_eq ?_) h) _) (.refl _)).mono (mul_one _).le
  refine congrArg (· - 1) (sum_congr rfl fun c _ => ?_)
  exact (prod_subtype (p := (· ∉ P)) _ (by simp) fun i => th (dualVar (w i ^ 2)) ((Mᵀ *ᵥ c) i)).symm
theorem joined_pi {w : RealPair} (hw : ∀ i, 0 < join w i) (u : RealPair) :
    (indep₂ (fun i => gauss (w.1 i) (u.1 i)) fun i => gauss (w.2 i) (u.2 i)).map join = pi fun i => gauss (join w i) (join u i) :=
  PMF.ext fun x => (joined_apply hw u x).trans (pi_gauss hw _ x).symm
theorem join_blocks (a b : ℝ) : join (S := ℝ) (fun _ => a, fun _ => b) = blocks a b := funext fun i => by rcases i with i | i <;> rfl
theorem mean_around {σ : ℝ × ℝ} (h1 : 0 < σ.1) (h2 : 0 < σ.2) (u : RealPair) (g : Pair → ℝ≥0∞) :
    mean (around σ u) g = mean (pi fun i => gauss (blocks σ.1 σ.2 i) (join u i)) fun x => g (join.symm x) := by
  rw [← join_blocks, ← joined_pi (join_pos h1 h2 (fun _ => le_rfl) fun _ => le_rfl), mean_map, around]
  simp only [Equiv.symm_apply_apply]
end Pins
open Pins

theorem thinPins : ThinPins := by
  intro A thin σ u K J Φ t s1 s2 hK hJ hΦ
  let P : Finset Ix := {i | Sum.elim (finProdFinEquiv · ∈ K) (finProdFinEquiv · ∈ J) i}
  have few : FewPlaces P := by
    refine ⟨le_trans (card_le_card_of_injOn finProdFinEquiv (fun p hp => ?_) finProdFinEquiv.injective.injOn) hK,
      le_trans (card_le_card_of_injOn finProdFinEquiv (fun p hp => ?_) finProdFinEquiv.injective.injOn) hJ.1, fun r =>
      le_trans (card_le_card_of_injOn (fun i => finProdFinEquiv (r, i)) (fun p hp => ?_) fun a _ b _ e => ?_) (hJ.2 r)⟩
    · exact (mem_filter.1 (mem_filter.1 hp).2).2
    · exact (mem_filter.1 (mem_filter.1 hp).2).2
    · exact mem_filter.2 ⟨(mem_filter.1 (mem_filter.1 hp).2).2, Negacyclic.divNat_pair ..⟩
    · exact congrArg Prod.snd (finProdFinEquiv.injective e)
  have p1 : 0 < σ.1 := by linarith
  have p2 : 0 < σ.2 := by linarith
  have hw := blocks_pos p1 p2
  have lo (i) : blocks (105000 ^ 2) (240 ^ 2) i ≤ blocks σ.1 σ.2 i ^ 2 := by
    rcases i with i | i
    exacts [pow_le_pow_left₀ (by norm_num) s1 2, pow_le_pow_left₀ (by norm_num) s2 2]
  have key := pinned_within (ε := 2⁻¹ ^ 16) (barA A) P hw (join u) (by norm_num) (le_trans (sub_le_sub_right (sum_le_sum fun a _ =>
      prod_le_prod₀ (fun _ _ => th_nonneg _ _) fun i _ => th_mono (dualVar_pos (pow_pos (hw i) 2))
        (dualVar_anti (blocks_pos (by norm_num) (by norm_num) i) (lo i)) _) 1) (thin P few))
    (fun x => Φ (join.symm x)) (fun x x' e => hΦ _ _ (fun j hj => ?_) fun j hj => ?_) fun c => t (finProdFinEquiv c)
  · have e (x : Ix → ℤ) : image A (join.symm x) = t ↔ barA A *ᵥ red x = fun c => t (finProdFinEquiv c) := by
      obtain ⟨x, rfl⟩ := join.surjective x
      rw [Equiv.symm_apply_apply]
      refine ⟨fun h => funext fun c => by rw [barA_join, h], fun h => funext fun c => ?_⟩
      obtain ⟨c, rfl⟩ := finProdFinEquiv.surjective c
      rw [← barA_join, h]
    rw [mean_around p1 p2, mean_around p1 p2, unif_vec, ← card_rows]
    simp only [e]
    exact key.mono (ENNReal.ofReal_le_ofReal (by norm_num))
  · exact e (.inl (finProdFinEquiv.symm j)) (mem_filter.2 ⟨mem_univ _, by simpa using hj⟩)
  · exact e (.inr (finProdFinEquiv.symm j)) (mem_filter.2 ⟨mem_univ _, by simpa using hj⟩)

end Glaze.Game.Signing
