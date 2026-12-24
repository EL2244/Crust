import Ml87.Glaze.Common.Smoothing.Statement
import Ml87.Glaze.Common.Smoothing.Proof.Kernel
import Ml87.Glaze.Common.Smoothing.Proof.Law
import Ml87.Glaze.Common.Smoothing.Proof.Compute
import Ml87.Glaze.Common.Tools.GaussVec
-- A copy of a part of `Common.Smoothing.Proof.Image` at the constants of ML-DSA-87.
/-! # From coset sums to the distribution of `image A` -/
noncomputable section
namespace Common.Smoothing
open Real Finset Matrix
open scoped ENNReal

/-- A pair of flat vectors as one function on `Ix`. -/
def join {S : Type} : Vec 7 S × Vec 8 S ≃ (Ix → S) :=
  ((finProdFinEquiv.symm.arrowCongr (.refl S)).prodCongr (finProdFinEquiv.symm.arrowCongr (.refl S))).trans
    (Equiv.sumArrowEquivProdArrow _ _ S).symm
theorem join_inl {S : Type} (x : Vec 7 S × Vec 8 S) (p) : join x (.inl p) = x.1 (finProdFinEquiv p) := rfl
theorem join_inr {S : Type} (x : Vec 7 S × Vec 8 S) (p) : join x (.inr p) = x.2 (finProdFinEquiv p) := rfl

theorem barA_join (A : Mat) (x : Pair) (p : Fin 8 × Fin 256) :
    (barA A *ᵥ red (join x)) p = image A x (finProdFinEquiv p) := by
  obtain ⟨k, i⟩ := p
  rw [barA_mulVec]
  simp only [image, Mat.app, Pi.add_apply, Finset.sum_apply, Negacyclic.divNat_pair, Negacyclic.modNat_pair]
  simp only [rmul, ringMul, Matrix.mulVec, dotProduct, nega, red, modq, join_inl, join_inr]

theorem gauss_eq_N {s : ℝ} (hs : 0 < s) (u : ℝ) (x : ℤ) :
    gauss s u x = .ofReal (N (s ^ 2) (x - u) / ∑' n : ℤ, N (s ^ 2) (n - u)) := by
  have : 0 < √(2 * π * s ^ 2) := by positivity
  rw [Gauss.gauss_apply hs.ne']
  simp only [N, tsum_div_const]
  rw [div_div_div_cancel_right₀ this.ne']
  rfl

theorem joined_apply {w : Vec 7 ℝ × Vec 8 ℝ} (hw : ∀ i, 0 < join w i) (u : Vec 7 ℝ × Vec 8 ℝ) (x : Ix → ℤ) :
    ((indep₂ (fun i => gauss (w.1 i) (u.1 i)) fun i => gauss (w.2 i) (u.2 i)).map join) x =
      .ofReal (wt (fun i => join w i ^ 2) (join u) x / ∑' y, wt (fun i => join w i ^ 2) (join u) y) := by
  obtain ⟨x, rfl⟩ := join.surjective x
  have e : ∑' y, wt (fun i => join w i ^ 2) (join u) y = ∏ i, ∑' n : ℤ, N (join w i ^ 2) (n - join u i) :=
    (hasSum_pi_prod (g := fun i n => N (join w i ^ 2) ((n : ℝ) - join u i)) (fun _ _ => cs_N_nonneg _ _)
      fun i => summable_N (pow_pos (hw i) 2) _).tsum_eq
  rw [PMF.map_apply, tsum_eq_single x (by intro y hy; exact if_neg fun h => hy (join.injective h).symm), if_pos rfl, e, wt,
    ← prod_div_distrib, ENNReal.ofReal_prod_of_nonneg fun i _ =>
      div_nonneg (cs_N_nonneg _ _) (tsum_nonneg fun _ => cs_N_nonneg _ _), Gauss.indep₂_apply, Fintype.prod_sum_type,
    ← finProdFinEquiv.prod_comp, ← finProdFinEquiv.prod_comp]
  exact congrArg₂ (· * ·) (prod_congr rfl fun p _ => gauss_eq_N (hw (.inl p)) _ _)
    (prod_congr rfl fun p _ => gauss_eq_N (hw (.inr p)) _ _)

theorem unif_vec (t : Vec 8 Fq) : unif (Vec 8 Fq) t = .ofReal ((q : ℝ) ^ 2048)⁻¹ := by
  have key : ∀ n (t : Fin n → Fq), unif (Fin n → Fq) t = .ofReal ((q : ℝ) ^ n)⁻¹ := fun n t => by
    rw [unif_apply, Fintype.card_fun, ZMod.card, Fintype.card_fin,
      ENNReal.ofReal_inv_of_pos (pow_pos (by norm_num [q]) _), ← Nat.cast_pow, ENNReal.ofReal_natCast]
  exact key (8 * 256) t

theorem density_eq_N {s : ℝ} (hs : 0 < s) (t : ℝ) : density s t = N (s ^ 2) t := by
  rw [density, N, mul_comm (2 * π), sqrt_mul (sq_nonneg s), sqrt_sq hs.le]
theorem cosetMass_eq (A : Mat) {w : Vec 7 ℝ × Vec 8 ℝ} (hw : ∀ i, 0 < join w i) (u : Vec 7 ℝ × Vec 8 ℝ) (t : Vec 8 Fq) :
    cosetMass A w u t = cosetSum (barA A) (fun i => join w i ^ 2) (join u) fun c => t (finProdFinEquiv c) := by
  unfold cosetMass cosetSum
  rw [← (join (S := ℤ)).tsum_eq]
  refine tsum_congr fun x => ?_
  have e : image A x = t ↔ barA A *ᵥ red (join x) = fun c => t (finProdFinEquiv c) :=
    ⟨fun h => funext fun c => by rw [barA_join, h], fun h => funext fun c => by
      obtain ⟨c, rfl⟩ := finProdFinEquiv.surjective c
      rw [← barA_join, h]⟩
  by_cases h : image A x = t
  · rw [if_pos h, if_pos (e.1 h), Fintype.prod_sum_type, ← finProdFinEquiv.prod_comp, ← finProdFinEquiv.prod_comp]
    exact congrArg₂ (· * ·) (prod_congr rfl fun p _ => density_eq_N (hw (.inl p)) _)
      (prod_congr rfl fun p _ => density_eq_N (hw (.inr p)) _)
  · rw [if_neg h, if_neg fun g => h (e.2 g)]
theorem join_pos {s1 s2 : ℝ} (h1 : 0 < s1) (h2 : 0 < s2) {w : Vec 7 ℝ × Vec 8 ℝ} (a1 : ∀ i, s1 ≤ w.1 i) (a2 : ∀ i, s2 ≤ w.2 i) :
    ∀ i, 0 < join w i := by rintro (i | i); exacts [h1.trans_le (a1 _), h2.trans_le (a2 _)]
/-- Even cosets give the bound on the ratio. -/
theorem even_smooths : Implies := by
  intro ε s1 s2 A h1 h2 hε1 ev w u a1 a2 p
  have hw := join_pos h1 h2 a1 a2
  have ε0 : 0 ≤ ε := (abs_nonneg _).trans (ev w u a1 a2 0)
  have all (c : Fin 8 × Fin 256 → Fq) : |(q : ℝ) ^ Fintype.card (Fin 8 × Fin 256) *
      cosetSum (barA A) (fun i => join w i ^ 2) (join u) c - 1| ≤ ε := by
    have := ev w u a1 a2 fun i => c (finProdFinEquiv.symm i)
    rw [cosetMass_eq A hw] at this
    simpa only [card_rows, Equiv.symm_apply_apply] using this
  have hK : (0 : ℝ) < (q : ℝ) ^ 2048 := pow_pos (by norm_num [q]) _
  have hr : 0 < (1 + ε) / (1 - ε) := div_pos (by linarith) (by linarith)
  have mass : ∀ t, ∃ r : ℝ, p t = .ofReal r ∧ (1 - ε) / (1 + ε) ≤ (q : ℝ) ^ 2048 * r ∧
      (q : ℝ) ^ 2048 * r ≤ (1 + ε) / (1 - ε) := fun t => by
    refine ⟨_, ?_, card_rows ▸ coset_law (barA A) _ (join u) hε1 all fun c => t (finProdFinEquiv c)⟩
    rw [← map_apply_eq (barA A) (fun i => pow_pos (hw i) 2) _ _ (joined_apply hw u), ← mean_ind_eq, ← mean_ind_eq,
      mean_map, mean_map, mean_map]
    refine congrArg (mean _) (funext fun x => ind_congr ⟨fun h => funext fun c => ?_, fun h => funext fun c => ?_⟩)
    · rw [barA_join, h]
    · obtain ⟨c, rfl⟩ := finProdFinEquiv.surjective c
      rw [← barA_join, h]
  have hu := unif_vec
  generalize (q : ℝ) ^ 2048 = K at hK mass hu
  refine ⟨fun t => ?_, fun t => ?_⟩ <;> obtain ⟨r, e, lo, hi⟩ := mass t <;>
    rw [e, hu, ← ENNReal.ofReal_mul hr.le] <;> refine ENNReal.ofReal_le_ofReal ?_
  · rw [← div_eq_mul_inv, le_div_iff₀ hK]; linarith
  · rw [div_le_iff₀ (by linarith)] at lo
    rw [inv_le_iff_one_le_mul₀ hK, div_mul_eq_mul_div, div_mul_eq_mul_div, one_le_div (by linarith)]
    linarith

open Classical in
theorem mean_le_of_count {α : Type} [Fintype α] [Nonempty α] {G : α → Prop} {a : ℝ}
    (h : (#{x | ¬ G x} : ℝ) / (Fintype.card α : ℝ) ≤ a) : mean (unif α) (fun x => ind ¬ G x) ≤ .ofReal a := by
  have hc : (0 : ℝ) < Fintype.card α := Nat.cast_pos.2 Fintype.card_pos
  refine le_trans (le_of_eq ?_) (ENNReal.ofReal_le_ofReal h)
  rw [mean_unif, ENNReal.ofReal_div_of_pos hc, ENNReal.ofReal_natCast, ENNReal.ofReal_natCast, card_filter, Nat.cast_sum]
  refine congrArg (· / _) (sum_congr rfl fun x _ => ?_)
  by_cases hx : G x <;> simp [ind, hx]
theorem ofReal_half_pow (a : ℕ) : ENNReal.ofReal (1 / 2 ^ a) = 1 / 2 ^ a := by
  rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_one, ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat]
/-- Markov's inequality for a uniform value. -/
theorem markov_unif {α : Type} [Fintype α] [Nonempty α] (f : α → ℝ) (h0 : ∀ a, 0 ≤ f a) (G : α → Prop) {a b : ℝ}
    (hb : 0 < b) (hG : ∀ x, f x ≤ b → G x) (h : (∑ x, f x) / (Fintype.card α : ℝ) ≤ a * b) :
    mean (unif α) (fun x => ind ¬ G x) ≤ .ofReal a := by
  classical
  exact mean_le_of_count (markov_generic f h0 G hb hG h)

/-- The centred case. -/
theorem Smooths.gauss₂ {ε s1 s2 t1 t2 : ℝ} {A : Mat} (h : Smooths ε s1 s2 A) (h1 : s1 ≤ t1) (h2 : s2 ≤ t2) :
    RatioLe (.ofReal ((1 + ε) / (1 - ε))) ((gauss₂ t1 t2).map (image A)) (unif _) ∧
      RatioLe (.ofReal ((1 + ε) / (1 - ε))) (unif _) ((gauss₂ t1 t2).map (image A)) :=
  h (fun _ => t1, fun _ => t2) 0 (fun _ => h1) fun _ => h2
end Common.Smoothing
