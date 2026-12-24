import LowerBounds.Joint.Statement.Induced
import LowerBounds.Joint.Proof.Order

/-! # Induced parts, hidden vectors and decodable masks -/

open Finset Function Matrix

set_option linter.unusedSectionVars false

namespace LowerBounds.Joint

open Var

theorem claimInducedParts : ClaimInducedParts := by
  intro ι Ch _ _ _ X _ n d P pc x S R C acc s p hpc hacc hp p0 hR hx hs
  let θ : Ch → ι → Fin n → ℝ := fun c i => -(R i *ᵥ C c *ᵥ s i)
  let g : Ch → ι → ℝ := fun c i => C c *ᵥ s i ⬝ᵥ R i *ᵥ C c *ᵥ s i
  let φ : Ch → (∀ i, X i) → ℝ := fun c ω => ∑ i, (θ c i ⬝ᵥ x i (ω i) - θ c i ⬝ᵥ S i *ᵥ θ c i / 2)
  have sym : ∀ i (a b : Fin n → ℝ), R i *ᵥ a ⬝ᵥ b = a ⬝ᵥ R i *ᵥ b := fun i a b => by
    rw [dotProduct_mulVec, ← mulVec_transpose, (hR i).1]
  have eφ : ∀ c ω, φ c ω = ∑ i, (g c i / 2 - C c *ᵥ s i ⬝ᵥ R i *ᵥ (x i (ω i) + C c *ᵥ s i)) := fun c ω =>
    sum_congr rfl fun i _ => by
      simp only [θ, g, neg_dotProduct, mulVec_neg, dotProduct_neg, neg_neg, mulVec_mulVec (C c *ᵥ s i), (hR i).2, one_mulVec,
        sym, mulVec_add, dotProduct_add]
      ring
  have mgf : ∀ c, P.mean (fun ω => Real.exp (φ c ω)) ≤ 1 := fun c => by
    simp only [Inputs.mean, Inputs.wt, φ, Real.exp_sum, ← prod_mul_distrib]
    rw [← Fintype.prod_sum fun i (v : X i) => P.p i v * Real.exp (θ c i ⬝ᵥ x i v - θ c i ⬝ᵥ S i *ᵥ θ c i / 2)]
    refine prod_le_one₀ (fun i _ => sum_nonneg fun v _ => mul_nonneg (P.nonneg i v) (Real.exp_pos _).le) fun i _ => ?_
    simp only [Real.exp_sub, ← mul_div_assoc, ← sum_div]
    exact (div_le_one (Real.exp_pos _)).2 (hx i _)
  have gibbs : ∑ c, pc c * P.mean (fun ω => acc c ω * φ c ω) + p * Real.log p ≤ 0 := by
    have := sum_le_sum (s := univ) fun c _ => mul_le_mul_of_nonneg_left (show P.mean (fun ω => acc c ω * φ c ω) +
        P.mean (acc c) * Real.log p ≤ p - P.mean (acc c) from by
      have := sum_le_sum (s := univ) fun ω _ => mul_le_mul_of_nonneg_left (show acc c ω * φ c ω + acc c ω * Real.log p ≤
          p * Real.exp (φ c ω) - acc c ω from by
        have e := Real.add_one_le_exp (φ c ω + Real.log p)
        rw [Real.exp_add, Real.exp_log p0] at e
        nlinarith [(hacc c ω).1, (hacc c ω).2, mul_pos (Real.exp_pos (φ c ω)) p0]) (pw_nonneg (⟨P.nonneg, P.sum_one⟩ : IsDist P.p) ω)
      have m := mgf c
      simp only [Inputs.mean, mul_add, mul_sub, sum_add_distrib, sum_sub_distrib, ← mul_assoc, ← sum_mul,
        mul_comm _ p] at this m ⊢
      simp only [mul_assoc, ← mul_sum] at this ⊢
      exact this.trans (sub_le_sub_right (mul_le_of_le_one_right p0.le m) _)) (hpc.1 c)
    simp only [mul_add, mul_sub, sum_add_distrib, sum_sub_distrib, ← mul_assoc, ← sum_mul, ← hp, hpc.2] at this
    linarith
  have val : ∑ c, pc c * P.mean (fun ω => acc c ω * φ c ω) = (∑ i, ∑ c, pc c * P.mean fun ω => acc c ω * g c i) / 2 := by
    rw [← sub_zero (_ / 2), ← sum_eq_zero (s := univ) fun i _ => hs i (s i), sum_div, ← sum_sub_distrib]
    simp only [sum_div, ← sum_sub_distrib]
    rw [sum_comm]
    refine sum_congr rfl fun c _ => ?_
    simp only [eφ, Inputs.mean, mul_sum, sum_div, ← sum_sub_distrib]
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun ω _ => by ring
  rw [div_le_iff₀ p0, one_div, Real.log_inv]
  linarith

theorem claimInducedSum : ClaimInducedSum := by
  intro ι Ch _ _ _ X _ n d P pc x R D D' C acc s key hR hs
  refine (fun h => ⟨h, fun h0 hG => (sub_eq_zero.1 (hG _ ?_)).symm⟩) fun u => ?_
  swap
  · have := congrArg₂ (· - ·) (h0 (key - ∑ i, s i)) (h (key - ∑ i, s i))
    simpa only [Inputs.mean, ← mul_sub, ← sum_sub_distrib, dotProduct_sub, sub_sub_cancel, sub_self] using this
  have one : ∀ i c (y : Fin n → ℝ), C c *ᵥ D' i *ᵥ u ⬝ᵥ R i *ᵥ y = C c *ᵥ u ⬝ᵥ y := fun i c y => by
    rw [dotProduct_mulVec, ← mulVec_transpose, (hR i).1, mulVec_mulVec, mulVec_mulVec, (hR i).2.2, Matrix.mul_assoc,
      (hR i).2.1, Matrix.mul_one]
  rw [← sum_eq_zero (s := univ) fun i _ => hs i (D' i *ᵥ u), sum_comm]
  refine sum_congr rfl fun c _ => ?_
  simp only [one, Inputs.mean, ← mul_sum]
  rw [sum_comm]
  refine congrArg _ (sum_congr rfl fun ω _ => ?_)
  rw [← mul_sum, ← mul_sum, ← dotProduct_sum, sum_add_distrib, mulVec_sub, mulVec_sum]
  congr 3; abel

open MeasureTheory Metric in
theorem card_le_of_apart {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {κ : Type} (s : Finset κ)
    (ω : κ → E) {δ : ℝ} (δ0 : 0 < δ) (h1 : ∀ j ∈ s, ‖ω j‖ ≤ 1) (h2 : ∀ j ∈ s, ∀ k ∈ s, j ≠ k → δ ≤ ‖ω j - ω k‖) :
    (s.card : ℝ) ≤ (1 + 2 / δ) ^ Module.finrank ℝ E := by
  borelize E
  let μ : Measure E := Measure.addHaar
  have a : ∑ j ∈ s, μ.real (ball (ω j) (δ / 2)) ≤ μ.real (ball (0 : E) (1 + δ / 2)) := by
    rw [← measureReal_biUnion_finset (fun j hj k hk c => ball_disjoint_ball (by rw [dist_eq_norm]; linarith [h2 j hj k hk c]))
      (fun _ _ => measurableSet_ball) fun _ _ => measure_ball_lt_top.ne]
    refine measureReal_mono (Set.iUnion₂_subset fun j hj => ball_subset_ball' ?_) measure_ball_lt_top.ne
    rw [dist_zero_right]; linarith [h1 j hj]
  have b : ∀ (y : E) (r : ℝ), 0 < r → μ.real (ball y r) = r ^ Module.finrank ℝ E * μ.real (ball 0 1) := fun y r h => by
    rw [Measure.real, μ.addHaar_ball_of_pos y h, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]; rfl
  have u : 0 < μ.real (ball (0 : E) 1) := ENNReal.toReal_pos (measure_ball_pos μ _ one_pos).ne' measure_ball_lt_top.ne
  simp only [b _ _ (half_pos δ0), b _ _ (show 0 < 1 + δ / 2 by positivity), sum_const, nsmul_eq_mul, ← mul_assoc] at a
  rw [show 1 + 2 / δ = (1 + δ / 2) / (δ / 2) by field_simp; ring, div_pow, le_div_iff₀ (by positivity)]
  exact le_of_mul_le_mul_right a u

open scoped RealInnerProductSpace in
theorem claimHiddenVectors : ClaimHiddenVectors := by
  intro E ι _ _ _ _ _ T F a P v hT F0 hv hJ
  have T0 : (0 : ℝ) < T := by exact_mod_cast hT
  have r0 : 0 < √(T * F) := Real.sqrt_pos.2 (mul_pos T0 F0)
  rcases (powersetCard (T - 1) (univ : Finset ι)).eq_empty_or_nonempty with e | ⟨J₀, h₀⟩
  · rw [← card_univ, ← card_powersetCard, e, card_empty, Nat.cast_zero]; positivity
  have a0 : a ≠ 0 := fun c => by simpa [c, not_le.2 one_pos] using hJ J₀ (mem_powersetCard_univ.1 h₀) 0 (zero_mem _)
  have ex : ∀ J : Finset ι, #J = T - 1 → ∃ ω : E, ‖ω‖ ≤ 1 ∧ ⟪ω, a⟫ = 1 ∧ ∀ i ∈ J, ∀ y ∈ P i, ⟪ω, y⟫ = 0 := fun J c => by
    obtain ⟨y, hy, z, hz, e⟩ := Submodule.exists_add_mem_mem_orthogonal (K := ⨆ i ∈ J, P i) a
    have z1 : 1 ≤ ‖z‖ := by simpa [e] using hJ J c y hy
    refine ⟨(‖z‖ ^ 2)⁻¹ • z, ?_, ?_, fun i hi u hu => ?_⟩
    · rw [norm_smul, norm_inv, norm_pow, norm_norm, inv_mul_le_iff₀ (by positivity)]; nlinarith
    · rw [real_inner_smul_left, e, inner_add_right, Submodule.inner_left_of_mem_orthogonal hy hz, zero_add,
        real_inner_self_eq_norm_sq, inv_mul_cancel₀ (by positivity)]
    · rw [real_inner_smul_left, Submodule.inner_left_of_mem_orthogonal (Submodule.mem_iSup_of_mem i
        (Submodule.mem_iSup_of_mem hi hu)) hz, mul_zero]
  choose! ω n1 n2 n3 using ex
  let K := (ℝ ∙ a)ᗮ
  have dim : Module.finrank ℝ K = Module.finrank ℝ E - 1 := by
    have := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ a)
    rw [finrank_span_singleton a0] at this; simp only [K]; omega
  have := card_le_of_apart (powersetCard (T - 1) (univ : Finset ι)) (fun J => K.orthogonalProjection (ω J))
    (inv_pos.2 r0) (fun J hJ => (K.norm_orthogonalProjection_apply_le _).trans (n1 J (mem_powersetCard_univ.1 hJ)))
    fun J hJ J' hJ' ne => by
      have c := mem_powersetCard_univ.1 hJ; have c' := mem_powersetCard_univ.1 hJ'
      have mem : ω J - ω J' ∈ K := Submodule.mem_orthogonal_singleton_iff_inner_left.2 (by
        rw [inner_sub_left, n2 J c, n2 J' c', sub_self])
      rw [← map_sub, K.norm_orthogonalProjection_apply mem]
      obtain ⟨h, hh', hh⟩ := not_subset.1 fun s : J' ⊆ J => ne (eq_of_subset_of_card_le s (by omega)).symm
      obtain ⟨m, e, l⟩ := hv (insert h J) (by rw [card_insert_of_notMem hh]; omega)
      have i1 : ⟪ω J - ω J', v (insert h J) h⟫ = 1 := by
        have := n2 J c
        rw [← e, sum_insert hh, inner_add_right, inner_sum, sum_eq_zero fun i hi =>
          n3 J c i hi _ (m i (mem_insert_of_mem hi)), add_zero] at this
        rw [inner_sub_left, this, n3 J' c' h hh' _ (m h (mem_insert_self ..)), sub_zero]
      have nv : ‖v (insert h J) h‖ ≤ √(T * F) := Real.le_sqrt_of_sq_le
        ((single_le_sum (f := fun i => ‖v (insert h J) i‖ ^ 2) (fun _ _ => sq_nonneg _) (mem_insert_self ..)).trans l)
      rw [inv_le_iff_one_le_mul₀ r0, ← i1]
      exact (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left nv (norm_nonneg _))
  rwa [card_powersetCard, card_univ, dim, div_inv_eq_mul] at this

theorem claimDecodableMasks : ClaimDecodableMasks := by
  intro ι F _ _ _ X _ P ρ lam i ε hl hε
  classical
  refine ((mean_avg (⟨P.nonneg, P.sum_one⟩ : IsDist P.p) i _).trans_le (sum_le_sum (g := fun ω => P.wt ω * ε) fun ω _ =>
    mul_le_mul_of_nonneg_left ?_ (pw_nonneg (⟨P.nonneg, P.sum_one⟩ : IsDist P.p) ω))).trans (by rw [← sum_mul, P.wt_sum, one_mul])
  refine le_trans (le_of_eq ?_) (hε (-(∑ j ∈ univ.erase i, lam j * ρ j (ω j)) / lam i))
  rw [sum_filter]
  refine sum_congr rfl fun v _ => ?_
  simp only [← add_sum_erase _ _ (mem_univ i), update_self, mul_ite, mul_one, mul_zero]
  rw [sum_congr rfl fun j hj => by rw [update_of_ne (ne_of_mem_erase hj)]]
  exact if_congr (by rw [eq_div_iff hl, add_eq_zero_iff_eq_neg, mul_comm]) rfl rfl

theorem claimMaskEntropy : ClaimMaskEntropy := by
  intro K R G _ _ _ _ pk pr x ρ hk hr hx w
  classical
  have w1 : ∑ ω, w ω = 1 := by simp only [w, Fintype.sum_prod_type, ← mul_sum, hr.2, mul_one, hk.2]
  congr 1
  · have c0 : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
    have m : ∀ g, ∑ ω' : K × R, (if x ω'.1 + ρ ω'.2 = g then w ω' else 0) = (Fintype.card G : ℝ)⁻¹ := fun g => by
      rw [Fintype.sum_prod_type_right, sum_congr rfl fun r _ => show _ = pr r * (1 / Fintype.card G) by
        rw [← hx (g - ρ r), sum_filter, mul_sum]
        exact sum_congr rfl fun k _ => by simp [w, eq_sub_iff_add_eq, mul_comm], ← sum_mul, hr.2, one_mul, one_div]
    simp only [condEnt, sum_filter, true_and, if_true, w1, div_one, m, Real.logb_inv, mul_neg, sum_neg_distrib, neg_neg,
      ← sum_mul, one_mul]
  · unfold condEnt
    congr 1
    refine sum_congr rfl fun ω _ => ?_
    congr 4
    exact filter_congr fun ω' _ => and_congr_right fun e => by simp only [e, add_right_inj]

end LowerBounds.Joint
