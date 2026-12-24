import Common.OracleGames.Proof.DenseFar
import Common.Prog
/-! # A uniform coin comes close to any law -/
noncomputable section
namespace Common.Approx
open Classical
open scoped ENNReal
variable {β γ : Type}

theorem far_eq (μ ν : PMF γ) : far μ ν = 2 * ∑' c, (μ c - ν c) := by
  have e : ∑' c, (ν c - μ c) = ∑' c, (μ c - ν c) := by
    have h : (∑' c, (ν c - μ c)) + 1 = (∑' c, (μ c - ν c)) + 1 := by
      conv_lhs => rw [← μ.tsum_coe, ← ENNReal.tsum_add]
      conv_rhs => rw [← ν.tsum_coe, ← ENNReal.tsum_add]
      exact tsum_congr fun c => by rw [tsub_add_eq_max, tsub_add_eq_max, max_comm]
    exact (ENNReal.add_left_inj ENNReal.one_ne_top).1 h
  unfold far gap; rw [ENNReal.tsum_add, e, two_mul]
theorem exists_tail (p : PMF β) {η : ℝ≥0∞} (h : 0 < η) :
    ∃ s : Finset β, ∑' c, (if c ∈ s then 0 else p c) ≤ η := by
  have t := ENNReal.tendsto_tsum_compl_atTop_zero (f := p) (by rw [p.tsum_coe]; exact ENNReal.one_ne_top)
  obtain ⟨s, hs⟩ := (t.eventually (ge_mem_nhds h)).exists
  refine ⟨s, le_trans (le_of_eq ?_) hs⟩
  refine Eq.trans ?_ (tsum_subtype {x | x ∉ s} p).symm
  exact tsum_congr fun c => by by_cases hc : c ∈ s <;> simp [Set.indicator, hc]
/-- Counts that sum to at most N + 1 are met by a map from Fin (N + 1). -/
theorem exists_map (s : Finset β) (b0 : β) (a : β → ℕ) (N : ℕ) (h : ∑ b ∈ s, a b ≤ N + 1) :
    ∃ φ : Fin (N + 1) → β, ∀ b ∈ s, (a b : ℝ≥0∞) * ((N + 1 : ℕ) : ℝ≥0∞)⁻¹ ≤ (unif (Fin (N + 1))).map φ b := by
  obtain ⟨e⟩ : Nonempty ((Σ b : s, Fin (a b)) ↪ Fin (N + 1)) := Function.Embedding.nonempty_of_card_le (by
    rw [Fintype.card_sigma, Fintype.card_fin]; simp only [Fintype.card_fin]
    rwa [Finset.sum_coe_sort s a])
  refine ⟨Function.extend e (fun x => (x.1 : β)) fun _ => b0, fun b hb => ?_⟩
  let f : Fin (a b) ↪ Fin (N + 1) := ⟨fun t => e ⟨⟨b, hb⟩, t⟩, fun t t' h => by simpa using e.injective h⟩
  rw [PMF.map_apply]
  refine le_trans (le_of_eq ?_) (ENNReal.sum_le_tsum (Finset.univ.map f))
  rw [Finset.sum_map, Finset.sum_congr rfl (g := fun _ => ((N + 1 : ℕ) : ℝ≥0∞)⁻¹)]
  · simp
  · intro t _
    have : Function.extend e (fun x => (x.1 : β)) (fun _ => b0) (f t) = b := e.injective.extend_apply _ _ _
    rw [if_pos this.symm, PMF.uniformOfFintype_apply, Fintype.card_fin]
theorem exists_coin (p : PMF β) {η : ℝ≥0∞} (h : 0 < η) :
    ∃ (N : ℕ) (φ : Fin (N + 1) → β), far p ((unif (Fin (N + 1))).map φ) ≤ η := by
  have h4 : 0 < η / 4 := ENNReal.div_pos h.ne' (by norm_num)
  obtain ⟨s, hs⟩ := exists_tail p h4
  obtain ⟨N, -, hN⟩ := ENNReal.exists_nat_pos_mul_gt h4.ne' (ENNReal.natCast_ne_top s.card)
  obtain ⟨b0, -⟩ := p.support_nonempty
  let a (b : β) : ℕ := ⌊(p b).toReal * (N + 1 : ℕ)⌋₊
  have one : ∑ b ∈ s, (p b).toReal ≤ 1 := by
    rw [← ENNReal.toReal_sum fun b _ => p.apply_ne_top b, ← ENNReal.toReal_one]
    exact ENNReal.toReal_mono ENNReal.one_ne_top ((ENNReal.sum_le_tsum s).trans p.tsum_coe.le)
  have sum : ∑ b ∈ s, a b ≤ N + 1 := by
    have : ((∑ b ∈ s, a b : ℕ) : ℝ) ≤ (N + 1 : ℕ) := by
      calc ((∑ b ∈ s, a b : ℕ) : ℝ) ≤ ∑ b ∈ s, (p b).toReal * (N + 1 : ℕ) := by
            rw [Nat.cast_sum]; exact Finset.sum_le_sum fun b _ => Nat.floor_le (by positivity)
        _ ≤ 1 * (N + 1 : ℕ) := by rw [← Finset.sum_mul]; gcongr
        _ = _ := one_mul _
    exact_mod_cast this
  obtain ⟨φ, hφ⟩ := exists_map s b0 a N sum
  refine ⟨N, φ, ?_⟩
  set K : ℝ≥0∞ := ((N + 1 : ℕ) : ℝ≥0∞) with hK
  have K0 : K ≠ 0 := by simp [hK]
  have Kt : K ≠ ⊤ := ENNReal.natCast_ne_top _
  have near (b) (hb : b ∈ s) : p b - (unif (Fin (N + 1))).map φ b ≤ K⁻¹ := by
    have : p b * K ≤ ((a b + 1 : ℕ) : ℝ≥0∞) := by
      rw [← ENNReal.toReal_le_toReal (ENNReal.mul_ne_top (p.apply_ne_top b) Kt) (ENNReal.natCast_ne_top _),
        ENNReal.toReal_mul, hK, ENNReal.toReal_natCast, ENNReal.toReal_natCast, Nat.cast_add (a b), Nat.cast_one]
      exact (Nat.lt_floor_add_one _).le
    rw [tsub_le_iff_left]
    calc p b = p b * K * K⁻¹ := by rw [mul_assoc, ENNReal.mul_inv_cancel K0 Kt, mul_one]
      _ ≤ ((a b + 1 : ℕ) : ℝ≥0∞) * K⁻¹ := by gcongr
      _ = a b * K⁻¹ + K⁻¹ := by rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul]
      _ ≤ _ := by gcongr; exact hφ b hb
  have few : (s.card : ℝ≥0∞) * K⁻¹ ≤ η / 4 := by
    calc (s.card : ℝ≥0∞) * K⁻¹ ≤ (K * (η / 4)) * K⁻¹ := by
          gcongr; exact hN.le.trans (by gcongr; rw [hK]; exact_mod_cast Nat.le_succ N)
      _ = η / 4 := by rw [mul_comm K, mul_assoc, ENNReal.mul_inv_cancel K0 Kt, mul_one]
  rw [far_eq]
  calc 2 * ∑' c, (p c - (unif (Fin (N + 1))).map φ c)
      ≤ 2 * ∑' c, ((if c ∈ s then K⁻¹ else 0) + if c ∈ s then 0 else p c) := by
        gcongr with c
        by_cases hc : c ∈ s
        · simpa [hc] using near c hc
        · simp [hc]
    _ ≤ 2 * (η / 4 + η / 4) := by
        rw [ENNReal.tsum_add]; gcongr
        rw [tsum_eq_sum (s := s) fun c hc => if_neg hc, Finset.sum_congr rfl fun c hc => if_pos hc]
        simpa using few
    _ = η := by
        rw [← two_mul, ← mul_assoc, show (2 : ℝ≥0∞) * 2 = 4 by norm_num, ENNReal.mul_div_cancel (by norm_num) (by norm_num)]
end Common.Approx
