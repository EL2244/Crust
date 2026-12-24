import LowerBounds.Epochs.Proof.One
import LowerBounds.Looks.Proof.Dual
import Mathlib.Analysis.InnerProductSpace.Completion
/-! # The three sentences of the bound -/
noncomputable section
namespace LowerBounds.Epochs
open Finset Function LowerBounds.Looks
open scoped BigOperators InnerProductSpace

variable {E : ℕ} {N T r : Fin E → ℕ}

namespace Scheme
variable {H H' : Type} [SeminormedAddCommGroup H] [InnerProductSpace ℝ H] [SeminormedAddCommGroup H'] [InnerProductSpace ℝ H']

/-- The same scheme in another space. -/
def map (X : Scheme H N T) (L : H →ₗᵢ[ℝ] H') : Scheme H' N T := ⟨L X.key, fun e S i => L (X.part e S i)⟩

theorem seen_map (X : Scheme H N T) (L : H →ₗᵢ[ℝ] H') (u : Reader N r) : (X.map L).seen u = L '' X.seen u := by
  ext x
  constructor
  · rintro ⟨e, S, ⟨i, hi, rfl⟩ | rfl⟩
    · exact ⟨_, ⟨e, S, .inl ⟨i, hi, rfl⟩⟩, rfl⟩
    · exact ⟨_, ⟨e, S, .inr rfl⟩, by simp [map]⟩
  · rintro ⟨_, ⟨e, S, ⟨i, hi, rfl⟩ | rfl⟩, rfl⟩
    · exact ⟨e, S, .inl ⟨i, hi, rfl⟩⟩
    · exact ⟨e, S, .inr (by simp [map])⟩

theorem error_map (X : Scheme H N T) (L : H →ₗᵢ[ℝ] H') (u : Reader N r) : (X.map L).error u = X.error u := by
  rw [error, seen_map, show L '' X.seen u = L.toLinearMap '' X.seen u from rfl, Submodule.span_image, Submodule.map_coe]
  exact Metric.infDist_image L.isometry

theorem size_map (X : Scheme H N T) (L : H →ₗᵢ[ℝ] H') (e : Fin E) : (X.map L).size e = X.size e := by simp [size, map]

omit [InnerProductSpace ℝ H] in
theorem size_nonneg (X : Scheme H N T) (e : Fin E) : 0 ≤ X.size e := expect_nonneg fun _ _ => sq_nonneg _

omit [InnerProductSpace ℝ H] in
theorem finite_seen (X : Scheme H N T) (u : Reader N r) : (X.seen u).Finite := by
  refine (Set.finite_range fun p : Σ e, Sets (N e) (T e) × Option (Fin (N e)) =>
    p.2.2.elim (X.key - ∑ i ∈ p.2.1.1, X.part p.1 p.2.1 i) (X.part p.1 p.2.1)).subset ?_
  rintro _ ⟨e, S, ⟨i, -, rfl⟩ | rfl⟩
  exacts [⟨⟨e, S, some i⟩, rfl⟩, ⟨⟨e, S, none⟩, rfl⟩]

end Scheme

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem exists_unit (X : Scheme H N T) (u : Reader N r) :
    ∃ φ : H, (∀ x ∈ X.seen u, ⟪x, φ⟫_ℝ = 0) ∧ X.error u ≤ ⟪X.key, φ⟫_ℝ ∧ ‖φ‖ ^ 2 ≤ 1 := by
  have := (X.finite_seen u).to_subtype
  obtain ⟨w, h1, h2, h3⟩ := exists_part (fun x : X.seen u => x.1) X.key
  rw [Subtype.range_coe] at h1
  refine ⟨‖w‖⁻¹ • w, fun x hx => by rw [real_inner_smul_right, h2 ⟨x, hx⟩, mul_zero], ?_, ?_⟩
  · have := Metric.infDist_le_dist_of_mem (x := X.key) h1
    rw [dist_eq_norm, sub_sub_cancel] at this
    refine this.trans_eq ?_
    rw [real_inner_smul_right, h3]
    by_cases h0 : ‖w‖ = 0
    · simp [h0]
    · field_simp
  · rw [norm_smul, norm_inv, norm_norm]
    exact pow_le_one₀ (by positivity) (inv_mul_le_one_of_le₀ le_rfl (norm_nonneg w))

theorem of_forms {τ σ v t g b₀ b : ℝ} (hσ : 0 < σ) (hτ : σ ≤ τ) (ht : 0 < t) (h0 : 0 < b₀) (hb : 0 ≤ b)
    (h : ∀ α β, (τ * (α / t + β * g)) ^ 2 ≤ v * (α ^ 2 * b₀ + β ^ 2 * b)) :
    (b = 0 → g ^ 2 = 0) ∧ 1 / (t ^ 2 * b₀) + g ^ 2 / b ≤ v / σ ^ 2 := by
  have τ0 := hσ.trans_le hτ
  refine ⟨fun z => ?_, ?_⟩
  · have := h 0 1
    simp only [z, zero_div, one_mul, zero_add, mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul,
      mul_pow] at this
    exact le_antisymm (by nlinarith [pow_pos τ0 2]) (sq_nonneg g)
  · have := h (1 / (t * b₀)) (g / b)
    have A0 : 0 < 1 / (t ^ 2 * b₀) + g ^ 2 / b := by positivity
    rw [show 1 / (t * b₀) / t + g / b * g = 1 / (t ^ 2 * b₀) + g ^ 2 / b by field_simp,
      show (1 / (t * b₀)) ^ 2 * b₀ + (g / b) ^ 2 * b = 1 / (t ^ 2 * b₀) + g ^ 2 / b by
        rcases hb.eq_or_lt with rfl | hb <;> [simp; skip] <;> field_simp, mul_pow, sq (_ + _), ← mul_assoc] at this
    rw [le_div_iff₀' (by positivity)]
    exact le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hσ.le hτ 2) A0.le) (le_of_mul_le_mul_right this A0)

theorem split_of (X : Scheme H N T) (hs : Sized N T r) {σ : ℝ} (hσ : 0 < σ) (φ : Reader N r → H)
    (h1 : ∀ u, ∀ x ∈ X.seen u, ⟪x, φ u⟫_ℝ = 0) (h2 : σ ≤ 𝔼 u, ⟪X.key, φ u⟫_ℝ) (h3 : 𝔼 u, ‖φ u‖ ^ 2 ≤ 1) : ∃ b₀ b, Shares N T r b₀ b ∧
    σ ^ 2 ≤ b₀ * ‖X.key‖ ^ 2 ∧ ∀ e, 1 / (T e ^ 2 * b₀) + G (N e) (T e) (r e) / b e ≤ X.size e / σ ^ 2 := by
  have : ∀ e, Nonempty (Sets (N e) (r e)) := fun e => sets_nonempty ((hs e).1.le.trans (hs e).2)
  have hτ : σ ≤ ⟪X.key, avg φ⟫_ℝ := by rwa [inner_avg]
  have h0 : 0 < ‖avg φ‖ ^ 2 := by
    refine pow_pos (norm_pos_iff.2 fun z => ?_) 2
    rw [z, inner_zero_right] at hτ
    linarith
  have key : ∀ e, (𝔼 U, ‖given φ e U - avg φ‖ ^ 2 = 0 → √(G (N e) (T e) (r e)) ^ 2 = 0) ∧ 1 / (T e ^ 2 * ‖avg φ‖ ^ 2) +
      √(G (N e) (T e) (r e)) ^ 2 / 𝔼 U, ‖given φ e U - avg φ‖ ^ 2 ≤ X.size e / σ ^ 2 := fun e => by
    refine of_forms hσ hτ (Nat.cast_pos.2 (Nat.zero_lt_of_lt (hs e).1)) h0 (expect_nonneg fun _ _ => sq_nonneg _) fun α β => ?_
    have := one_epoch (hs e).1 (hs e).2 (X.part e) (given φ e) (fun U => ⟪X.key, given φ e U⟫_ℝ)
      (fun S U i hi hU => by
        rw [given, inner_avg]
        exact expect_eq_zero fun u _ => h1 _ _ ⟨e, S, .inl ⟨i, mem_inter.2 ⟨hi, by rwa [update_self]⟩, rfl⟩⟩)
      (fun S U => by
        rw [← sum_inner, eq_comm, ← sub_eq_zero, ← inner_sub_left, given, inner_avg]
        exact expect_eq_zero fun u _ => h1 _ _ ⟨e, S, .inr rfl⟩) α β
    rwa [← inner_avg, avg_given] at this
  simp only [Real.sq_sqrt (G_nonneg ..)] at key
  exact ⟨_, _, ⟨h0, fun e => ⟨expect_nonneg fun _ _ => sq_nonneg _, (key e).1⟩, (split φ).trans h3⟩,
    (pow_le_pow_left₀ hσ.le (hτ.trans (real_inner_le_norm _ _)) 2).trans_eq (by ring), fun e => (key e).2⟩

theorem split_normed (X : Scheme H N T) (hs : Sized N T r) (hσ : 0 < X.meanError r) : ∃ b₀ b, Shares N T r b₀ b ∧
    X.meanError r ^ 2 ≤ b₀ * ‖X.key‖ ^ 2 ∧ ∀ e, 1 / (T e ^ 2 * b₀) + G (N e) (T e) (r e) / b e ≤ X.size e / X.meanError r ^ 2 := by
  have : ∀ e, Nonempty (Sets (N e) (r e)) := fun e => sets_nonempty ((hs e).1.le.trans (hs e).2)
  choose φ h1 h2 h3 using fun u : Reader N r => exists_unit X u
  exact split_of X hs hσ φ h1 (expect_le_expect fun u _ => h2 u) (expect_le univ_nonempty fun u _ => h3 u)

theorem split_holds : ClaimSplit := fun H _ _ E N T r X hs hσ => by
  let L : H →ₗᵢ[ℝ] SeparationQuotient H := ⟨(SeparationQuotient.mkCLM ℝ H).toLinearMap, fun _ => rfl⟩
  have e : (X.map L).meanError r = X.meanError r := by simp only [Scheme.meanError, Scheme.error_map]
  simpa only [e, Scheme.size_map, show ‖(X.map L).key‖ = ‖X.key‖ from L.norm_map _] using split_normed (X.map L) hs (e ▸ hσ)

theorem budget_holds : ClaimBudget := fun H _ _ E N T r X hs hσ => by
  obtain ⟨b₀, b, ⟨h0, hb, sum⟩, -, h⟩ := split_holds H E N T r X hs hσ
  have s2 : 0 < X.meanError r ^ 2 := by positivity
  have first : ∀ e, 0 < 1 / (T e ^ 2 * b₀) := fun e => by have := Nat.zero_lt_of_lt (hs e).1; positivity
  have pos : ∀ e, 0 < X.size e := fun e =>
    (div_pos_iff_of_pos_right s2).1 ((add_pos_of_pos_of_nonneg (first e) (div_nonneg (G_nonneg ..) (hb e).1)).trans_le (h e))
  refine ⟨pos, le_trans (sum_le_sum (g := fun e => b e / X.meanError r ^ 2) fun e _ => ?_) ?_⟩
  · rcases (hb e).1.eq_or_lt with z | p
    · simp [(hb e).2 z.symm, ← z]
    · have : G (N e) (T e) (r e) / b e ≤ X.size e / X.meanError r ^ 2 := by linarith [first e, h e]
      rw [div_le_div_iff₀ p s2] at this
      rw [div_le_div_iff₀ (pos e) s2]
      linarith
  · rw [← sum_div]
    exact div_le_div_of_nonneg_right (by linarith) s2.le

theorem tangent {x b : ℝ} (hb : 0 ≤ b) (h : b = 0 → x = 0) (c : ℝ) : 2 * c * x - c ^ 2 * b ≤ x ^ 2 / b := by
  rcases hb.eq_or_lt with z | p
  · simp [h z.symm, ← z]
  · rw [le_div_iff₀ p]; nlinarith [sq_nonneg (x - c * b)]

theorem equal_of {E N T r : ℕ} (hE : 1 ≤ E) (hr : r < T) {m b₀ : ℝ} {b v : Fin E → ℝ} (hm : 0 < m)
    (hb : Shares (fun _ => N) (fun _ => T) (fun _ => r) b₀ b) (h : ∀ e, 1 / (T ^ 2 * b₀) + G N T r / b e ≤ v e / m) :
    m * many N T r E ≤ 𝔼 e, v e := by
  have : Nonempty (Fin E) := ⟨⟨0, hE⟩⟩
  obtain ⟨h0, hb, sum⟩ := hb
  have E0 : (0 : ℝ) < E := Nat.cast_pos.2 hE
  have T0 : (0 : ℝ) < T := Nat.cast_pos.2 (Nat.zero_lt_of_lt hr)
  set A := 1 / T + √(E * G N T r) with hA
  have each : ∀ e, 2 * A * (1 / T) - A ^ 2 * b₀ + (2 * (√E * A) * √(G N T r) - (√E * A) ^ 2 * b e) ≤ v e / m := fun e => by
    have t1 := tangent (x := 1 / T) h0.le (fun z => absurd z h0.ne') A
    have t2 := tangent (x := √(G N T r)) (hb e).1 (fun z => by rw [(hb e).2 z, Real.sqrt_zero]) (√E * A)
    rw [Real.sq_sqrt (G_nonneg ..)] at t2
    rw [show (1 / T : ℝ) ^ 2 / b₀ = 1 / (T ^ 2 * b₀) by field_simp] at t1
    linarith [h e]
  have a := expect_le_expect (s := univ) fun e _ => each e
  simp only [expect_add_distrib, expect_sub_distrib, expect_const univ_nonempty, ← mul_expect, ← expect_div] at a
  rw [Fintype.expect_eq_sum_div_card b, Fintype.card_fin, mul_pow, Real.sq_sqrt E0.le, le_div_iff₀' hm,
    show E * A ^ 2 * ((∑ e, b e) / E) = A ^ 2 * ∑ e, b e by field_simp] at a
  refine le_trans (mul_le_mul_of_nonneg_left ?_ hm.le) a
  have e : A * A = A * (1 / T + √E * √(G N T r)) := by rw [← Real.sqrt_mul E0.le]
  change A ^ 2 ≤ _
  nlinarith [mul_le_mul_of_nonneg_left sum (sq_nonneg A)]

theorem equal_holds : ClaimEqual := fun H _ _ E N T r X hE hr hN => by
  have m0 : 0 ≤ X.meanError fun _ => r := expect_nonneg fun _ _ => Metric.infDist_nonneg
  rcases m0.eq_or_lt with z | hσ
  · rw [← z, zero_pow two_ne_zero, zero_mul]
    exact expect_nonneg fun e _ => X.size_nonneg e
  obtain ⟨b₀, b, hb, -, h⟩ := split_holds H E _ _ (fun _ => r) X (fun _ => ⟨hr, hN⟩) hσ
  exact equal_of hE hr (pow_pos hσ 2) hb h

end LowerBounds.Epochs
