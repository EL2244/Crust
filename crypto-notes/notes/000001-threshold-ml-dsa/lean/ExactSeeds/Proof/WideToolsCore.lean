import Gyre.Band.Proof.WaveCore
/-! # Averaging the masks that stay shut, where the set of shown places reads the masks

The set of places that show may depend on the masks, as long as it does not change when the masks outside it are drawn
again. A test then meets a sum of characters with coefficients. Its mean is bounded by moduli, or by squares with a weight
on each set of places. -/
set_option linter.unusedSectionVars false
noncomputable section
namespace ExactSeeds.Proof.Wide
open Finset Gyre.Band.Core
open scoped BigOperators

/-- The Cauchy-Schwarz inequality for a mean over two variables. -/
theorem expect_two_le {α β : Type} [Fintype α] [Fintype β] (f g : α → β → ℝ) :
    𝔼 a, 𝔼 b, f a b * g a b ≤ √((𝔼 a, 𝔼 b, f a b ^ 2) * 𝔼 a, 𝔼 b, g a b ^ 2) := by
  refine Real.le_sqrt_of_sq_le ?_
  have h := expect_mul_sq_le_sq_mul_sq (univ ×ˢ univ) (fun o : α × β => f o.1 o.2) fun o => g o.1 o.2
  simpa only [expect_product] using h

variable {F I K M N V : Type} [CommRing F] [Fintype F] [DecidableEq F] [Fintype I] [DecidableEq I] [Fintype K]
  [DecidableEq K] [Fintype M] [Nonempty M] [Fintype N] [Nonempty N] [Fintype V] [Nonempty V] {ψ : AddChar F ℂ}
  {L : (I → F) → K → F} {L' : (K → F) → I → F} {η : I → M → F} {θ : N → F} {y : V → I → M → F} {w : V → K → N → F}
  {p : V → (I → M) × (K → N) → Finset I × Finset K} {D : V → (I → M) × (K → N) → ℝ}
  (adjoint : ∀ v y, ∑ k, v k * L y k = ∑ i, L' v i * y i)
  (hy : ∀ v m i, i ∉ (p v m).1 → ∃ c, ∀ a, y v i a = c + η i a)
  (hw : ∀ v m k, k ∉ (p v m).2 → ∃ c, ∀ a, w v k a = c - θ a)
  (hp : ∀ v (m m' : (I → M) × (K → N)), (∀ i ∈ (p v m).1, m.1 i = m'.1 i) → (∀ k ∈ (p v m).2, m.2 k = m'.2 k) →
    p v m' = p v m ∧ D v m' = D v m)
  (S : Finset (K → F))
include adjoint hy hw hp

theorem average_all (v : V) :
    𝔼 m : (I → M) × (K → N), (∑ f ∈ S, ψ (∑ k, f k * (L (fun i => y v i (m.1 i)) k - w v k (m.2 k)))) * (D v m : ℂ) =
      𝔼 m : (I → M) × (K → N), rho ψ L L' η θ (p v m).1 (p v m).2 S (fun i => y v i (m.1 i))
        (fun k => w v k (m.2 k)) m * (D v m : ℂ) := by
  have cut (X : Finset I × Finset K → (I → M) × (K → N) → ℂ) : 𝔼 m, X (p v m) m * (D v m : ℂ) =
      ∑ r, 𝔼 m, X r m * (if p v m = r then (D v m : ℂ) else 0) := by
    rw [← expect_sum_comm]
    exact expect_congr rfl fun m _ => by simp only [mul_ite, mul_zero, sum_ite_eq, mem_univ, if_true]
  rw [cut fun _ m => ∑ f ∈ S, ψ (∑ k, f k * (L (fun i => y v i (m.1 i)) k - w v k (m.2 k))),
    cut fun r m => rho ψ L L' η θ r.1 r.2 S (fun i => y v i (m.1 i)) (fun k => w v k (m.2 k)) m]
  refine sum_congr rfl fun r _ => ?_
  by_cases h : ∃ m, p v m = r
  · obtain ⟨m₀, rfl⟩ := h
    refine average adjoint (hy v m₀) (hw v m₀) S _ fun m m' => ?_
    by_cases e : p v m = p v m₀
    · obtain ⟨a, b⟩ := hp v m (splice (p v m₀).1 (p v m₀).2 m m') (fun i hi => (if_pos (e ▸ hi)).symm)
        fun k hk => (if_pos (e ▸ hk)).symm
      rw [a, b]
    · rw [if_neg e, if_neg fun e' => e ?_]
      exact (hp v (splice (p v m₀).1 (p v m₀).2 m m') m (fun i hi => if_pos (e' ▸ hi))
        fun k hk => if_pos (e' ▸ hk)).1.trans e'
  · simp only [if_neg fun e => h ⟨_, e⟩, mul_zero]

theorem gap_rho : ‖𝔼 v, 𝔼 m : (I → M) × (K → N),
      (∑ f ∈ S, ψ (∑ k, f k * (L (fun i => y v i (m.1 i)) k - w v k (m.2 k)))) * (D v m : ℂ)‖ ≤
    𝔼 v, 𝔼 m : (I → M) × (K → N), ‖rho ψ L L' η θ (p v m).1 (p v m).2 S (fun i => y v i (m.1 i))
      (fun k => w v k (m.2 k)) m‖ * |D v m| := by
  refine (norm_expect_le _).trans (expect_le_expect fun v _ => ?_)
  rw [average_all adjoint hy hw hp S v]
  refine (norm_expect_le _).trans_eq (expect_congr rfl fun m _ => ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]

/-- The bound by moduli. -/
theorem gap_moduli (h1 : ∀ v m, |D v m| ≤ 1) : ‖𝔼 v, 𝔼 m : (I → M) × (K → N),
      (∑ f ∈ S, ψ (∑ k, f k * (L (fun i => y v i (m.1 i)) k - w v k (m.2 k)))) * (D v m : ℂ)‖ ≤
    ∑ f ∈ S, 𝔼 v, 𝔼 m, ‖coef ψ L' η θ (p v m).1 (p v m).2 f‖ := by
  refine (gap_rho adjoint hy hw hp S).trans ?_
  simp only [← expect_sum_comm]
  refine expect_le_expect fun v _ => expect_le_expect fun m _ => ?_
  exact (mul_le_of_le_one_right (norm_nonneg _) (h1 v m)).trans (norm_rho_le ..)

/-- The bound by squares, with a positive weight on each pair of sets of places. -/
theorem gap_squares (hψ : ψ.IsPrimitive) (ω : Finset I × Finset K → ℝ) (ω0 : ∀ r, 0 < ω r)
    (flat : ∀ g : (I → F) → (K → F) → (I → M) × (K → N) → ℂ,
      (𝔼 v, 𝔼 m : (I → M) × (K → N), g (fun i => y v i (m.1 i)) (fun k => w v k (m.2 k)) m) =
        𝔼 v, 𝔼 m : (I → M) × (K → N), 𝔼 u, g (fun i => y v i (m.1 i)) u m) :
    ‖𝔼 v, 𝔼 m : (I → M) × (K → N),
      (∑ f ∈ S, ψ (∑ k, f k * (L (fun i => y v i (m.1 i)) k - w v k (m.2 k)))) * (D v m : ℂ)‖ ≤
    √((𝔼 v, 𝔼 m, D v m ^ 2 / ω (p v m)) * ∑ r, ω r * ∑ f ∈ S, ‖coef ψ L' η θ r.1 r.2 f‖ ^ 2) := by
  let R (r : Finset I × Finset K) (v : V) (m : (I → M) × (K → N)) : ℝ :=
    ‖rho ψ L L' η θ r.1 r.2 S (fun i => y v i (m.1 i)) (fun k => w v k (m.2 k)) m‖
  have each (r : Finset I × Finset K) : (𝔼 v, 𝔼 m, R r v m ^ 2) = ∑ f ∈ S, ‖coef ψ L' η θ r.1 r.2 f‖ ^ 2 := by
    have h := flat fun y w m => ((‖rho ψ L L' η θ r.1 r.2 S y w m‖ ^ 2 : ℝ) : ℂ)
    simp only [rho, parseval hψ, Fintype.expect_const] at h
    exact Complex.ofReal_injective (by simpa only [Complex.ofReal_expect, rho, R] using h)
  have cs := expect_two_le (fun v m => |D v m| / √(ω (p v m))) fun v m => √(ω (p v m)) * R (p v m) v m
  refine (gap_rho adjoint hy hw hp S).trans (le_trans (le_of_eq ?_) (cs.trans (Real.sqrt_le_sqrt ?_)))
  · refine expect_congr rfl fun v _ => expect_congr rfl fun m _ => ?_
    rw [← mul_assoc, div_mul_cancel₀ _ (Real.sqrt_pos.2 (ω0 _)).ne', mul_comm]
  · simp only [div_pow, mul_pow, sq_abs, Real.sq_sqrt (ω0 _).le]
    refine mul_le_mul_of_nonneg_left ?_ (expect_nonneg fun _ _ => expect_nonneg fun _ _ =>
      div_nonneg (sq_nonneg _) (ω0 _).le)
    simp only [← each, mul_expect, ← expect_sum_comm]
    exact expect_le_expect fun v _ => expect_le_expect fun m _ => single_le_sum
      (f := fun r => ω r * R r v m ^ 2) (fun r _ => mul_nonneg (ω0 r).le (sq_nonneg _)) (mem_univ _)

omit adjoint hy hw hp in
/-- The sum over all pairs of sets of places, weighed by `σ` and `τ` for each member. -/
theorem sum_pairs (a : K → ℝ) (b : I → ℝ) (σ τ : ℝ) :
    ∑ r : Finset I × Finset K, σ ^ #r.1 * τ ^ #r.2 * ((∏ k ∈ r.2ᶜ, a k) * ∏ i ∈ r.1ᶜ, b i) =
      (∏ k, (a k + τ)) * ∏ i, (b i + σ) := by
  rw [← sum_sets, ← sum_sets, sum_mul_sum, sum_comm, ← Fintype.sum_prod_type']
  exact sum_congr rfl fun r _ => by ring
end ExactSeeds.Proof.Wide
