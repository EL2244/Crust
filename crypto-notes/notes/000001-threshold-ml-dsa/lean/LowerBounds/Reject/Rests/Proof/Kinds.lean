import LowerBounds.Reject.Rests.Proof.Energy
/-! # One score and latents as cells -/
noncomputable section
namespace LowerBounds.Reject.Rests
open MeasureTheory ProbabilityTheory Real Finset
open LowerBounds.Reject.Masked
open scoped ENNReal NNReal InnerProductSpace

variable {T R n M : ℕ} {D : Type} [MeasurableSpace D] {S : Model T R n M D} {v : Fin T → Fin M → ℝ} {τ : ℝ}

theorem pair_eq (hS : S.Ok τ) (A : Matrix (Fin n) (Fin n) ℝ) (g : Euc ((Fin M ⊕ Fin T) × (Fin R × Fin n)))
    (y : Euc (Fin T × (Fin R × Fin n))) (h : Fin T) (x : Fin M → ℝ) :
    pair S (S.piecesOf y h) (act A (comb (S.hiddenOf g) x)) = ⟪row h y, lin (scale S) A (lift T x) g⟫_ℝ / T := by
  have hT : (0 : ℝ) < T := by exact_mod_cast h.pos
  have e : ∀ c, comb (S.hiddenOf g) x c = S.spread c.1 * ⟪lift T x, slice c g⟫_ℝ := fun c => by
    simp [comb, Model.hiddenOf, PiLp.inner_apply, Fintype.sum_sum_type, lift, slice_apply, mul_sum, mul_comm, mul_left_comm,
      mul_assoc]
  rw [pair, PiLp.inner_apply, sum_div]
  refine sum_congr rfl fun c _ => ?_
  have hw := (hS.2.2.2.2.1 c.1).ne'
  have hr : √(T : ℝ) ≠ 0 := (sqrt_pos.2 hT).ne'
  simp only [act, e, Model.piecesOf, lin_apply, scale, row, RCLike.inner_apply, conj_trivial, mul_left_comm _ (S.spread _),
    ← mul_sum]
  rw [← mul_self_sqrt hT.le, sqrt_mul_self (sqrt_nonneg _)]
  field_simp

theorem cells_score (hS : S.Ok τ) (hr : Reads S v .score) :
    Cells S v (fun d (_ : Unit) => S.chal d) (fun d (_ : Unit) => S.chal d) 1 (n * τ) (τ ^ 2) where
  meas _ := hS.2.1
  size d _ := (hS.2.2.2.2.2.2 d).1
  stretch d _ := stretch_of (sq_nonneg _) (hS.2.2.2.2.2.2 d).2
  split d x := ⟨fun _ _ => x, fun _ => ‖x‖ ^ 2, fun _ => ⟨Subsingleton.pairwise, fun _ => rfl, sq_nonneg _⟩, by simp,
    fun u c => by
      simp only [univ_unique, sum_singleton, real_inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
      rcases eq_or_ne (app (S.chal d) u) 0 with h | h
      · simp [h]
      · exact le_of_eq (by field_simp)⟩
  reads d g y y' h := hr d _ _ _ fun i => by rw [pair_eq hS, pair_eq hS, h i ()]
  holds d := ⟨fun _ => 1, fun u => by simp⟩

theorem cells_latent (hS : S.Ok τ) (hr : Reads S v .latent) : ∃ (n₀ : ℕ) (C : Fin n₀ → Matrix (Fin 2) (Fin n) ℝ),
    n = n₀ + n₀ ∧ Cells S v (fun _ => rot) (fun _ => C) 2 n (n / 2) := by
  obtain ⟨⟨n₀, hn⟩, hc, hr⟩ := hr
  obtain ⟨C, h1, h2⟩ := roots_holds n n₀ hn
  refine ⟨n₀, C, hn, fun _ _ _ => measurable_const, fun _ j => (h1 j).1, fun _ j => (h1 j).2, fun _ => h2 R,
    fun d g y y' h => hr d _ _ _ fun i j => by rw [pair_eq hS, pair_eq hS, h i j], fun d => ?_⟩
  obtain ⟨c, hc⟩ := hc d
  refine ⟨c, fun u => ?_⟩
  ext q
  simp only [hc, app, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply,
    sum_mul, mul_sum, mul_assoc]
  exact sum_comm

theorem energy_holds : Energy := by
  intro T R n M D _ S ψ v k τ ε w θ hI hθ
  have hτ := hI.1.2.2.2.2.2.1
  obtain ⟨hn, -⟩ := Final.exists_weight hI.2.2.1.ne'
  obtain ⟨-, -, -, -, hr, -, -, -, h1, h2⟩ := id hI
  cases k
  · have e : w * τ ^ 2 / (n * τ) = τ * w / n := by field_simp
    have := energy_of hI (cells_score hI.1 hr) (by positivity) (by positivity) (by rw [e]; push_cast; linarith) hθ
    simp only [e, Nat.cast_one, one_mul, Fintype.card_unique, mul_one] at this
    rwa [show 1 - τ * w / n + 2 * (τ * w / n) = 1 + τ * w / n by ring] at this
  · obtain ⟨n₀, C, h0, hc⟩ := cells_latent hI.1 hr
    have e : 2 * (w * (n / 2) / n) = w := by field_simp
    have := energy_of hI hc (by positivity) hn (by push_cast; rwa [e]) hθ
    simp only [Nat.cast_ofNat, e, sub_add_cancel, Fintype.card_fin] at this
    rwa [show (T : ℝ) * n₀ = T * n / 2 by rw [h0]; push_cast; ring] at this

end LowerBounds.Reject.Rests
