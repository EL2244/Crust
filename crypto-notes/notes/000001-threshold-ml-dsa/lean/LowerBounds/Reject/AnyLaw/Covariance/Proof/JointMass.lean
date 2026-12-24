import LowerBounds.Reject.AnyLaw.Covariance.Proof.JointIndex
import LowerBounds.Reject.Gauss.Proof.Challenge
/-! # All parties as one piece -/
noncomputable section
namespace LowerBounds.Reject.AnyLaw.Covariance
open MeasureTheory ProbabilityTheory Real Set
open LowerBounds.Reject.Gauss (Vec width65 Hard)
open scoped ENNReal NNReal

variable {T : ℕ} {D : Type} [MeasurableSpace D]

/-- A hard pair leaves room for a shift of total length 0.020277, split between the blocks. -/
theorem hard_split {ρ₁ ρ₂ : ℝ} (h1 : 0 < ρ₁) (h2 : 0 < ρ₂) (h : Hard ρ₂ ρ₁) :
    ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ a + b = 0.020277 ∧ a ≤ 11 / 28 * 0.020277 / 6.3 * ρ₁ ∧ b ≤ 17 / 28 * 0.020277 / 1.41 * ρ₂ := by
  have l := Gauss.hard_line h
  have e1 := Real.log_le_sub_one_of_pos (show 0 < ρ₁ / 6.3 by positivity)
  have e2 := Real.log_le_sub_one_of_pos (show 0 < ρ₂ / 1.41 by positivity)
  rw [log_div h1.ne' (by norm_num)] at e1
  rw [log_div h2.ne' (by norm_num)] at e2
  refine ⟨min (11 / 28 * 0.020277 / 6.3 * ρ₁) 0.020277, 0.020277 - min (11 / 28 * 0.020277 / 6.3 * ρ₁) 0.020277,
    le_min (by positivity) (by norm_num), sub_nonneg.2 (min_le_right _ _), by ring, min_le_left _ _, ?_⟩
  rcases min_choice (11 / 28 * 0.020277 / 6.3 * ρ₁) 0.020277 with e | e <;> rw [e]
  · have key : 28 ≤ 11 * (ρ₁ / 6.3) + 17 * (ρ₂ / 1.41) := by linarith
    norm_num at key ⊢; linarith
  · rw [sub_self]; positivity

/-- On each polynomial the parties' traces sum to at most the nonce's. -/
theorem narrow_trace {P : Parties T D (Vec 11 256) (Vec 11 256)} (hN : Narrow P) {C : Matrix (Fin 256) (Fin 256) ℝ}
    (hC : ChallengeOk 49 C) (d : D) (r : Fin 11) :
    ∑ j, trace C (P.pieceDist j d) r ≤ ENNReal.ofReal (width65 r ^ 2 * (256 * 49)) := by
  have one : ∀ b, ∑ j, evariance (fun y : Vec 11 256 => ∑ a, C a b * y (r, a)) (P.pieceDist j d) ≤
      ENNReal.ofReal (width65 r ^ 2 * ∑ a, C a b ^ 2) := fun b => by
    have := hN d fun rk => if rk.1 = r then C rk.2 b else 0
    simpa only [Fintype.sum_prod_type, ite_mul, mul_ite, zero_mul, mul_zero, ite_pow, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ,
      if_true, mul_pow, Finset.mul_sum] using this
  unfold trace
  rw [Finset.sum_comm]
  refine (Finset.sum_le_sum fun b _ => one b).trans (le_of_eq ?_)
  rw [← ENNReal.ofReal_sum_of_nonneg fun b _ => by positivity, ← Finset.mul_sum, Finset.sum_comm, hC.1]
  norm_num

theorem sum_blocks (a b : ℝ) : ∑ r, blocks a b r = 5 * a + 6 * b := by
  simp [blocks, Fin.sum_univ_succ]; ring

/-- The joint envelope has the bound for one piece, with a total of `T` times 0.020277 and `49 Ω r / 256 ≤ h` for each term. -/
theorem joint_under (h1 : OnePiece) {P : Parties T D (Vec 11 256) (Vec 11 256)} {C : D → Matrix (Fin 256) (Fin 256) ℝ}
    (hP : P.Ok) (hM : Mldsa65 P C) (hN : Narrow P) (d : D) {K k₁ k₂ ν h : ℝ} (hK : 0 < K) (hk₁ : 0 < k₁) (hk₂ : K < k₂)
    (hν : depth K / (k₂ - K) ≤ ν) (hh : 49 * 0.020277 / 1280 ≤ h) :
    ∃ Ω : Fin (T * 11) → ℝ, (∀ r, 0 ≤ Ω r) ∧ (∀ r, 49 * Ω r / 256 ≤ h) ∧ ∑ r, Ω r = T * 0.020277 ∧
      Under (∫⁻ z, P.lowJoint (tail K) d z ∂Measure.pi fun _ => P.vol) (fall 256 49 K k₁ h Ω)
        (rest K k₁ k₂ ν h (T * 0.020277)) (k₂ * h) := by
  obtain ⟨hv, hC, hk⟩ := hM
  choose ρ₁ ρ₂ p1 p2 hard key using hk
  choose a b a0 b0 ab ha hb using fun j => hard_split (p1 j) (p2 j) (hard j)
  have hf : ∀ j, Measurable (P.piece j d) := fun j => (hP.2.2.2.1 j).1.comp measurable_prodMk_left
  have hm : ∀ j, ∫⁻ y, P.piece j d y = 1 := fun j => hv ▸ (hP.2.2.2.1 j).2 d
  set ρ : Fin T → Fin 11 → ℝ := fun j => blocks (ρ₁ j) (ρ₂ j) with hρ
  set ω : Fin T → Fin 11 → ℝ := fun j => blocks (a j / 5) (b j / 6) with hω
  have ρ0 : ∀ j r, 0 < ρ j r := fun j r => by simp only [hρ, blocks]; split_ifs; exacts [p1 j, p2 j]
  have ω0 : ∀ j r, 0 ≤ ω j r := fun j r => by
    have := a0 j; have := b0 j
    simp only [hω, blocks]; split_ifs <;> positivity
  have ω1 : ∀ j r, 49 * ω j r / 256 ≤ h := fun j r => by
    have := a0 j; have := b0 j; have := ab j
    simp only [hω, blocks]; split_ifs <;> linarith
  let t : Fin 11 → ℝ := blocks (11 / 28 * 0.020277 / 6.3 / 5 / (256 * 49)) (17 / 28 * 0.020277 / 1.41 / 6 / (256 * 49))
  have ωt : ∀ j r, ω j r / (256 * 49 * ρ j r) ≤ t r := fun j r => by
    rw [div_le_iff₀ (by have := ρ0 j r; positivity)]
    have := ha j; have := hb j
    simp only [hω, hρ, t, blocks]; split_ifs <;> linarith
  have hsum : ∑ r : Fin (T * 11), ω (finProdFinEquiv.symm r).1 (finProdFinEquiv.symm r).2 = T * 0.020277 := by
    rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
    simp only [Equiv.symm_apply_apply, hω, sum_blocks]
    rw [Finset.sum_congr rfl fun j _ => show 5 * (a j / 5) + 6 * (b j / 6) = 0.020277 by linarith [ab j]]
    simp
  refine ⟨fun r => ω (finProdFinEquiv.symm r).1 (finProdFinEquiv.symm r).2, fun r => ω0 _ _, fun r => ω1 _ _, hsum, ?_⟩
  have main := h1 (T * 11) 256 (C d) (jointDensity fun j => P.piece j d)
    (fun r => ρ (finProdFinEquiv.symm r).1 (finProdFinEquiv.symm r).2)
    (fun r => ω (finProdFinEquiv.symm r).1 (finProdFinEquiv.symm r).2) 49 K k₁ k₂ ν h (by norm_num) (by norm_num) (hC d).1
    (measurable_jointDensity hf) (jointDensity_mass hf hm) (fun r => ρ0 _ _) hK hk₁ hk₂ hν (fun r => ω0 _ _) ?_
    (lt_of_lt_of_le (by norm_num) hh) fun r => by exact_mod_cast ω1 _ _
  · rw [hsum] at main
    obtain ⟨μ, m1, m2, m3, m4⟩ := main
    refine ⟨μ, m1, m2, m3, le_trans ?_ (by exact_mod_cast m4)⟩
    refine le_of_eq_of_le ?_ (mass_joint (fun j => P.piece j d) (C d) ρ _)
    simp only [Parties.lowJoint, hv, (hC d).2, funext key, hρ]
  · rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
    simp only [Equiv.symm_apply_apply, trace_joint hf hm]
    calc ∑ r, ∑ j, ENNReal.ofReal ((ω j r / (((256 : ℕ) : ℝ) * 49 * ρ j r)) ^ 2) *
            trace (C d) (volume.withDensity fun y => P.piece j d y) r
        ≤ ∑ r, ENNReal.ofReal (t r ^ 2) * ENNReal.ofReal (width65 r ^ 2 * (256 * 49)) := by
          refine Finset.sum_le_sum fun r _ => le_trans ?_ (mul_le_mul_right (narrow_trace hN (hC d).1 d r) _)
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun j _ => mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) (by rw [Parties.pieceDist, hv])
          have := ρ0 j r; have := ω0 j r
          exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast ωt j r) 2
      _ ≤ 1 := by
          simp_rw [← ENNReal.ofReal_mul (sq_nonneg _)]
          rw [← ENNReal.ofReal_sum_of_nonneg fun r _ => by positivity, ENNReal.ofReal_le_one]
          simp [t, blocks, width65, Fin.sum_univ_succ]; norm_num

end LowerBounds.Reject.AnyLaw.Covariance
