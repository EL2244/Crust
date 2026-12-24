import Moulin.Proof.Links.Base.EachLaw
import MoulinMajority.Proof.Findings.Plan
open Common Shared.Gauss.Numbers Moulin
noncomputable section
namespace MoulinMajority.Find
open Classical Finset Shared.Games Moulin.Proof
open scoped ENNReal

theorem theta_le_of {s : ℝ} (hs : 0 < s) (h : 10 ≤ s ^ 2) (u : ℝ) :
    Gauss.theta s u ≤ s * √(2 * Real.pi) * (1 + 1 / 2 ^ 280) := by
  have e := Smoothing.theta_le (pow_pos hs 2) u
  have ee := Smoothing.eps_le_of_ten_le h
  have t : Gauss.theta s u = Smoothing.theta (s ^ 2) u := rfl
  rw [t]
  refine e.trans ?_
  rw [mul_comm (2 * Real.pi), Real.sqrt_mul (sq_nonneg s), Real.sqrt_sq hs.le]
  gcongr

set_option exponentiation.threshold 400 in
theorem factor_ge {s : ℝ} (hs : 0 < s) (h : 10 ≤ s ^ 2) (u : ℝ) :
    ENNReal.ofReal (1 + 1 / 2 ^ 280)⁻¹ ≤ ENNReal.ofReal (s * √(2 * Real.pi) / Gauss.theta s u) := by
  refine ENNReal.ofReal_le_ofReal ?_
  have tp := Gauss.theta_pos hs u
  have sp : 0 < s * √(2 * Real.pi) := by positivity
  rw [le_div_iff₀ tp, inv_mul_le_iff₀ (by positivity)]
  have := theta_le_of hs h u
  linarith [mul_comm (s * √(2 * Real.pi)) (1 + 1 / 2 ^ 280)]

theorem pow_le_of_small {ε : ℝ} (n : ℕ) (h0 : 0 ≤ ε) (h1 : n * ε ≤ 1) : (1 + ε) ^ n ≤ 1 + 2 * (n * ε) := by
  have a : (1 + ε) ^ n ≤ Real.exp ε ^ n := pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp ε]) _
  rw [← Real.exp_nat_mul] at a
  have b := (abs_le.1 (Real.abs_exp_sub_one_le (x := n * ε) (by rw [abs_le]; constructor <;> nlinarith [Nat.cast_nonneg (α := ℝ) n]))).2
  rw [abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) h0)] at b
  linarith

set_option exponentiation.threshold 400 in
theorem factors_le : (1 + 1 / 2 ^ 280 : ℝ) ^ 2816 ≤ 1 + 1 / 2 ^ 240 := by
  refine (pow_le_of_small 2816 (by positivity) (by norm_num)).trans ?_
  norm_num

set_option exponentiation.threshold 400 in
theorem normal_mass {s₁ s₂ : ℝ} (p₁ : 0 < s₁) (p₂ : 0 < s₂) (h₁ : 10 ≤ s₁ ^ 2) (h₂ : 10 ≤ s₂ ^ 2)
    (μ : RealPair) : ∑' y, Chain.Dither.normal s₁ s₂ μ y ≤ .ofReal (1 + 1 / 2 ^ 240) := by
  set c : ℝ≥0∞ := (∏ k, .ofReal (s₁ * √(2 * Real.pi) / Gauss.theta s₁ (μ.1 k))) *
    ∏ k, .ofReal (s₂ * √(2 * Real.pi) / Gauss.theta s₂ (μ.2 k)) with hc
  have hg (y : Pair) : gaussAt s₁ s₂ μ y = c * Chain.Dither.normal s₁ s₂ μ y := by
    rw [gaussAt, pair_apply, each_apply, each_apply, Chain.Dither.normal, hc, mul_mul_mul_comm,
      ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    exact congrArg₂ _ (Finset.prod_congr rfl fun k _ => Chain.Dither.gauss_dens p₁ _ _)
      (Finset.prod_congr rfl fun k _ => Chain.Dither.gauss_dens p₂ _ _)
  have one : c * ∑' y, Chain.Dither.normal s₁ s₂ μ y = 1 := by
    rw [← ENNReal.tsum_mul_left]; simp only [← hg]; exact PMF.tsum_coe _
  set L : ℝ≥0∞ := ENNReal.ofReal (1 + 1 / 2 ^ 280)⁻¹ with hL
  have low : L ^ (5 * 256) * L ^ (6 * 256) ≤ c := by
    rw [hc]
    refine mul_le_mul' ?_ ?_
    · calc L ^ (5 * 256) = ∏ _k : Fin (5 * 256), L := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        _ ≤ _ := Finset.prod_le_prod' fun k _ => factor_ge p₁ h₁ _
    · calc L ^ (6 * 256) = ∏ _k : Fin (6 * 256), L := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        _ ≤ _ := Finset.prod_le_prod' fun k _ => factor_ge p₂ h₂ _
  have Lpos : L ≠ 0 := by rw [hL, ne_eq, ENNReal.ofReal_eq_zero, not_le]; positivity
  have LL : L ^ 2816 * ∑' y, Chain.Dither.normal s₁ s₂ μ y ≤ 1 := by
    rw [← one, show 2816 = 5 * 256 + 6 * 256 from rfl, pow_add]; exact mul_le_mul_left low _
  have Lt : L ^ 2816 ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofReal_ne_top
  have inv : (L ^ 2816)⁻¹ = ENNReal.ofReal ((1 + 1 / 2 ^ 280) ^ 2816) := by
    rw [hL, ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_inv_of_pos (by positivity), inv_pow, inv_inv]
  calc ∑' y, Chain.Dither.normal s₁ s₂ μ y ≤ (L ^ 2816)⁻¹ := by
        rw [ENNReal.le_inv_iff_mul_le, mul_comm]; exact LL
    _ ≤ _ := by rw [inv]; exact ENNReal.ofReal_le_ofReal factors_le

theorem modP_zero_sub (x : Both Fp) : modP (0 : Pair) - -x = x := by
  rw [sub_neg_eq_add]
  have : modP (0 : Pair) = 0 := by
    unfold modP
    refine Prod.ext ?_ ?_ <;> funext k <;> exact Int.cast_zero
  rw [this, zero_add]

theorem residue_eq (r : Row) (x : Both Fp) (d : Pair) :
    residue r x d = centred (Chain.Dither.residues r 0 (-x) d) := by
  have := Chain.Dither.blank_e r 0 (-x) d
  rw [modP_zero_sub] at this
  exact this.symm

def weightOf (r : Row) (x : Both Fp) (F : Pair → ℝ≥0∞) (p : Both Fp × Pair) : ℝ≥0∞ := unif (Both Fp) p.1 *
  Chain.Dither.normal (Chain.width r.d1) (Chain.width r.d2) (Chain.centre r (Chain.Dither.blank 0 (-x) p.1)) p.2 *
    F (centred p.1)

theorem step_pointwise {r : Row} (hr : Thin r) (x : Both Fp) (F : Pair → ℝ≥0∞) :
    mean (dither r) (fun d => F (residue r x d)) ≤ .ofReal (Chain.Dither.chain ^ 2816) * ∑' d,
      weightOf r x F (Chain.Dither.residues r 0 (-x) d, Chain.Dither.rounded r 0 (-x) d) := by
  rw [← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun d => ?_
  dsimp only
  rw [residue_eq]
  have e := hr.dither_le 0 (-x) d
  calc dither r d * F (centred (Chain.Dither.residues r 0 (-x) d))
      ≤ (.ofReal (Chain.Dither.chain ^ 2816) * (unif (Both Fp) (Chain.Dither.residues r 0 (-x) d) *
        Chain.Dither.normal (Chain.width r.d1) (Chain.width r.d2)
          (Chain.centre r (Chain.Dither.blank 0 (-x) (Chain.Dither.residues r 0 (-x) d)))
          (Chain.Dither.rounded r 0 (-x) d))) * F (centred (Chain.Dither.residues r 0 (-x) d)) := by gcongr
    _ = _ := by simp only [weightOf]; ring

theorem step_pairs (r : Row) (x : Both Fp) (F : Pair → ℝ≥0∞) :
    ∑' d, weightOf r x F (Chain.Dither.residues r 0 (-x) d, Chain.Dither.rounded r 0 (-x) d) ≤
      ∑' e, unif (Both Fp) e * F (centred e) * ∑' y, Chain.Dither.normal (Chain.width r.d1) (Chain.width r.d2)
        (Chain.centre r (Chain.Dither.blank 0 (-x) e)) y := by
  refine (ENNReal.tsum_comp_le_tsum_of_injective (Chain.Dither.pair_injective r 0 (-x)) (weightOf r x F)).trans_eq ?_
  rw [ENNReal.tsum_prod']
  refine tsum_congr fun e => ?_
  rw [← ENNReal.tsum_mul_left]
  refine tsum_congr fun y => ?_
  simp only [weightOf]; ring

theorem residue_step {r : Row} (hr : Thin r) (x : Both Fp) (F : Pair → ℝ≥0∞) :
    mean (dither r) (fun d => F (residue r x d)) ≤
      .ofReal Chain.dithered * mean (unif (Both Fp)) fun e => F (centred e) := by
  obtain ⟨⟨p₁, h₁⟩, ⟨p₂, h₂⟩⟩ := And.intro hr.1.width hr.2.width
  have m : ∑' e, unif (Both Fp) e * F (centred e) * ∑' y, Chain.Dither.normal (Chain.width r.d1)
      (Chain.width r.d2) (Chain.centre r (Chain.Dither.blank 0 (-x) e)) y ≤
      (∑' e, unif (Both Fp) e * F (centred e)) * .ofReal (1 + 1 / 2 ^ 240) := by
    rw [← ENNReal.tsum_mul_right]
    exact ENNReal.tsum_le_tsum fun e => by gcongr; exact normal_mass p₁ p₂ h₁ h₂ _
  have hd : ENNReal.ofReal Chain.dithered =
      ENNReal.ofReal (Chain.Dither.chain ^ 2816) * ENNReal.ofReal (1 + 1 / 2 ^ 240) := by
    rw [← ENNReal.ofReal_mul (pow_nonneg Chain.Dither.chain_pos.le _)]; rfl
  calc mean (dither r) (fun d => F (residue r x d))
      ≤ .ofReal (Chain.Dither.chain ^ 2816) * ∑' d, weightOf r x F
          (Chain.Dither.residues r 0 (-x) d, Chain.Dither.rounded r 0 (-x) d) := step_pointwise hr x F
    _ ≤ .ofReal (Chain.Dither.chain ^ 2816) * ∑' e, unif (Both Fp) e * F (centred e) * ∑' y,
          Chain.Dither.normal (Chain.width r.d1) (Chain.width r.d2)
            (Chain.centre r (Chain.Dither.blank 0 (-x) e)) y := by
        gcongr; exact step_pairs r x F
    _ ≤ .ofReal (Chain.Dither.chain ^ 2816) * ((∑' e, unif (Both Fp) e * F (centred e)) * .ofReal (1 + 1 / 2 ^ 240)) := by
        gcongr
    _ = _ := by rw [hd, mean]; ring

theorem mean_each_succ' {β : Type} {n : ℕ} (P : Fin (n + 1) → PMF β) (g : (Fin (n + 1) → β) → ℝ≥0∞) :
    mean (each (n + 1) P) g = mean (P 0) fun b => mean (each n fun i => P i.succ) fun w => g (Fin.cons b w) :=
  Base.Engine.Base.mean_each_succ P g
theorem mean_mono' {β : Type} (p : PMF β) {g h : β → ℝ≥0∞} (e : ∀ b, g b ≤ h b) : mean p g ≤ mean p h :=
  ENNReal.tsum_le_tsum fun b => by gcongr; exact e b
theorem mean_const_mul {β : Type} (p : PMF β) (c : ℝ≥0∞) (g : β → ℝ≥0∞) : mean p (fun b => c * g b) = c * mean p g := by
  unfold mean; rw [← ENNReal.tsum_mul_left]; exact tsum_congr fun b => by ring
theorem cons_map {β γ : Type} {n : ℕ} (f : Fin (n + 1) → β → γ) (b : β) (w : Fin n → β) :
    (fun k => f k ((Fin.cons b w : Fin (n + 1) → β) k)) = (Fin.cons (f 0 b) (fun k => f k.succ (w k)) : Fin (n + 1) → γ) := by
  funext k; refine Fin.cases ?_ (fun j => ?_) k <;> simp

theorem residueLaw : ResidueLaw := by
  intro r hr m
  induction m with
  | zero =>
    intro x F
    rw [pow_zero, one_mul]
    have e0 : (each 0 fun _ => dither r) = PMF.pure (Fin.elim0 : Fin 0 → Pair) := rfl
    have e1 : (each 0 fun _ => unif (Both Fp)) = PMF.pure (Fin.elim0 : Fin 0 → Both Fp) := rfl
    rw [e0, e1]
    simp only [mean, PMF.pure_apply, ite_mul, one_mul, zero_mul, tsum_ite_eq]
    refine le_of_eq (congrArg F (funext fun k => k.elim0))
  | succ m ih =>
    intro x F
    rw [mean_each_succ' (fun _ => dither r), mean_each_succ' (fun _ => unif (Both Fp))]
    set G : Pair → ℝ≥0∞ := fun z => mean (each m fun _ => unif (Both Fp)) fun e => F (Fin.cons z fun k => centred (e k))
    calc _ ≤ mean (dither r) (fun b => .ofReal Chain.dithered ^ m * G (residue r (x 0) b)) := by
          refine mean_mono' _ fun b => ?_
          have := ih (fun k => x k.succ) (fun z => F (Fin.cons (residue r (x 0) b) z))
          simp only [G]
          refine le_of_eq_of_le ?_ this
          refine tsum_congr fun w => congrArg (HMul.hMul _) ?_
          dsimp only
          rw [cons_map (fun k d => residue r (x k) d)]
      _ = .ofReal Chain.dithered ^ m * mean (dither r) (fun b => G (residue r (x 0) b)) := mean_const_mul ..
      _ ≤ .ofReal Chain.dithered ^ m * (.ofReal Chain.dithered * mean (unif (Both Fp)) fun e => G (centred e)) := by
          gcongr; exact residue_step hr (x 0) G
      _ = _ := by
          rw [← mul_assoc, ← pow_succ]
          refine congrArg (HMul.hMul _) ?_
          unfold mean
          refine tsum_congr fun a => congrArg (HMul.hMul _) ?_
          simp only [G]
          unfold mean
          refine tsum_congr fun w => congrArg (HMul.hMul _) ?_
          rw [cons_map (fun _ e => centred e)]
