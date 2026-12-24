import LowerBounds.Copies.Proof.FilteredRing
/-! # The rounded mean under filtered challenges

The error of one attempt keeps mean 0, and its mean square grows by at most `κ`. -/
noncomputable section
namespace LowerBounds.Copies
open Classical Finset Common LowerBounds.Leak
open scoped ENNReal NNReal
attribute [local irreducible] LowerBounds.Leak.Ball
variable {ℓ τ : ℕ} {ν₀ ν : PMF Poly} {ϰ : ℝ} {St α : Type}

theorem neg_mem_ball {c : Poly} (h : c ∈ Ball τ) : -c ∈ Ball τ := by
  rw [mem_ball] at h ⊢
  exact ⟨fun e => by rcases h.1 e with a | a | a <;> simp [a], by simpa using h.2⟩

namespace Filtered
variable (hν : Filtered ν₀ ν τ ϰ)
include hν

theorem odd {g : Poly → ℝ} (h : ∀ c, g (-c) = -g c) : Ec ν τ g = 0 := by
  have h1 : Ec ν τ (fun c => g (-c)) = Ec ν τ g :=
    sum_nbij' (fun c => -c) (fun c => -c) (fun _ h => neg_mem_ball h) (fun _ h => neg_mem_ball h)
      (fun c _ => neg_neg c) (fun c _ => neg_neg c) fun c _ => by rw [hν.neg c]
  have h2 := Ec_mul (ν := ν) (τ := τ) (-1) g
  simp only [h, neg_one_mul] at h1 h2
  linarith

theorem below_mean {g : Poly → ℝ} (h : ∀ c, 0 ≤ g c) : Ec ν τ g ≤ ϰ * Ec ν₀ τ g := by
  rw [Ec, Ec, mul_sum]
  exact sum_le_sum fun c _ => by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (hν.below c) (h c)

theorem lin (a : Fin 256 → ℝ) : Ec ν τ (Leak.lin a) = 0 := hν.odd fun c => by simp [Leak.lin]

theorem quad (g : ZMod 512 → ℝ) (hg : ∀ x, g (x + 256) = -g x) :
    Ec ν τ (Leak.quad fun e f => g (ix e - ix f)) = 0 := by
  rw [Ec_congr fun c _ => quad_auto g hg c, Ec_sum]
  exact sum_eq_zero fun d hd => by rw [Ec_mul, Ec, hν.flat d (ne_of_mem_erase hd), mul_zero]

theorem lin_sq (a : Fin 256 → ℝ) :
    Ec ν τ (fun c => Leak.lin a c ^ 2) ≤ ∑ e, ϰ * Ec ν₀ τ (fun c => (c e : ℝ) ^ 2) * a e ^ 2 := by
  refine (hν.below_mean fun c => sq_nonneg _).trans (le_of_eq ?_)
  simp only [Ec_lin_sq hν.fair, mul_sum, mul_assoc]

theorem weight_nonneg (e : Fin 256) : 0 ≤ ϰ * Ec ν₀ τ fun c => (c e : ℝ) ^ 2 :=
  mul_nonneg (zero_le_one.trans hν.one_le) (Ec_nonneg fun _ _ => sq_nonneg _)

theorem weight_sum : ∑ e, ϰ * Ec ν₀ τ (fun c => (c e : ℝ) ^ 2) ≤ τ * ϰ := by
  rw [← mul_sum, mul_comm, ← Ec_sum, Ec_congr (g := fun _ => τ * 1) fun c hc => by rw [sum_sq_of_ball hc, mul_one], Ec_mul]
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (Nat.cast_nonneg _) Ec_one_le) (zero_le_one.trans hν.one_le)

theorem lin_quad (a : Fin 256 → ℝ) (m : Fin 256 → Fin 256 → ℝ) :
    Ec ν τ (fun c => Leak.lin a c * Leak.quad m c) = 0 := hν.odd fun c => by simp [Leak.lin, Leak.quad]

theorem quad_sq (m : Fin 256 → Fin 256 → ℝ) {S : ℝ} (hm : ∀ e f, |m e f| ≤ S) :
    Ec ν τ (fun c => Leak.quad m c ^ 2) ≤ 2 * τ ^ 2 * (ϰ * S ^ 2) := by
  have h1 := hν.below_mean (g := fun c => Leak.quad m c ^ 2) fun c => sq_nonneg _
  have h2 := mul_le_mul_of_nonneg_left (Ec_quad_sq (τ := τ) hν.fair m hm) (zero_le_one.trans hν.one_le)
  linarith
end Filtered

/-- The exponential moment over the challenge, for a fixed nonce. -/
theorem step_challengeF (hν : Filtered ν₀ ν τ ϰ) (y s : Vec ℓ ℤ) {S B : ℕ} (hs : size s ≤ S) (i : Fin (ℓ * 256)) {θ m : ℝ}
    (hθ : |θ| * (τ * B + τ ^ 2 * S) ≤ m) (hm : m < 2) :
    mean ν (fun c => ENNReal.ofReal (Real.exp (if c ∈ Ball τ ∧ size y ≤ B then θ * err τ y s i c else 0))) ≤
      ENNReal.ofReal (1 + θ ^ 2 / (2 - m) * (2 * τ ^ 2 * (ϰ * S ^ 2)) + ∑ e, θ ^ 2 / (2 - m) *
        (ϰ * Ec ν₀ τ fun c => (c e : ℝ) ^ 2) * (coef y i.divNat (ix i.modNat + ix e) : ℝ) ^ 2) := by
  have hK : 0 ≤ θ ^ 2 / (2 - m) := div_nonneg (sq_nonneg _) (by linarith)
  have hϰ : 0 ≤ ϰ := zero_le_one.trans hν.one_le
  have hw := hν.weight_nonneg
  by_cases hy : size y ≤ B
  · have hb : ∀ c ∈ Ball τ, Real.exp (θ * err τ y s i c) ≤
        1 + (θ * err τ y s i c + θ ^ 2 / (2 - m) * err τ y s i c ^ 2) := fun c hc => by
      have h1 : |err τ y s i c| ≤ τ * B + τ ^ 2 * S := by
        rw [err_eq hc]
        exact (abs_add_le _ _).trans (add_le_add (abs_lin_le hc fun e => abs_coef_real hy _ _)
          (abs_quad_le hc fun e f => abs_coef_real hs _ _))
      have h2 : |θ * err τ y s i c| ≤ m := by
        rw [abs_mul]; exact (mul_le_mul_of_nonneg_left h1 (abs_nonneg _)).trans hθ
      exact (exp_le_quad h2 hm).trans (le_of_eq (by ring))
    refine (mean_le_of_Ec (τ := τ) _ _ (fun c hc => (Real.exp_pos _).le.trans (hb c hc))
      (fun c hc => by rw [if_pos ⟨hc, hy⟩]; exact ENNReal.ofReal_le_ofReal (hb c hc))
      (fun c hc => by simp [hc])).trans (ENNReal.ofReal_le_ofReal ?_)
    set a : Fin 256 → ℝ := fun e => coef y i.divNat (ix i.modNat + ix e)
    set M : Fin 256 → Fin 256 → ℝ := fun e f => coef s i.divNat (ix i.modNat + ix e - ix f)
    have e1 : Ec ν τ (fun c => θ * err τ y s i c + θ ^ 2 / (2 - m) * err τ y s i c ^ 2) =
        Ec ν τ fun c => θ * (lin a c + quad M c) +
          θ ^ 2 / (2 - m) * (lin a c ^ 2 + (2 * (lin a c * quad M c) + quad M c ^ 2)) :=
      Ec_congr fun c hc => by rw [err_eq hc]; ring
    have e2 : Ec ν τ (quad M) = 0 := by
      have := hν.quad (fun x => coef s i.divNat (ix i.modNat + x)) fun x => by
        rw [← add_assoc, coef_half]; push_cast; rfl
      simpa only [M, add_sub_assoc] using this
    rw [e1, Ec_add, Ec_mul, Ec_mul, Ec_add, Ec_add, Ec_add, Ec_mul, hν.lin, e2, hν.lin_quad]
    have h4 := mul_le_mul_of_nonneg_left (hν.lin_sq a) hK
    have h3 := mul_le_mul_of_nonneg_left (hν.quad_sq M (S := S) fun e f => abs_coef_real hs _ _) hK
    simp only [mul_assoc, ← mul_sum] at h3 h4 ⊢
    linarith
  · simp only [hy, and_false, if_false, Real.exp_zero, Leak.mean_const]
    refine ENNReal.ofReal_le_ofReal ?_
    have : 0 ≤ ∑ e, θ ^ 2 / (2 - m) * (ϰ * Ec ν₀ τ fun c => (c e : ℝ) ^ 2) *
      (coef y i.divNat (ix i.modNat + ix e) : ℝ) ^ 2 := sum_nonneg fun e _ => mul_nonneg (mul_nonneg hK (hw e)) (sq_nonneg _)
    have : 0 ≤ θ ^ 2 / (2 - m) * (2 * τ ^ 2 * (ϰ * S ^ 2)) := by positivity
    linarith

/-- The exponential moment of one attempt. -/
theorem stepF (hν : Filtered ν₀ ν τ ϰ) (P : Signer St α Poly) (y : α → Vec ℓ ℤ) (s : Vec ℓ ℤ) {S B : ℕ} {v : ℝ≥0}
    (hs : size s ≤ S) (hv : P.MeanSq y v) (i : Fin (ℓ * 256)) {θ m κ : ℝ} (hθ : |θ| * (τ * B + τ ^ 2 * S) ≤ m)
    (hm : m < 2) (hκ : θ ^ 2 / (2 - m) * (τ * (ϰ * v) + 2 * τ ^ 2 * (ϰ * S ^ 2)) ≤ κ) (st : St) :
    mean (P.draw st) (fun p => mean ν fun c => ENNReal.ofReal (Real.exp
      ((if c ∈ Ball τ ∧ size (y p.1) ≤ B then θ * err τ (y p.1) s i c else 0) - κ))) ≤ 1 := by
  have hK : 0 ≤ θ ^ 2 / (2 - m) := div_nonneg (sq_nonneg _) (by linarith)
  have hϰ : 0 ≤ ϰ := zero_le_one.trans hν.one_le
  have hw : ∀ e, 0 ≤ θ ^ 2 / (2 - m) * (ϰ * Ec ν₀ τ fun c => (c e : ℝ) ^ 2) :=
    fun e => mul_nonneg hK (hν.weight_nonneg e)
  have h0 : 0 ≤ 1 + θ ^ 2 / (2 - m) * (2 * τ ^ 2 * (ϰ * S ^ 2)) := by positivity
  simp only [sub_eq_add_neg _ κ, Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le, mean_mul_right]
  have h1 : mean (P.draw st) (fun p => mean ν fun c => ENNReal.ofReal (Real.exp
      (if c ∈ Ball τ ∧ size (y p.1) ≤ B then θ * err τ (y p.1) s i c else 0))) ≤ ENNReal.ofReal (Real.exp κ) := by
    refine (Leak.mean_mono _ fun p _ => step_challengeF hν (y p.1) s hs i hθ hm).trans ?_
    simp only [ENNReal.ofReal_add h0 (sum_nonneg fun e _ => mul_nonneg (hw e) (sq_nonneg _)),
      ENNReal.ofReal_sum_of_nonneg fun e _ => mul_nonneg (hw e) (sq_nonneg _), ENNReal.ofReal_mul (hw _), Leak.mean_add,
      Leak.mean_const, Leak.mean_sum, mean_mul_left]
    have h2 : ∀ e, mean (P.draw st) (fun p => ENNReal.ofReal ((coef (y p.1) i.divNat (ix i.modNat + ix e) : ℝ) ^ 2)) ≤
        ENNReal.ofReal v := fun e => by
      rw [ENNReal.ofReal_coe_nnreal]
      refine le_trans (le_of_eq ?_) (hv st (finProdFinEquiv (i.divNat, place (ix i.modNat + ix e))))
      refine congrArg _ (funext fun p => congrArg ENNReal.ofReal ?_)
      exact_mod_cast coef_sq (y p.1) _ _
    refine (add_le_add le_rfl (sum_le_sum fun e _ => mul_le_mul_right (h2 e) _)).trans ?_
    simp only [← ENNReal.ofReal_mul (hw _)]
    rw [← ENNReal.ofReal_sum_of_nonneg fun e _ => mul_nonneg (hw e) v.coe_nonneg,
      ← ENNReal.ofReal_add h0 (sum_nonneg fun e _ => mul_nonneg (hw e) v.coe_nonneg)]
    refine ENNReal.ofReal_le_ofReal (le_trans ?_ (Real.add_one_le_exp κ))
    have h3 := hν.weight_sum
    rw [← sum_mul, ← mul_sum]
    have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h3 hK) v.coe_nonneg
    linarith
  refine (mul_le_mul_left h1 _).trans (le_of_eq ?_)
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]; simp

/-- One side of the tail at one coefficient. -/
theorem sideF (hν : Filtered ν₀ ν τ ϰ) (P : Signer St α Poly) (y : α → Vec ℓ ℤ) (s : Vec ℓ ℤ) {S B : ℕ} {v : ℝ≥0} (hτ : 0 < τ)
    (hv0 : 0 < v) (hs : size s ≤ S) (hv : P.MeanSq y v) (i : Fin (ℓ * 256)) (Q : ℕ) (st : St) {σ : ℝ} (hσ : |σ| = 1) :
    (P.run ν Q st).toOuterMeasure
        {L | Regular τ B y L ∧ (τ * Q : ℝ) / 2 ≤ σ * (L.map fun p => err τ (y p.1) s i p.2).sum} ≤
      ENNReal.ofReal (Real.exp (-(τ * Q) / (8 * (ϰ * v) + 16 * τ * (ϰ * S ^ 2) + 2 * τ * (B + τ * S)))) := by
  have hτ' : (0 : ℝ) < τ := by exact_mod_cast hτ
  have hv' : (0 : ℝ) < v := hv0
  have hϰ : 0 < ϰ := zero_lt_one.trans_le hν.one_le
  set W : ℝ := ϰ * v + 2 * τ * (ϰ * S ^ 2) with hW
  set U : ℝ := τ * B + τ ^ 2 * S with hU
  have hW0 : 0 < W := by positivity
  have hU0 : 0 ≤ U := by positivity
  have hD : (8 * (ϰ * v) + 16 * τ * (ϰ * S ^ 2) + 2 * τ * (B + τ * S) : ℝ) = 8 * W + 2 * U := by rw [hW, hU]; ring
  have hD0 : 0 < 8 * W + 2 * U := by positivity
  have hσ2 : σ ^ 2 = 1 := by rw [← sq_abs, hσ, one_pow]
  rw [hD, neg_div]
  refine tail P ν (fun p => (if p.2 ∈ Ball τ ∧ size (y p.1) ≤ B then 4 / (8 * W + 2 * U) * σ * err τ (y p.1) s i p.2
    else 0) - τ / (8 * W + 2 * U)) (stepF hν P y s hs hv i (m := 4 * U / (8 * W + 2 * U)) ?_ ?_ ?_) Q st _ _ ?_
  · rw [abs_mul, hσ, abs_of_pos (by positivity), ← hU]; exact le_of_eq (by ring)
  · rw [div_lt_iff₀ hD0]; linarith
  · have e : (τ * (ϰ * v) + 2 * τ ^ 2 * (ϰ * S ^ 2) : ℝ) = τ * W := by rw [hW]; ring
    have e2 : 2 - 4 * U / (8 * W + 2 * U) = 16 * W / (8 * W + 2 * U) := by field_simp; ring
    rw [e, e2, mul_pow, hσ2]
    exact le_of_eq (by field_simp; ring)
  · rintro L ⟨hL, h⟩ hn
    rw [sum_map_sub, hn, List.map_congr_left (g := fun p => 4 / (8 * W + 2 * U) * σ * err τ (y p.1) s i p.2)
      fun p hp => if_pos (hL p hp), List.sum_map_mul_left, mul_assoc]
    have := mul_le_mul_of_nonneg_left h (show 0 ≤ 4 / (8 * W + 2 * U) by positivity)
    refine le_trans (le_of_eq ?_) (sub_le_sub_right this _)
    field_simp; ring

theorem filteredIsCeiling : FilteredIsCeiling := by
  intro ℓ τ Q S B v ϰ ν₀ ν hτ hQ hv0 hν St α P st y s hs hv
  have := prob_union (P.run ν Q st) {L | average τ (Leak.shown y s L) ≠ s ∧ ∀ p ∈ L, size (y p.1) ≤ B} _ _ _
    (Real.exp_pos _).le ?_ (fun i => sideF hν P y s (B := B) hτ hv0 hs hv i Q st (σ := 1) abs_one)
    (fun i => sideF hν P y s (B := B) hτ hv0 hs hv i Q st (σ := -1) (by simp))
  · refine this.trans (le_of_eq ?_)
    simp only [boundAt, bound, Fintype.card_fin]
    push_cast
    congr 4; ring
  rintro L hL ⟨hne, hB⟩
  have hR : Regular τ B y L := fun p hp => ⟨hν.ball p.2 (mem_of_mem_run _ _ _ _ L hL p hp).1, hB p hp⟩
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hne
  refine ⟨i, ?_⟩
  have hn := length_of_mem_run P ν Q st L hL
  have hpos : (0 : ℝ) < τ * Q := by positivity
  by_contra hc
  simp only [Set.mem_ofPred_eq, hR, true_and, not_or, not_le] at hc
  apply hi
  have e : (L.map fun p => err τ (y p.1) s i p.2).sum =
      (((Leak.shown y s L).map fun p => scale (conj p.1) p.2 i).sum : ℤ) - Q * (τ * (s i : ℝ)) := by
    simp only [err, sum_map_sub, hn, Leak.shown, List.map_map, Int.cast_list_sum]
    rfl
  rw [e] at hc
  have hl : (Leak.shown y s L).length = Q := by simp [Leak.shown, hn]
  rw [average, hl, round_eq_iff, Set.mem_Ico, le_div_iff₀ hpos, div_lt_iff₀ hpos]
  constructor <;> linarith [hc.1, hc.2]

end LowerBounds.Copies
