import LowerBounds.Leak.Proof.Signs
import LowerBounds.Leak.Proof.Ring
/-! # The rounded mean

The error of one attempt has mean 0, mean square at most `τ v + 2 τ² S²` and size at most `τ B + τ² S`. Bernstein's
argument bounds its exponential moment, and the tail of the sum follows. -/
noncomputable section
namespace LowerBounds.Leak
open Classical Finset Common
open scoped ENNReal NNReal
attribute [local irreducible] Ball
variable {ℓ τ : ℕ} {ν : PMF Poly} {St α : Type}

/-- The error of one attempt at coefficient `i`: `(c* (y + c s))_i - τ s_i`. -/
def err (τ : ℕ) (y s : Vec ℓ ℤ) (i : Fin (ℓ * 256)) (c : Poly) : ℝ :=
  (scale (conj c) (y + scale c s) i : ℤ) - τ * (s i : ℝ)

theorem sum_offDiag (F : Fin 256 → Fin 256 → ℝ) :
    ∑ p ∈ univ.offDiag, F p.1 p.2 = ∑ e, ∑ f ∈ univ.erase e, F e f := by
  have h : (univ : Finset (Fin 256)).offDiag = (univ ×ˢ univ).filter fun p => p.1 ≠ p.2 := by ext p; simp
  rw [h, sum_filter, sum_product]
  refine sum_congr rfl fun e _ => ?_
  rw [← sum_filter]
  exact sum_congr (by ext f; simp [eq_comm]) fun _ _ => rfl

theorem err_eq {c : Poly} (h : c ∈ Ball τ) (y s : Vec ℓ ℤ) (i : Fin (ℓ * 256)) :
    err τ y s i c = lin (fun e => coef y i.divNat (ix i.modNat + ix e)) c +
      quad (fun e f => coef s i.divNat (ix i.modNat + ix e - ix f)) c := by
  rw [err, scale_conj, ← sum_sq_of_ball h, lin, quad,
    sum_offDiag fun e f => (c e : ℝ) * c f * (coef s i.divNat (ix i.modNat + ix e - ix f) : ℤ)]
  simp only [look_eq]
  push_cast
  rw [sum_mul, ← sum_sub_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun e _ => ?_
  simp only [mul_add, mul_sum, mul_assoc]
  ring

theorem abs_coef_real {v : Vec ℓ ℤ} {B : ℕ} (h : size v ≤ B) (j : Fin ℓ) (k : ZMod 512) : |(coef v j k : ℝ)| ≤ B := by
  have : |coef v j k| ≤ (B : ℤ) := (abs_coef_le v j k).trans (by exact_mod_cast h)
  exact_mod_cast this

/-- The exponential moment over the challenge, for a fixed nonce. -/
theorem step_challenge (hν : Fair ν) (y s : Vec ℓ ℤ) {S B : ℕ} (hs : size s ≤ S) (i : Fin (ℓ * 256)) {θ m : ℝ}
    (hθ : |θ| * (τ * B + τ ^ 2 * S) ≤ m) (hm : m < 2) :
    mean ν (fun c => ENNReal.ofReal (Real.exp (if c ∈ Ball τ ∧ size y ≤ B then θ * err τ y s i c else 0))) ≤
      ENNReal.ofReal (1 + θ ^ 2 / (2 - m) * (2 * τ ^ 2 * S ^ 2) + ∑ e, θ ^ 2 / (2 - m) *
        Ec ν τ (fun c => (c e : ℝ) ^ 2) * (coef y i.divNat (ix i.modNat + ix e) : ℝ) ^ 2) := by
  have hK : 0 ≤ θ ^ 2 / (2 - m) := div_nonneg (sq_nonneg _) (by linarith)
  have hw : ∀ e, 0 ≤ Ec ν τ fun c => (c e : ℝ) ^ 2 := fun e => Ec_nonneg fun _ _ => sq_nonneg _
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
    rw [e1, Ec_add, Ec_mul, Ec_mul, Ec_add, Ec_add, Ec_add, Ec_mul, Ec_lin hν, Ec_quad hν, Ec_lin_quad hν, Ec_lin_sq hν]
    have h3 := mul_le_mul_of_nonneg_left (Ec_quad_sq (τ := τ) hν M (S := S) fun e f => abs_coef_real hs _ _) hK
    simp only [mul_assoc, ← mul_sum] at h3 ⊢
    linarith
  · simp only [hy, and_false, if_false, Real.exp_zero, mean_const]
    refine ENNReal.ofReal_le_ofReal ?_
    have : 0 ≤ ∑ e, θ ^ 2 / (2 - m) * Ec ν τ (fun c => (c e : ℝ) ^ 2) *
      (coef y i.divNat (ix i.modNat + ix e) : ℝ) ^ 2 := sum_nonneg fun e _ => mul_nonneg (mul_nonneg hK (hw e)) (sq_nonneg _)
    have : 0 ≤ θ ^ 2 / (2 - m) * (2 * τ ^ 2 * S ^ 2) := by positivity
    linarith

/-- The exponential moment of one attempt. -/
theorem step (hν : Fair ν) (P : Signer St α Poly) (y : α → Vec ℓ ℤ) (s : Vec ℓ ℤ) {S B : ℕ} {v : ℝ≥0}
    (hs : size s ≤ S) (hv : P.MeanSq y v) (i : Fin (ℓ * 256)) {θ m κ : ℝ} (hθ : |θ| * (τ * B + τ ^ 2 * S) ≤ m)
    (hm : m < 2) (hκ : θ ^ 2 / (2 - m) * (τ * v + 2 * τ ^ 2 * S ^ 2) ≤ κ) (st : St) :
    mean (P.draw st) (fun p => mean ν fun c => ENNReal.ofReal (Real.exp
      ((if c ∈ Ball τ ∧ size (y p.1) ≤ B then θ * err τ (y p.1) s i c else 0) - κ))) ≤ 1 := by
  have hK : 0 ≤ θ ^ 2 / (2 - m) := div_nonneg (sq_nonneg _) (by linarith)
  have hw : ∀ e, 0 ≤ θ ^ 2 / (2 - m) * Ec ν τ fun c => (c e : ℝ) ^ 2 :=
    fun e => mul_nonneg hK (Ec_nonneg fun _ _ => sq_nonneg _)
  have h0 : 0 ≤ 1 + θ ^ 2 / (2 - m) * (2 * τ ^ 2 * S ^ 2) := by positivity
  simp only [sub_eq_add_neg _ κ, Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le, mean_mul_right]
  have h1 : mean (P.draw st) (fun p => mean ν fun c => ENNReal.ofReal (Real.exp
      (if c ∈ Ball τ ∧ size (y p.1) ≤ B then θ * err τ (y p.1) s i c else 0))) ≤ ENNReal.ofReal (Real.exp κ) := by
    refine (mean_mono _ fun p _ => step_challenge hν (y p.1) s hs i hθ hm).trans ?_
    simp only [ENNReal.ofReal_add h0 (sum_nonneg fun e _ => mul_nonneg (hw e) (sq_nonneg _)),
      ENNReal.ofReal_sum_of_nonneg fun e _ => mul_nonneg (hw e) (sq_nonneg _), ENNReal.ofReal_mul (hw _), mean_add,
      mean_const, mean_sum, mean_mul_left]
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
    have h3 : ∑ e, Ec ν τ (fun c => (c e : ℝ) ^ 2) ≤ τ := by
      rw [← Ec_sum, Ec_congr (g := fun _ => τ * 1) fun c hc => by rw [sum_sq_of_ball hc, mul_one], Ec_mul]
      exact mul_le_of_le_one_right (Nat.cast_nonneg _) Ec_one_le
    rw [← sum_mul, ← mul_sum]
    have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h3 hK) v.coe_nonneg
    linarith
  refine (mul_le_mul_left h1 _).trans (le_of_eq ?_)
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]; simp

theorem sum_map_sub {β : Type} (f : β → ℝ) (k : ℝ) : ∀ L : List β,
    (L.map fun x => f x - k).sum = (L.map f).sum - L.length * k
  | [] => by simp
  | x :: L => by simp only [List.map_cons, List.sum_cons, sum_map_sub f k L, List.length_cons]; push_cast; ring

/-- One side of the tail at one coefficient. -/
theorem side (hν : Fair ν) (P : Signer St α Poly) (y : α → Vec ℓ ℤ) (s : Vec ℓ ℤ) {S B : ℕ} {v : ℝ≥0} (hτ : 0 < τ)
    (hv0 : 0 < v) (hs : size s ≤ S) (hv : P.MeanSq y v) (i : Fin (ℓ * 256)) (Q : ℕ) (st : St) {σ : ℝ} (hσ : |σ| = 1) :
    (P.run ν Q st).toOuterMeasure
        {L | Regular τ B y L ∧ (τ * Q : ℝ) / 2 ≤ σ * (L.map fun p => err τ (y p.1) s i p.2).sum} ≤
      ENNReal.ofReal (Real.exp (-(τ * Q) / (8 * v + 16 * τ * S ^ 2 + 2 * τ * (B + τ * S)))) := by
  have hτ' : (0 : ℝ) < τ := by exact_mod_cast hτ
  have hv' : (0 : ℝ) < v := hv0
  set W : ℝ := v + 2 * τ * S ^ 2 with hW
  set U : ℝ := τ * B + τ ^ 2 * S with hU
  have hW0 : 0 < W := by positivity
  have hU0 : 0 ≤ U := by positivity
  have hD : (8 * v + 16 * τ * S ^ 2 + 2 * τ * (B + τ * S) : ℝ) = 8 * W + 2 * U := by rw [hW, hU]; ring
  have hD0 : 0 < 8 * W + 2 * U := by positivity
  have hσ2 : σ ^ 2 = 1 := by rw [← sq_abs, hσ, one_pow]
  rw [hD, neg_div]
  refine tail P ν (fun p => (if p.2 ∈ Ball τ ∧ size (y p.1) ≤ B then 4 / (8 * W + 2 * U) * σ * err τ (y p.1) s i p.2
    else 0) - τ / (8 * W + 2 * U)) (step hν P y s hs hv i (m := 4 * U / (8 * W + 2 * U)) ?_ ?_ ?_) Q st _ _ ?_
  · rw [abs_mul, hσ, abs_of_pos (by positivity), ← hU]; exact le_of_eq (by ring)
  · rw [div_lt_iff₀ hD0]; linarith
  · have e : (τ * v + 2 * τ ^ 2 * S ^ 2 : ℝ) = τ * W := by rw [hW]; ring
    have e2 : 2 - 4 * U / (8 * W + 2 * U) = 16 * W / (8 * W + 2 * U) := by field_simp; ring
    rw [e, e2, mul_pow, hσ2]
    exact le_of_eq (by field_simp; ring)
  · rintro L ⟨hL, h⟩ hn
    rw [sum_map_sub, hn, List.map_congr_left (g := fun p => 4 / (8 * W + 2 * U) * σ * err τ (y p.1) s i p.2)
      fun p hp => if_pos (hL p hp), List.sum_map_mul_left, mul_assoc]
    have := mul_le_mul_of_nonneg_left h (show 0 ≤ 4 / (8 * W + 2 * U) by positivity)
    refine le_trans (le_of_eq ?_) (sub_le_sub_right this _)
    field_simp; ring

theorem averaging : Averaging := by
  intro ℓ τ Q S B v St α P st ν y s hτ hQ hv0 hν hs hv
  have := prob_union (P.run ν Q st) {L | average τ (shown y s L) ≠ s ∧ Regular τ B y L} _ _ _ (Real.exp_pos _).le ?_
    (fun i => side hν P y s (B := B) hτ hv0 hs hv i Q st (σ := 1) abs_one)
    (fun i => side hν P y s (B := B) hτ hv0 hs hv i Q st (σ := -1) (by simp))
  · simpa [bound] using this
  rintro L hL ⟨hne, hR⟩
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hne
  refine ⟨i, ?_⟩
  have hn := length_of_mem_run P ν Q st L hL
  have hpos : (0 : ℝ) < τ * Q := by positivity
  by_contra hc
  simp only [Set.mem_ofPred_eq, hR, true_and, not_or, not_le] at hc
  apply hi
  have e : (L.map fun p => err τ (y p.1) s i p.2).sum =
      (((shown y s L).map fun p => scale (conj p.1) p.2 i).sum : ℤ) - Q * (τ * (s i : ℝ)) := by
    simp only [err, sum_map_sub, hn, shown, List.map_map, Int.cast_list_sum]
    rfl
  rw [e] at hc
  have hl : (shown y s L).length = Q := by simp [shown, hn]
  rw [average, hl, round_eq_iff, Set.mem_Ico, le_div_iff₀ hpos, div_lt_iff₀ hpos]
  constructor <;> linarith [hc.1, hc.2]

theorem insiders : Insiders := by
  intro ℓ τ Q S B T v w St α P st ν y s hτ hQ hT hv0 hν hs hw hsum
  have hT' : (0 : ℝ≥0) < T := by exact_mod_cast hT
  obtain ⟨h, -, hh⟩ := exists_le_of_sum_le (s := (univ : Finset (Fin T))) (f := w) (g := fun _ => v / T)
    ⟨⟨0, hT⟩, mem_univ _⟩ (by
      rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_div_cancel₀ _ hT'.ne']; exact hsum)
  refine ⟨h, ?_⟩
  have e : ∀ L, shownToInsiders h y s L = shown (y · h) s L := fun L =>
    List.map_congr_left fun p _ => by rw [← add_sum_erase _ _ (mem_univ h)]; congr 1; abel
  simp only [e]
  exact averaging ℓ τ Q S B (v / T) St α P st ν (y · h) s hτ hQ (div_pos hv0 hT') hν hs
    fun st i => (hw h st i).trans (by exact_mod_cast hh)

end LowerBounds.Leak
