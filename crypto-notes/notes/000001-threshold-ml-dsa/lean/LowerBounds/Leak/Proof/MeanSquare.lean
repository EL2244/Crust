import LowerBounds.Leak.Statement.MeanSquare
import LowerBounds.Leak.Proof.Average
/-! # The mean square error of the mean -/
noncomputable section
namespace LowerBounds.Leak
open Classical Finset Common
open scoped ENNReal NNReal
attribute [local irreducible] Ball
variable {ℓ τ : ℕ} {ν : PMF Poly} {St α : Type}

theorem mean_eq_Ec (hb : ∀ c ∈ ν.support, c ∈ Ball τ) (g : Poly → ℝ) (h0 : ∀ c, 0 ≤ g c) :
    mean ν (fun c => ENNReal.ofReal (g c)) = ENNReal.ofReal (Ec ν τ g) := by
  rw [mean, Ec, ENNReal.ofReal_sum_of_nonneg fun c _ => mul_nonneg ENNReal.toReal_nonneg (h0 c),
    tsum_eq_sum (s := Ball τ) fun c hc => by
      rw [not_not.1 (mt (hb c) hc : ¬ν c ≠ 0), zero_mul]]
  exact sum_congr rfl fun c _ => by
    rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (ν.apply_ne_top c)]

theorem Ec_sq_le (hν : Fair ν) (y s : Vec ℓ ℤ) {S : ℕ} (hs : size s ≤ S) (i : Fin (ℓ * 256)) (x : ℝ) {k : ℝ} (hk : 0 ≤ k) :
    Ec ν τ (fun c => (x + err τ y s i c) ^ 2 + k) ≤ (x ^ 2 + k + 2 * τ ^ 2 * S ^ 2) +
      ∑ e, Ec ν τ (fun c => (c e : ℝ) ^ 2) * (coef y i.divNat (ix i.modNat + ix e) : ℝ) ^ 2 := by
  set a : Fin 256 → ℝ := fun e => coef y i.divNat (ix i.modNat + ix e)
  set M : Fin 256 → Fin 256 → ℝ := fun e f => coef s i.divNat (ix i.modNat + ix e - ix f)
  have e1 : Ec ν τ (fun c => (x + err τ y s i c) ^ 2 + k) = Ec ν τ fun c => (x ^ 2 + k) * 1 + (2 * x * (lin a c + quad M c) +
      (lin a c ^ 2 + (2 * (lin a c * quad M c) + quad M c ^ 2))) := Ec_congr fun c hc => by rw [err_eq hc]; ring
  rw [e1, Ec_add, Ec_add, Ec_mul, Ec_mul, Ec_add, Ec_add, Ec_add, Ec_mul, Ec_lin hν, Ec_quad hν, Ec_lin_quad hν, Ec_lin_sq hν]
  have h1 := Ec_quad_sq (τ := τ) hν M (S := S) fun e f => abs_coef_real hs _ _
  have h2 := mul_le_of_le_one_right (show 0 ≤ x ^ 2 + k by positivity) (Ec_one_le (ν := ν) (τ := τ))
  linarith

theorem mean_draw_le (P : Signer St α Poly) (y : α → Vec ℓ ℤ) {v : ℝ≥0} (hv : P.MeanSq y v) (i : Fin (ℓ * 256))
    {k : ℝ} (hk : 0 ≤ k) (st : St) :
    mean (P.draw st) (fun p => ENNReal.ofReal (k + ∑ e, Ec ν τ (fun c => (c e : ℝ) ^ 2) *
      (coef (y p.1) i.divNat (ix i.modNat + ix e) : ℝ) ^ 2)) ≤ ENNReal.ofReal (k + τ * v) := by
  have hw : ∀ e, 0 ≤ Ec ν τ fun c => (c e : ℝ) ^ 2 := fun e => Ec_nonneg fun _ _ => sq_nonneg _
  simp only [ENNReal.ofReal_add hk (sum_nonneg fun e _ => mul_nonneg (hw e) (sq_nonneg _)),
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
    ← ENNReal.ofReal_add hk (sum_nonneg fun e _ => mul_nonneg (hw e) v.coe_nonneg)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h3 : ∑ e, Ec ν τ (fun c => (c e : ℝ) ^ 2) ≤ τ := by
    rw [← Ec_sum, Ec_congr (g := fun _ => τ * 1) fun c hc => by rw [sum_sq_of_ball hc, mul_one], Ec_mul]
    exact mul_le_of_le_one_right (Nat.cast_nonneg _) Ec_one_le
  rw [← sum_mul]
  linarith [mul_le_mul_of_nonneg_right h3 v.coe_nonneg]

theorem mean_sum_sq (hν : Fair ν) (hb : ∀ c ∈ ν.support, c ∈ Ball τ) (P : Signer St α Poly) (y : α → Vec ℓ ℤ)
    (s : Vec ℓ ℤ) {S : ℕ} {v : ℝ≥0} (hs : size s ≤ S) (hv : P.MeanSq y v) (i : Fin (ℓ * 256)) : ∀ (n : ℕ) (st : St) (x : ℝ),
    mean (P.run ν n st) (fun L => ENNReal.ofReal ((x + (L.map fun p => err τ (y p.1) s i p.2).sum) ^ 2)) ≤
      ENNReal.ofReal (x ^ 2 + n * (τ * v + 2 * τ ^ 2 * S ^ 2))
  | 0, _, x => by simp [run_zero, mean_pure]
  | n + 1, st, x => by
    have hk : (0 : ℝ) ≤ n * (τ * v + 2 * τ ^ 2 * S ^ 2) := by positivity
    simp only [run_succ, mean_bind, mean_pure, List.map_cons, List.sum_cons, ← add_assoc]
    have h1 : ∀ p : α × St, mean ν (fun c => mean (P.run ν n (P.learn p.2 c)) fun L => ENNReal.ofReal
        ((x + err τ (y p.1) s i c + (L.map fun p => err τ (y p.1) s i p.2).sum) ^ 2)) ≤ _ := fun p => by
      refine (mean_mono ν (g := fun c => ENNReal.ofReal ((x + err τ (y p.1) s i c) ^ 2 + n * (τ * v + 2 * τ ^ 2 * S ^ 2)))
        fun c _ => mean_sum_sq hν hb P y s hs hv i n (P.learn p.2 c) (x + err τ (y p.1) s i c)).trans ?_
      exact (mean_eq_Ec hb _ fun c => add_nonneg (sq_nonneg _) hk).le.trans
        (ENNReal.ofReal_le_ofReal (Ec_sq_le hν (y p.1) s hs i x hk))
    refine (mean_mono (P.draw st) fun p _ => h1 p).trans ?_
    refine (mean_draw_le (ν := ν) (τ := τ) P y hv i (k := x ^ 2 + n * (τ * v + 2 * τ ^ 2 * S ^ 2) + 2 * τ ^ 2 * S ^ 2)
      (by positivity) st).trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
    push_cast; ring

theorem meanSquare : MeanSquare := by
  intro ℓ τ Q S v St α P st ν y s i hτ hQ hν hb hs hv
  have hpos : (0 : ℝ) < τ * Q := by positivity
  have h := mean_sum_sq hν hb P y s hs hv i Q st 0
  have h1 : mean (P.run ν Q st) (fun L => ENNReal.ofReal ((unrounded τ (shown y s L) i - s i) ^ 2)) ≤
      mean (P.run ν Q st) fun L => ENNReal.ofReal (1 / (τ * Q) ^ 2) *
        ENNReal.ofReal ((0 + (L.map fun p => err τ (y p.1) s i p.2).sum) ^ 2) := mean_mono _ fun L hL => by
    have hn := length_of_mem_run P ν Q st L hL
    have e : (L.map fun p => err τ (y p.1) s i p.2).sum =
        (((shown y s L).map fun p => scale (conj p.1) p.2 i).sum : ℤ) - Q * (τ * (s i : ℝ)) := by
      simp only [err, sum_map_sub, hn, shown, List.map_map, Int.cast_list_sum]
      rfl
    have hl : (shown y s L).length = Q := by simp [shown, hn]
    rw [← ENNReal.ofReal_mul (by positivity), e, unrounded, hl]
    refine le_of_eq (congrArg _ ?_)
    field_simp; ring
  rw [mean_mul_left] at h1
  refine h1.trans ((mul_le_mul_right h _).trans (le_of_eq ?_))
  rw [← ENNReal.ofReal_mul (by positivity)]
  congr 1
  field_simp; ring

end LowerBounds.Leak
