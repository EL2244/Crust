import QuantumEngine.CompressedRepeats
/-! Hidden points: roots of chances rise by at most 2T√δ. -/
open scoped InnerProductSpace
open LinearMap hiding range mem_range
open Finset hiding dens
open QuantumRewinding
noncomputable section
namespace QueryEngine

variable {E F G : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [FiniteDimensional ℂ G]

open Classical
variable {J S : Type} [Fintype J] [Fintype S]
theorem run_diff {U O O' X : ℕ → E →ₗ[ℂ] E} (u : ∀ t, Uni (U t)) (o : ∀ t, Uni (O t)) (o' : ∀ t, Uni (O' t))
    (e : ∀ t x, O t (x - X t x) = O' t (x - X t x)) (x : E) (T : ℕ) :
    ‖run U O 0 T x - run U O' 0 T x‖ ≤ ∑ t ∈ range T, 2 * ‖X t (run U O' 0 t x)‖ := by
  have nn : ∀ {A : E →ₗ[ℂ] E}, Uni A → ∀ x, ‖A x‖ = ‖x‖ := fun u x => (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (u.norm _)
  induction T with
  | zero => simp [run]
  | succ T ih =>
    simp only [run_succ', Nat.zero_add, Module.End.mul_apply, sum_range_succ]
    generalize run U O 0 T x = a at *
    generalize run U O' 0 T x = b at *
    have k := e T b
    rw [map_sub, map_sub, sub_eq_iff_eq_add] at k
    rw [← map_sub, nn (u _), show O T a - O' T b = O T (a - b) + (O T (X T b) - O' T (X T b)) by rw [map_sub, k]; abel]
    refine (norm_add_le _ _).trans (add_le_add ((nn (o T) _).trans_le ih) ((norm_sub_le _ _).trans_eq ?_))
    rw [nn (o T), nn (o' T), two_mul]
/-- j is the fresh function with the input, s the seed.  The queries O, O' agree off X; given j, X has mean at most δ. -/
theorem hidden (π : J → S → ℝ) (π0 : ∀ j s, 0 ≤ π j s) (π1 : ∑ j, ∑ s, π j s = 1) {U O' : J → ℕ → E →ₗ[ℂ] E}
    {O X : J → S → ℕ → E →ₗ[ℂ] E} (u : ∀ j t, Uni (U j t)) (o : ∀ j s t, Uni (O j s t)) (o' : ∀ j t, Uni (O' j t))
    (e : ∀ j s t x, O j s t (x - X j s t x) = O' j t (x - X j s t x)) {δ : ℝ} (δ0 : 0 ≤ δ)
    (hX : ∀ j t x, ∑ s, π j s * ‖X j s t x‖ ^ 2 ≤ δ * (∑ s, π j s) * ‖x‖ ^ 2) (ψ : J → E) (hψ : ∀ j, ‖ψ j‖ = 1)
    {A : J → S → E →ₗ[ℂ] E} (a : ∀ j s, Proj (A j s)) (T : ℕ) :
    ∑ j, ∑ s, π j s * ‖A j s (run (U j) (O j s) 0 T (ψ j))‖ ^ 2
      ≤ (√(∑ j, ∑ s, π j s * ‖A j s (run (U j) (O' j) 0 T (ψ j))‖ ^ 2) + 2 * T * √δ) ^ 2 := by
  have w : ∀ j s (r : ℝ), ‖((√(π j s) * r : ℝ) : ℂ)‖ ^ 2 = π j s * r ^ 2 := fun j s r => by
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow, Real.sq_sqrt (π0 j s)]
  have k := tri (E := ℂ) univ (fun (t : Option (Fin T)) (i : J × S) => ((√(π i.1 i.2) * t.elim
      ‖A i.1 i.2 (run (U i.1) (O' i.1) 0 T (ψ i.1))‖ fun t => 2 * ‖X i.1 i.2 t (run (U i.1) (O' i.1) 0 t (ψ i.1))‖ : ℝ) : ℂ))
    (fun t => t.elim √(∑ j, ∑ s, π j s * ‖A j s (run (U j) (O' j) 0 T (ψ j))‖ ^ 2) fun _ => 2 * √δ)
    (by rintro (_ | t) - <;> simp) (by
      rintro (_ | t) - <;> simp only [w, Fintype.sum_prod_type, Option.elim]
      · exact (Real.sq_sqrt (sum_nonneg fun j _ => sum_nonneg fun s _ => mul_nonneg (π0 j s) (sq_nonneg _))).ge
      · simp only [mul_pow, mul_left_comm (π _ _), ← mul_sum, Real.sq_sqrt δ0]
        refine mul_le_mul_of_nonneg_left ((sum_le_sum fun j _ => hX j t _).trans_eq ?_) (by norm_num)
        simp only [fun j => (run_uni (u j) (o' j) t 0).norm (ψ j), hψ, one_pow, mul_one, ← mul_sum, π1])
  simp only [← Complex.ofReal_sum, ← mul_sum, w, Fintype.sum_prod_type] at k
  simp only [Fintype.sum_option, Option.elim, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at k
  refine le_trans (sum_le_sum fun j _ => sum_le_sum fun s _ => mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) ?_ 2) (π0 j s)) (k.trans_eq (by ring))
  rw [Fin.sum_univ_eq_sum_range fun t => 2 * ‖X j s t (run (U j) (O' j) 0 t (ψ j))‖, ← sub_le_iff_le_add']
  exact (norm_sub_norm_le _ _).trans (((congrArg _ (map_sub _ _ _).symm).trans_le ((a j s).le' _)).trans
    (run_diff (u j) (o j s) (o' j) (e j s) _ T))

end QueryEngine
