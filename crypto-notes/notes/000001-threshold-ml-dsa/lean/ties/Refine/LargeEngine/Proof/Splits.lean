import Refine.LargeEngine.Statement.Checked
import Refine.LargeEngine.Proof.Splits.Root
/-! # The polynomial of x over the points -/
noncomputable section
namespace Refine.LargeEngine.Proof.Splits
open Finset Polynomial Refine.SeedEngine Refine.SeedEngine.Proof
open large_engine.base (Ring)

section
variable {A R : Type} [CommRing A] [CommRing R]
theorem degree_below (d : ℕ) (P : ℕ → A) : (∑ t ∈ range d, C (P t) * X ^ t).degree < (d : WithBot ℕ) :=
  (degree_lt_iff_coeff_zero _ _).2 fun i hi => by simp [coeff_X_pow, show ¬ i < d by omega]
/-- The remainder has the value of p where the divisor vanishes, and also if p is short. -/
theorem rest_value (φ : A →+* R) (x : R) {d : ℕ} (pos : 0 < d) {r p : A[X]} (hr : r.degree < (d : WithBot ℕ))
    (h : (X ^ d - r).eval₂ φ x = 0 ∨ p.degree < (d : WithBot ℕ)) :
    ∑ t ∈ range d, φ ((p %ₘ (X ^ d - r)).coeff t) * x ^ t = p.eval₂ φ x := by
  rcases subsingleton_or_nontrivial A with _ | _
  · have := φ.codomain_trivial
    exact Subsingleton.elim _ _
  have monic := monic_X_pow_sub hr
  have top : (X ^ d - r).degree = (d : WithBot ℕ) := by rw [degree_sub_eq_left_of_degree_lt (by rwa [degree_X_pow]), degree_X_pow]
  have lt : (p %ₘ (X ^ d - r)).natDegree < d := by
    by_cases z : p %ₘ (X ^ d - r) = 0
    · rwa [z, natDegree_zero]
    · exact (natDegree_lt_iff_degree_lt z).2 (top ▸ degree_modByMonic_lt p monic)
  rw [← eval₂_eq_sum_range' φ lt]
  rcases h with h | h
  · exact eval₂_modByMonic_eq_self_of_root h
  · rw [(modByMonic_eq_self_iff monic).2 (top ▸ h)]
end

variable {ρ : Ring} (h : ρ ≠ .Huge)
include h
/-- The map from the points to the check ring. -/
def into : Pt ρ →+* Chk ρ :=
  AdjoinRoot.lift (ZMod.castHom (m := ringChar (Chk ρ)) ((ringChar.dvd (size_chk h)).trans (size_dvd_pub ρ)) (Chk ρ)) (rootOf ρ) (by
    rw [← coe_eval₂RingHom, modulus_map, coe_eval₂RingHom, eval₂_X, modulus_rootOf h])
theorem into_elem (f : ℕ → ℤ) : into h (elem ρ f) = ∑ c ∈ range (coords ρ), (f c : Chk ρ) * rootOf ρ ^ c := by
  have : into h (zed ρ) = rootOf ρ := AdjoinRoot.lift_root _
  simp only [elem, map_sum, map_mul, map_intCast, map_pow, this]
theorem join_points {n : ℕ} (hn : n ≤ degreeOf ρ) (y : ℕ → Pt ρ) :
    joinOf ρ (tensor ρ (.ofPoints ρ n y)) = ∑ t ∈ range n, into h (y t) * ex ρ ^ t := by
  simp only [joinOf, pairing, tensor_short (g := .ofPoints ρ n y) hn, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun t _ => ?_
  conv_rhs => rw [← elem_coord (y t), into_elem, sum_mul]
  exact sum_congr rfl fun c _ => by simp only [Grid.ofPoints]; ring
theorem value_coef (y : Chk ρ) : (∑ k ∈ range (degreeOf ρ), C (coef ρ y k : Pt ρ) * X ^ k).eval₂ (into h) (ex ρ) = y := by
  simp only [eval₂_finsetSum, eval₂_mul, eval₂_C, eval₂_X_pow]
  simp only [map_intCast]
  exact ofCoefs_coef h y
theorem value_minimal (q : ρ ≠ .Q) :
    (X ^ 32 - ∑ i ∈ range 32, C (elem ρ fun c => (entry c i : ℕ)) * X ^ i).eval₂ (into h) (ex ρ) = 0 := by
  simp only [eval₂_sub, eval₂_finsetSum, eval₂_mul, eval₂_C, eval₂_X_pow, into_elem, coords_eq q, Int.cast_natCast]
  rw [table_holds q h, sub_eq_zero]
  simp only [along, sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun c _ => by ring

end Refine.LargeEngine.Proof.Splits
namespace Refine.LargeEngine
open Finset Polynomial Proof Proof.Splits

theorem splits_holds : Splits := by
  intro ρ h y
  rw [splitOf, join_points h (Nat.div_le_self _ _)]
  refine .trans ?_ (value_coef h y)
  by_cases q : ρ = .Q
  · subst q
    have := rest_value (into h) (ex .Q) (d := 11) (by norm_num) (r := 0) (WithBot.bot_lt_coe _)
      (.inr (degree_below 11 fun k => (coef .Q y k : Pt .Q)))
    rwa [sub_zero] at this
  · have e : minimal ρ = X ^ 32 - ∑ i ∈ range 32, C (elem ρ fun c => (entry c i : ℕ)) * X ^ i := by
      unfold minimal entry
      split
      · exact absurd rfl q
      · with_reducible rfl
    rw [e, show degreeOf ρ / coords ρ = 32 by rw [degree_eq q, coords_eq q]]
    exact rest_value _ _ (by norm_num) (degree_below _ _) (.inl (value_minimal h q))

end Refine.LargeEngine
