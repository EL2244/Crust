import Graupel.Model.Statement
/-! # Checks on the rings: the embeddings in `HoldsConstant`

The ring has 15,360 embeddings into ℂ, so the finite sum in `HoldsConstant` has no junk value. The basis elements are
products of roots of unity, so one coefficient `c` has the squared size `c²` at each embedding and `15360 c²` in all. An
error of one coefficient just under `2 ^ -122.55 Q` therefore fails the bound `2 ^ -118.55 Q` over the embeddings. -/
noncomputable section
namespace Graupel.Model
open Classical Polynomial

/-- Ring maps to ℂ, as maps of algebras over ℤ. -/
def asAlg : (RingOk →+* ℂ) ≃ (RingOk →ₐ[ℤ] ℂ) := ⟨RingHom.toIntAlgHom, fun f => f.toRingHom, fun _ => rfl, fun _ => rfl⟩
theorem card_embeddings : Nat.card (RingOk →+* ℂ) = 15360 := by
  rw [Nat.card_congr (asAlg.trans (RingOk.power.liftEquiv' (B := ℂ))), RingOk.minpoly_gen, aroots_def, map_cyclotomic,
    cyclotomic.roots_eq_primitiveRoots_val]
  have : Nat.card {y : ℂ // y ∈ (primitiveRoots 39424 ℂ).val} = (primitiveRoots 39424 ℂ).card :=
    Nat.card_eq_finsetCard (primitiveRoots 39424 ℂ)
  rw [this, Complex.card_primitiveRoots, show 39424 = 2 ^ 9 * (7 * 11) from rfl, Nat.totient_mul (by norm_num),
    Nat.totient_mul (by norm_num), Nat.totient_prime_pow Nat.prime_two (by norm_num), Nat.totient_prime (by norm_num),
    Nat.totient_prime (by norm_num)]
  norm_num
theorem norm_root (x : RingOk) (m : ℕ) (hm : m ≠ 0) (h : x ^ m = 1) (σ : RingOk →+* ℂ) : ‖σ x‖ = 1 := by
  have : ‖σ x‖ ^ m = 1 := by rw [← norm_pow, ← map_pow, h, map_one, norm_one]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hm).1 this
theorem single_error (k : Fin 15360) (c : ℤ) :
    ∑ᶠ σ : RingOk →+* ℂ, ‖σ (RingOk.element (Pi.single k c))‖ ^ 2 = 15360 * (c : ℝ) ^ 2 := by
  have : Finite (RingOk →+* ℂ) := Nat.finite_of_card_ne_zero (by rw [card_embeddings]; norm_num)
  have := Fintype.ofFinite (RingOk →+* ℂ)
  have e : RingOk.element (Pi.single k c) = c • RingOk.basis k := by
    rw [RingOk.element, Finset.sum_eq_single k (fun b _ h => by simp [h]) (by simp)]; simp
  have one (σ : RingOk →+* ℂ) : ‖σ (RingOk.element (Pi.single k c))‖ ^ 2 = (c : ℝ) ^ 2 := by
    rw [e, map_zsmul, zsmul_eq_mul, norm_mul, RingOk.basis, map_mul, map_mul, map_pow, map_pow, map_pow, norm_mul, norm_mul,
      norm_pow, norm_pow, norm_pow, norm_root _ 512 (by norm_num) RingOk.X_prim.pow_eq_one,
      norm_root _ 7 (by norm_num) RingOk.zeta7_prim.pow_eq_one, norm_root _ 11 (by norm_num) RingOk.zeta11_prim.pow_eq_one]
    simp
  rw [finsum_eq_sum_of_fintype, Finset.sum_congr rfl fun σ _ => one σ, Finset.sum_const, Finset.card_univ,
    ← Nat.card_eq_fintype_card, card_embeddings]
  simp
theorem text_bound_weaker : ∃ e : Coefficients, ∑ k, (e k : ℝ) ^ 2 ≤ (2 ^ (-122.55 : ℝ) * realQ) ^ 2 ∧
    (2 ^ (-118.55 : ℝ) * realQ) ^ 2 < ∑ᶠ σ : RingOk →+* ℂ, ‖σ (RingOk.element e)‖ ^ 2 := by
  set t : ℝ := 2 ^ (-122.55 : ℝ) * realQ with ht
  have e : (2 ^ (-118.55 : ℝ) * realQ : ℝ) = 16 * t := by
    rw [ht, show (-118.55 : ℝ) = 4 + -122.55 by norm_num, Real.rpow_add (by norm_num)]
    rw [show (2 : ℝ) ^ (4 : ℝ) = 16 by rw [show (4 : ℝ) = (4 : ℕ) by norm_num, Real.rpow_natCast]; norm_num]; ring
  have hQ : (2 : ℝ) ^ 124 ≤ realQ := by rw [realQ_eq]; exact_mod_cast (show 2 ^ 124 ≤ Q by decide +kernel)
  have h2 : (2 : ℝ) ^ (-123 : ℝ) ≤ 2 ^ (-122.55 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  have h3 : (2 : ℝ) ^ (-123 : ℝ) = 1 / 2 ^ 123 := by
    rw [Real.rpow_neg (by norm_num), show (123 : ℝ) = (123 : ℕ) by norm_num, Real.rpow_natCast, one_div]
  have two : 2 ≤ t := by
    calc (2 : ℝ) = 1 / 2 ^ 123 * 2 ^ 124 := by norm_num
      _ ≤ t := mul_le_mul (h3 ▸ h2) hQ (by positivity) (by positivity)
  have f0 : (0 : ℝ) ≤ ⌊t⌋ := by exact_mod_cast Int.floor_nonneg.2 (by linarith)
  refine ⟨Pi.single 0 ⌊t⌋, ?_, ?_⟩
  · rw [Finset.sum_eq_single (0 : Fin 15360) (fun b _ h => by simp [h]) (by simp)]
    simp only [Pi.single_eq_same]
    exact pow_le_pow_left₀ f0 (Int.floor_le t) 2
  · rw [single_error, e]
    have := Int.lt_floor_add_one t
    nlinarith
theorem embeddings : Embeddings := ⟨card_embeddings, single_error, text_bound_weaker⟩
end Graupel.Model
