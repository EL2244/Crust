import Graupel.Keygen.Joins.Proof.Engine.Plan
import Graupel.Keygen.Whole.Proof.Stores
import Graupel.Adaptive.Proof.Points
/-! # Key generation before any later game: true shares give the opening key -/
noncomputable section
namespace Graupel.Keygen.Whole.Joins
open Classical Finset Function Common _root_.Graupel.Keygen.Joins
open Checks (OnPoly primeQ)
namespace Sharing
variable {T N : ℕ} {C : Finset Party}

theorem least_subset : least T N C ⊆ honest N C := filter_subset ..
theorem card_least (h : T ≤ #(honest N C)) : T ≤ #(least T N C) := by
  rcases (honest N C \ least T N C).eq_empty_or_nonempty with e | e
  · exact h.trans (card_le_card (sdiff_eq_empty_iff_subset.1 e))
  obtain ⟨a, b⟩ := mem_sdiff.1 (min'_mem _ e)
  refine (not_lt.1 fun l => b (mem_filter.2 ⟨a, l⟩)).trans (card_le_card fun k hk => ?_)
  by_contra n
  exact absurd (min'_le _ k (mem_sdiff.2 ⟨(mem_filter.1 hk).1, n⟩)) (not_le.2 (mem_filter.1 hk).2)
/-- Values modulo Q that agree modulo each prime of Q are equal. -/
theorem eq_of_primes {x y : ZQ} (h : ∀ l, ZMod.castHom (Mirror.primeQ_dvd l) (ZMod (primeQ l)) x =
    ZMod.castHom (Mirror.primeQ_dvd l) (ZMod (primeQ l)) y) : x = y := by
  have whole : ∏ l, primeQ l = Q := by decide +kernel
  have apart : ∀ l l' : Fin 6, l ≠ l' → Nat.Coprime (primeQ l) (primeQ l') := by decide +kernel
  rw [← sub_eq_zero, ← ZMod.natCast_zmod_val (x - y), ZMod.natCast_eq_zero_iff]
  refine whole.symm.dvd.trans (Finset.prod_dvd_of_isRelPrime (fun l _ l' _ n => Nat.coprime_iff_isRelPrime.1 (apart l l' n)) fun l _ => ?_)
  rw [← ZMod.natCast_eq_zero_iff, ZMod.natCast_val, ← ZMod.castHom_apply (h := Mirror.primeQ_dvd l), map_sub, h, sub_self]
/-- The Lagrange weights read a polynomial of low degree at 0, also modulo a divisor of Q. -/
theorem at_zero {R : Type} [CommRing R] (φ : ZQ →+* R) {S : Finset Party} (pos : 0 < T) (h : T ≤ #S) (f : Polynomial R) (hf : f.degree < T) :
    ∑ j ∈ S, φ (lagrange S j) * f.eval ((j.val + 1 : ℕ) : R) = f.eval 0 := by
  have low : f.natDegree < T := by
    rcases eq_or_ne f 0 with rfl | n
    exacts [pos, (Polynomial.natDegree_lt_iff_degree_lt n).2 hf]
  simp only [Polynomial.eval_eq_sum_range' low, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun e he => ?_
  have := congrArg φ (Adaptive.lagrange_pow S (e := e) ((mem_range.1 he).trans_le h))
  simp only [map_sum, map_mul, map_pow, map_zero, Adaptive.point, map_natCast] at this
  rw [← this, mul_sum]
  exact sum_congr rfl fun j _ => mul_left_comm ..
theorem opening_of (pos : 0 < T) {κ : Made} {x : Party → RQ} (h : TrueShares T κ (honest N C) x) : Opening T N C κ x := by
  intro U sub size
  refine coefficients.injective (funext fun k => eq_of_primes fun l => ?_)
  obtain ⟨f, f1, f2, f3⟩ := h l k
  have e (z : ZQ) : (z.val : ZMod (primeQ l)) = ZMod.castHom (Mirror.primeQ_dvd l) (ZMod (primeQ l)) z := by
    rw [ZMod.castHom_apply, ZMod.natCast_val]
  have back : coefficients (ringElement κ.ok) k = (κ.ok k : ZQ) := by
    rw [← ofCoefficients_cast, ← coefficientElement_eq]
    have (z : Vec 60 ZQ) : coefficients (coefficientElement z) = z := by
      rw [coefficients, LinearEquiv.symm_apply_eq, LinearEquiv.ofBijective_apply]
    rw [this]
  rw [back, map_intCast, ← f2, ← at_zero (ZMod.castHom (Mirror.primeQ_dvd l) (ZMod (primeQ l))) pos size.ge f f1, map_sum,
    Finset.sum_apply, map_sum]
  refine sum_congr rfl fun j hj => ?_
  have n : Fin.ofNat 128 (j.val + 1 - 1) = j := Fin.ext (Nat.mod_eq_of_lt j.2)
  rw [map_smul, Pi.smul_apply, smul_eq_mul, map_mul, f3 _ (mem_image_of_mem _ (sub hj))]
  simp only [n, e]
end Sharing
theorem opens : Opens := fun _ _ _ _ _ _ _ _ fit item => have pos := Nat.zero_lt_of_lt fit.2.2
  Sharing.opening_of pos (Storing.true_shares pos item subset_rfl fun _ _ => add_zero _)
end Graupel.Keygen.Whole.Joins
