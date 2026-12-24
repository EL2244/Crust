import Sylvanite.Spec.Lemmas.Math.Protocol.ConcreteStrm
import Sylvanite.Spec.Math.Sample.Total
import Sylvanite.Spec.Lemmas.Math.Sample.Bound
import Sylvanite.Spec.Lemmas.Math.Privacy.Embed
import Sylvanite.Spec.Math.Privacy.Tail
import Sylvanite.Spec.Lemmas.Eqns.Spec.Concrete
import Sylvanite.Spec.Lemmas.Eqns.Math.Sample.Prob
/-!
Bounds each coefficient of `beta` by ‖t‖₁(bound/2^κ + 3) given sampler conditions; also rounding facts for `t' * short
μ` and a bound on `short`.
-/
namespace Sylvanite
open scoped ENNReal
open Params Privacy Sample Spec.Sample

theorem flatMap_ofFn {α : Type} {a b : ℕ} (F : Fin a → Fin b → α) :
    ((List.finRange a).flatMap fun i => List.ofFn (F i)) =
      List.ofFn fun j : Fin (a * b) => F (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2 := by
  rw [List.ofFn_mul, List.flatMap, ← List.ofFn_eq_map]
  congr 2; funext i; congr 1; funext j
  have : ∀ h, (⟨i * b + j, h⟩ : Fin (a * b)) = finProdFinEquiv (i, j) := fun h =>
    Fin.ext (by simp [mul_comm, add_comm])
  rw [this, Equiv.symm_apply_apply]

namespace Params
variable (P : Params)

theorem t'_mul_short (μ : P.F) (k : Fin P.d) : Neg.coeff (P.t' * P.short μ) k =
    μ.val * Neg.coeff P.t' k - P.p * round ((μ.val * Neg.coeff P.t' k : ℚ) / P.p) := by
  rw [short, mul_sub, ← mul_assoc, mul_comm P.t' P.t, P.htt, mul_comm P.t', map_sub, Pi.sub_apply,
    Neg.coeff_natCast_mul, Neg.coeff_natCast_mul, Neg.coeff_ofCoeff]

/-- The coefficients of `t' · short μ / p` are `c - round c`, for `c = μ t' / p`. -/
theorem t'_mul_short_div (μ : P.F) (k : Fin P.d) :
    ((Neg.coeff (P.t' * P.short μ) k : ℤ) : ℝ) / P.p =
      ((μ.val * Neg.coeff P.t' k : ℤ) : ℝ) / P.p -
        round (((μ.val * Neg.coeff P.t' k : ℤ) : ℝ) / P.p) := by
  have hp : (P.p : ℝ) ≠ 0 := by exact_mod_cast P.primep.out.ne_zero
  rw [t'_mul_short, ← Rat.round_cast (α := ℝ)]
  push_cast; field_simp

theorem abs_short_le (μ : P.F) (k : Fin P.d) :
    2 * |Neg.coeff (P.short μ) k| ≤ ∑ i, |Neg.coeff P.t i| := by
  have hp : (0 : ℤ) < P.p := by exact_mod_cast P.primep.out.pos
  have hp' : (0 : ℝ) < P.p := by exact_mod_cast hp
  have h1 : ∀ j, |Neg.coeff (((2 : ℕ) : P.Rd) * (P.t' * P.short μ)) j| ≤ P.p := fun j => by
    have := abs_sub_round (((μ.val * Neg.coeff P.t' j : ℤ) : ℝ) / P.p)
    rw [← t'_mul_short_div, abs_div, abs_of_pos hp', div_le_iff₀ hp'] at this
    rw [Neg.coeff_natCast_mul, abs_mul]
    have h : (2 : ℝ) * |((Neg.coeff (P.t' * P.short μ) j : ℤ) : ℝ)| ≤ P.p := by linarith
    exact_mod_cast h
  have h2 := Neg.abs_coeff_mul_le P.t _ h1 k
  rw [mul_left_comm, ← mul_assoc P.t, P.htt, Neg.coeff_natCast_mul, Neg.coeff_natCast_mul, abs_mul,
    abs_mul, abs_of_pos hp] at h2
  refine le_of_mul_le_mul_right ?_ hp
  simp only [Nat.cast_ofNat, abs_two] at h2
  linarith

end Params

namespace Consts
variable {P : Params} (C : Consts P)

/-- The centres passed to the coset sampler for one block of one ciphertext. -/
noncomputable def fracs (P : Params) (μ : P.Slot → P.F) (γ : Fin P.G)
    (j : Fin (P.m * (P.s * P.d))) : ℕ :=
  frac P (μ (slotAt P γ (finProdFinEquiv.symm j).1
    (finProdFinEquiv.symm (finProdFinEquiv.symm j).2).1))
    (finProdFinEquiv.symm (finProdFinEquiv.symm j).2).2

/-- The integers that the coset sampler returns for that block. -/
noncomputable def kOf (μ : P.Slot → P.F) (γ : Fin P.G) (s : Strm C.B) :
    Fin (P.m * (P.s * P.d)) → ℤ :=
  toFn _ (coset C.ladβ C.κβ (List.ofFn (fracs P μ γ))
    (s.take (cosetWords C.ladβ (P.m * (P.s * P.d)))))

theorem betaV_eq (μ : P.Slot → P.F) (γ : Fin P.G) (s : Strm C.B) (c : Fin P.m) :
    C.betaV μ γ s c = Neg.ofSlots P.hN fun i =>
      P.t * Neg.ofCoeff (fun u => C.kOf μ γ s (finProdFinEquiv (c, finProdFinEquiv (i, u)))) +
        P.short (μ (slotAt P γ c i)) := by
  simp only [betaV, flatMap_ofFn, List.length_ofFn]
  congr 1; funext i; congr 3; funext u
  simp only [kOf, toFn]
  congr 1
  simp only [finProdFinEquiv_apply_val]; ring

variable (N : Proofs P C.hashes)

theorem frac_lt (μ : P.F) (u : Fin P.d) : frac P μ u < 2 ^ 128 := by
  have hp := P.primep.out.pos
  have := Int.emod_lt_of_pos (μ.val * Neg.coeff P.t' u) (show (0 : ℤ) < P.p by exact_mod_cast hp)
  rw [frac, Nat.div_lt_iff_lt_mul hp]
  exact Nat.mul_lt_mul_of_pos_left (by omega) (by positivity)

theorem beta_abs' (hl : C.ladβ.ok = true) (h1 : 1 ≤ C.κβ) (h2 : C.κβ ≤ 60)
    (μ : P.Blk → P.Slot → P.F) (s : Fin P.G × P.Blk → Strm C.B) (γ c k) :
    |Neg.coeff (C.beta μ s γ c) k| ≤
      (∑ i, |Neg.coeff P.t i|) * (C.ladβ.bound / 2 ^ C.κβ + 3) := by
  obtain ⟨⟨i, u⟩, rfl⟩ := (Neg.posEquiv P.hN).surjective k
  have hk : ∀ j, |C.kOf (μ c.1) γ (s (γ, c.1)) j| ≤ C.ladβ.bound / 2 ^ C.κβ + 2 := fun j => by
    rw [kOf, toFn, List.getD_eq_getElem _ _ (by simp [coset])]
    exact coset_abs hl h1 h2 (List.forall_mem_ofFn_iff.2 fun _ => frac_lt _ _) _ _
      (List.getElem_mem _)
  rw [Neg.posEquiv_apply, beta, betaV_eq, Neg.coeff_ofSlots, map_add, Pi.add_apply]
  have ha := Neg.abs_coeff_mul_le P.t (Neg.ofCoeff fun u =>
    C.kOf (μ c.1) γ (s (γ, c.1)) (finProdFinEquiv (c.2, finProdFinEquiv (i, u))))
    (fun j => by rw [Neg.coeff_ofCoeff]; exact hk _) u
  have hb := P.abs_short_le (μ c.1 (slotAt P γ c.2 i)) u
  have := abs_nonneg (Neg.coeff (P.short (μ c.1 (slotAt P γ c.2 i))) u)
  refine (abs_add_le _ _).trans ?_
  linarith

/-- Every coefficient of `β` is at most `‖t‖₁ (bound / 2^κ + 3)`, for all coins. -/
theorem beta_abs (hl : C.ladβ.ok = true) (h1 : 1 ≤ C.κβ) (h2 : C.κβ ≤ 60)
    (μ : P.Blk → P.Slot → P.F) : ∀ β ∈ ((C.suite N).Dβ μ).support, ∀ γ c k,
      |Neg.coeff (β γ c) k| ≤ (∑ i, |Neg.coeff P.t i|) * (C.ladβ.bound / 2 ^ C.κβ + 3) := by
  intro β hβ
  obtain ⟨s, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hβ
  exact C.beta_abs' hl h1 h2 μ s

end Consts
end Sylvanite
