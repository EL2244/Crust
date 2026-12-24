import Graupel.Flat.Statement.Shares
import Graupel.Proof.TwoRealRing
/-! # Flat Graupel: the places that a product with a lock secret fills -/
noncomputable section
namespace Graupel.Flat.Shift
open Classical Finset Function Common
open Graupel.Proof Graupel.Proof.Actual
open Graupel.Reshare.ZeroRows (Low moved coef_moved)

theorem basis_mul (k k' : Fin 15360) (h : k.val % 256 + k'.val % 256 < 256) (p : Set (Fin 15360))
    (hp : ∀ i : Fin 15360, i.val % 256 = k.val % 256 + k'.val % 256 → i ∈ p) :
    RingOk.basis k * RingOk.basis k' ∈ Submodule.span ℤ (RingOk.bas '' p) := by
  have := Submodule.mul_mem_mul (Submodule.mul_mem_mul
    (Submodule.mem_span_singleton_self (R := ℤ) (RingOk.X ^ (k.val % 256 + k'.val % 256)))
    (RingOk.zeta_mem (g := 3) (n := 6) RingOk.zeta7_prim (by norm_num) (by decide) (3 ^ (k.val / 2560) + 3 ^ (k'.val / 2560))))
    (RingOk.zeta_mem (g := 2) (n := 10) RingOk.zeta11_prim (by norm_num) (by decide)
      (2 ^ (k.val / 256 % 10) + 2 ^ (k'.val / 256 % 10)))
  rw [Submodule.span_mul_span, Submodule.span_mul_span] at this
  rw [show RingOk.basis k * RingOk.basis k' = RingOk.X ^ (k.val % 256 + k'.val % 256) *
    RingOk.zeta7 ^ (3 ^ (k.val / 2560) + 3 ^ (k'.val / 2560)) * RingOk.zeta11 ^ (2 ^ (k.val / 256 % 10) + 2 ^ (k'.val / 256 % 10)) by
      simp only [RingOk.basis, pow_add]; ring]
  refine Submodule.span_mono ?_ this
  rintro _ ⟨_, ⟨_, rfl, _, ⟨a, rfl⟩, rfl⟩, _, ⟨b, rfl⟩, rfl⟩
  exact ⟨RingOk.place ((a, b), ⟨_, h⟩), hp _ (by rw [RingOk.place_val]; dsimp only; omega),
    (RingOk.bas_apply _).trans (RingOk.basis_place a b _)⟩
/-- The free places X ^ 224 to X ^ 240 move to X ^ 224 to X ^ 255. -/
theorem free_misses {D : Coefficients} (low : Low D) {J : RQ}
    (hJ : ∀ i, i.val % 256 < 224 ∨ 240 < i.val % 256 → coefficients J i = 0) (i : Fin 15360) (hi : i.val % 256 < 224) :
    coefficients (ringElement D * J) i = 0 := by
  let v : Coefficients := fun k => (coefficients J k).valMinAbs
  have e : ringElement v = J := coefficients.injective ((coef_red _).trans (funext fun k => ZMod.coe_valMinAbs _))
  obtain ⟨u, hu⟩ := RingOk.element_bijective.2 (RingOk.element D * RingOk.element v)
  have m : RingOk.element u ∈ Submodule.span ℤ (RingOk.bas '' {k | 224 ≤ k.val % 256}) := by
    rw [hu, RingOk.element, RingOk.element, sum_mul_sum]
    refine Submodule.sum_mem _ fun k _ => Submodule.sum_mem _ fun k' _ => ?_
    by_cases a : 16 ≤ k.val % 256
    · rw [low k a, zero_smul, zero_mul]; exact zero_mem _
    by_cases b : k'.val % 256 < 224 ∨ 240 < k'.val % 256
    · rw [show v k' = 0 from (ZMod.valMinAbs_eq_zero _).2 (hJ k' b), zero_smul, mul_zero]; exact zero_mem _
    rw [smul_mul_smul_comm]
    exact Submodule.smul_mem _ _ (basis_mul k k' (by omega) _ fun i hi => by show 224 ≤ _; omega)
  have z : u i = 0 := by
    by_contra n
    have r : RingOk.bas.repr (RingOk.element u) i = u i := by
      rw [← RingOk.elementL_apply, RingOk.elementL, ← Module.Basis.equivFun_apply, LinearEquiv.apply_symm_apply]
    have : 224 ≤ i.val % 256 := (Module.Basis.mem_span_image _).1 m (mem_coe.2 (Finsupp.mem_support_iff.2 (r ▸ n)))
    omega
  rw [← e, show ringElement D * ringElement v = ringElement u by rw [ringElement, ringElement, ringElement, hu, map_mul], coef_red]
  show ((u i : ℤ) : ZQ) = 0
  rw [z, Int.cast_zero]

/-- The place that window l reads for the place i. -/
def slide (l : Fin 14) (i : Fin 15360) : Fin 15360 := ⟨256 * (i / 256) + (i % 256 + 16 * l) % 256, by omega⟩
theorem window_moves {D : Coefficients} (low : Low D) (l l' : Fin 14) (i : Fin 15360) (hi : i.val % 256 < 16) :
    coefficients (ringElement D * window l') (slide l i) = if l = l' then (D i : ZQ) else 0 := by
  obtain ⟨u, hu⟩ := RingOk.element_bijective.2 (RingOk.element D * RingOk.X ^ (16 * l'.val))
  have := l.2; have := l'.2; have := i.2
  rw [show ringElement D * window l' = ringElement u by rw [ringElement, ringElement, window, hu, map_mul], coef_red]
  show ((u (slide l i) : ℤ) : ZQ) = _
  rw [coef_moved low (by omega) hu, Finset.sum_apply]
  have off (j : Fin 15360) (hj : l = l' → j ≠ i) : (D j • (Pi.single (moved (16 * l'.val) j) 1 : Coefficients)) (slide l i) = 0 := by
    by_cases far : 16 ≤ j.val % 256
    · rw [low j far, zero_smul, Pi.zero_apply]
    · have := j.2
      rw [Pi.smul_apply, Pi.single_eq_of_ne fun e => ?_, smul_zero]
      have := congrArg Fin.val e
      simp only [moved, slide] at this
      exact hj (Fin.ext (by omega)) (Fin.ext (by omega))
  split_ifs with e
  · rw [sum_eq_single i (fun j _ hj => off j fun _ => hj) (by simp),
      show moved (16 * l'.val) i = slide l i from Fin.ext (by subst e; simp only [moved, slide]; omega)]
    simp
  · rw [sum_eq_zero fun j _ => off j fun h => absurd h e, Int.cast_zero]
theorem window_at (l l' : Fin 14) : coefficients (window l') ⟨16 * l, by omega⟩ = if l = l' then 1 else 0 := by
  have := window_moves (D := Bind.ones) (fun k h => if_neg (by omega)) l l' 0 (by decide)
  rw [ringElement, Bind.elt_ones, map_one, one_mul, show slide l 0 = ⟨16 * l, by omega⟩ from Fin.ext (by simp only [slide, Fin.val_zero]; omega)] at this
  exact this.trans (by split_ifs <;> rfl)
end Graupel.Flat.Shift
