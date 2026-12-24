import MoulinCores.Statement.KeyValues
import MoulinCores.Witness.Wire.Prime
import Moulin.Proof.Gadgets
import Common.Tools.Mean

/-! # Trits from cubes, and the masks of the key test -/
noncomputable section
namespace MoulinCores
open Common Finset Function Classical
open scoped ENNReal
namespace Trits
open Wire.Witness Moulin.Gadgets

/-- A primitive cube root of unity. -/
def unity : Fp := 189358056374656
theorem unity_sum : unity ^ 2 + unity + 1 = 0 := by decide +kernel
theorem unity_cube : unity ^ 3 = 1 := by linear_combination (unity - 1) * unity_sum
/-- The cube root of unity that gives the trit with the number `d`. -/
def unit (d : Fin 3) : Fp := unity ^ (d + 2).val
theorem unit_cube (d : Fin 3) : unit d ^ 3 = 1 := by rw [unit, ← pow_mul, mul_comm, pow_mul, unity_cube, one_pow]
theorem unit_injective : Injective unit := by decide +kernel
theorem unit_trit : ∀ d : Fin 3, unit d - unit d ^ 2 = (MoulinCores.trit d : Fp) * 16231567131392 := by decide +kernel
theorem divisor_ne : (16231567131392 : Fp) ≠ 0 := by decide +kernel
theorem unit_onto {w : Fp} (h : w ^ 3 = 1) : ∃ d, unit d = w := by
  have : (w - 1) * ((w - unity) * (w - unity ^ 2)) = 0 := by
    linear_combination h - (w - 1) * w * unity_sum + (w - 1) * unity_cube
  simp only [mul_eq_zero, sub_eq_zero] at this
  rcases this with rfl | rfl | rfl
  exacts [⟨1, by decide +kernel⟩, ⟨2, by decide +kernel⟩, ⟨0, by decide +kernel⟩]
theorem root_cube {a : Fp} (h : a ≠ 0) : MoulinCores.cubeRoot (a ^ 3) ^ 3 = a ^ 3 := by
  have e : a ^ (prime - 1) = 1 := ZMod.pow_card_sub_one_eq_one h
  rw [MoulinCores.cubeRoot, ← pow_mul, ← pow_mul, show 3 * (80552121248427 * 3) = 3 + (prime - 1) * 2 by norm_num, pow_add, pow_mul, e,
    one_pow, mul_one]
theorem uniform (y : Fp) (hy : y ≠ 0) (a : Fp) (ha : a ^ 3 = y) :
    (given (unif Fp) (· ^ 3 = y)).map (MoulinCores.tritOf y) = (unif (Fin 3)).map fun e => (MoulinCores.trit e : Fp) := by
  have h : MoulinCores.cubeRoot y ^ 3 = y := by
    rw [← ha]; exact root_cube fun e => hy (by rw [← ha, e, zero_pow three_ne_zero])
  generalize hc : MoulinCores.cubeRoot y = c at h
  have h0 : c ≠ 0 := fun e => hy (by rw [← h, e, zero_pow three_ne_zero])
  rw [given_range (fun d => unit d * c) (fun d d' e => unit_injective (mul_right_cancel₀ h0 e)) fun x => ⟨fun hx => ?_, ?_⟩, PMF.map_comp]
  · refine congrArg (PMF.map · _) (funext fun d => ?_)
    have e (w : Fp) : w * c * c⁻¹ - (w * c) ^ 2 * c⁻¹ ^ 2 = w - w ^ 2 := by field_simp
    rw [comp_apply, MoulinCores.tritOf, hc, e, unit_trit, mul_inv_cancel_right₀ divisor_ne]
  · obtain ⟨d, hd⟩ := unit_onto (w := x * c⁻¹) (by rw [mul_pow, inv_pow, h, hx, mul_inv_cancel₀ hy])
    exact ⟨d, by rw [hd, inv_mul_cancel_right₀ h0]⟩
  · rintro ⟨d, rfl⟩
    show (unit d * c) ^ 3 = y
    rw [mul_pow, unit_cube, one_mul, h]

theorem mean_split {X A B : Type} {_ : Fintype X} {_ : Nonempty X} [Fintype A] [Nonempty A] [Fintype B] [Nonempty B] (e : X ≃ A × B)
    (ψ : X → ℝ≥0∞) : mean (unif X) ψ = mean (unif A) fun a => mean (unif B) fun b => ψ (e.symm (a, b)) := by
  rw [← unif_map_equiv e.symm, mean_map, mean_unif_prod]
/-- Two places of a uniform function are uniform and independent. -/
theorem mean_two {ι : Type} [Fintype ι] {S : ι → Type} [∀ l, Fintype (S l)] [∀ l, Nonempty (S l)] {_ : Fintype (∀ l, S l)}
    {_ : Nonempty (∀ l, S l)} {i j : ι} (h : i ≠ j) (φ : S i → S j → ℝ≥0∞) :
    mean (unif (∀ l, S l)) (fun n => φ (n i) (n j)) = mean (unif (S i)) fun a => mean (unif (S j)) (φ a) := by
  rw [mean_split (Equiv.piSplitAt i S)]
  refine mean_congr _ fun a _ => ?_
  rw [mean_split (Equiv.piSplitAt (⟨j, h.symm⟩ : {l // l ≠ i}) fun l => S l)]
  refine mean_congr _ fun b _ => ?_
  simp [Equiv.piSplitAt, h.symm, mean_const]
/-- A number under 329 with 40 more bits. -/
theorem mean_join (φ : ℕ → ℝ≥0∞) : mean (unif (Fin 329)) (fun a => mean (unif (Fin (2 ^ 40))) fun b => φ (2 ^ 40 * a.val + b.val)) =
    mean (unif (Fin shortRange)) fun R => φ R.val := by
  rw [← unif_map_equiv (finProdFinEquiv (m := 329) (n := 2 ^ 40)), mean_map, mean_unif_prod]
  simp only [finProdFinEquiv_apply_val, add_comm]
end Trits
open Trits

theorem trits : Trits := by
  refine ⟨⟨Wire.Witness.prime_prime, by norm_num, by norm_num⟩, fun y hy ⟨a, ha⟩ => uniform y hy a ha, ?_⟩
  refine Eq.trans (congrArg (PMF.map · _) (funext fun e => ?_)) Moulin.Gadgets.key
  exact Prod.ext (funext fun _ => add_comm _ _) (funext fun _ => add_comm _ _)

theorem masks : Masks := by
  intro shown i j hij hi hj
  let S (l : Fin 12) := {x : Fin 512 // shown l ↔ x.val < 329}
  have ne (l) : Nonempty (S l) := if h : shown l then ⟨⟨0, by simp [h]⟩⟩ else ⟨⟨400, by simp [h]⟩⟩
  have small {l} (h : shown l) (ψ : ℕ → ℝ≥0∞) : mean (unif (S l)) (fun a => ψ a.1.val) = mean (unif (Fin 329)) fun a => ψ a.val := by
    let e : S l ≃ Fin 329 := ⟨fun a => ⟨a.1.val, a.2.1 h⟩, fun a => ⟨⟨a.val, by omega⟩, iff_of_true h a.2⟩, fun _ => rfl, fun _ => rfl⟩
    rw [← unif_map_equiv e, mean_map]; rfl
  rw [Moulin.Gadgets.given_range (fun (n : ∀ l, S l) l => (n l).1) (fun n n' e => funext fun l => Subtype.ext (congrFun e l))
    fun n => ⟨fun h => ⟨fun l => ⟨n l, h l⟩, rfl⟩, fun ⟨m, e⟩ l => e ▸ (m l).2⟩]
  refine ext_mean fun φ => ?_
  simp only [mean_bind', mean_pure', mean_map]
  refine (mean_two (S := S) hij fun a b => mean (unif (Fin (2 ^ 40))) fun c => mean (unif (Fin (2 ^ 40))) fun c' =>
    φ (2 ^ 40 * a.1.val + c.val, 2 ^ 40 * b.1.val + c'.val)).trans ?_
  rw [small hi fun a => mean (unif (S j)) fun b => mean (unif (Fin (2 ^ 40))) fun c => mean (unif (Fin (2 ^ 40))) fun c' =>
    φ (2 ^ 40 * a + c.val, 2 ^ 40 * b.1.val + c'.val), ← mean_join fun R => mean (unif (Fin shortRange)) fun R' => φ (R, R'.val)]
  refine mean_congr _ fun a _ => ?_
  rw [mean_comm]
  refine mean_congr _ fun c _ => ?_
  rw [small hj fun b => mean (unif (Fin (2 ^ 40))) fun c' => φ (2 ^ 40 * a.val + c.val, 2 ^ 40 * b + c'.val),
    mean_join fun R' => φ (2 ^ 40 * a.val + c.val, R')]

end MoulinCores
