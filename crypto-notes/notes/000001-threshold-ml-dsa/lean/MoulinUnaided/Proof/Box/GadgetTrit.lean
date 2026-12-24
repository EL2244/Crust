import MoulinUnaided.Proof.Box.Gadget
open Moulin Moulin.Proof
noncomputable section
namespace MoulinUnaided.Box
open Classical Finset Function Shared.Games
open scoped ENNReal

theorem omega_sum : unity ^ 2 + unity + 1 = 0 := by decide +kernel
theorem omega_cube : unity ^ 3 = 1 := by linear_combination (unity - 1) * omega_sum
theorem omega_diff : unity - unity ^ 2 ≠ 0 := by decide +kernel
theorem cube_roots {w : Fp} (h : w ^ 3 = 1) : w = 1 ∨ w = unity ∨ w = unity ^ 2 := by
  have : (w - 1) * ((w - unity) * (w - unity ^ 2)) = 0 := by
    linear_combination h - (w - 1) * w * omega_sum + (w - 1) * omega_cube
  simpa only [mul_eq_zero, sub_eq_zero] using this
theorem root_cube {x : Fp} (hx : x ≠ 0) : cubeRoot (x * (x * x)) ^ 3 = x * (x * x) := by
  have h : x ^ (P - 1) = 1 := ZMod.pow_card_sub_one_eq_one hx
  have e : 3 * (3661460056747 * 3) = 3 + (P - 1) * 2 := by norm_num
  rw [cubeRoot, show x * (x * x) = x ^ 3 by ring, ← pow_mul, ← pow_mul, e, pow_add, pow_mul, h, one_pow, mul_one]
def unit3 (d : Fin 3) : Fp := unity ^ (d + 2).val
theorem unit3_cube (d : Fin 3) : unit3 d ^ 3 = 1 := by rw [unit3, ← pow_mul, mul_comm, pow_mul, omega_cube, one_pow]
theorem unit3_injective : Injective unit3 := by decide +kernel
theorem unit3_trit : ∀ d : Fin 3, unit3 d - unit3 d ^ 2 = (unity - unity ^ 2) * (((d.val : ℕ) : Fp) - 1) := by decide +kernel
theorem unit3_onto {w : Fp} (h : w ^ 3 = 1) : ∃ d, unit3 d = w := by
  rcases cube_roots h with rfl | rfl | rfl
  exacts [⟨1, by decide +kernel⟩, ⟨2, by decide +kernel⟩, ⟨0, by decide +kernel⟩]
theorem trit_of {r : Fp} (hr : r ≠ 0) (d : Fin 3) :
    (unity - unity ^ 2)⁻¹ • (r⁻¹ • (unit3 d * r) - r⁻¹ ^ 2 • (unit3 d * r * (unit3 d * r))) = ((d.val : ℕ) : Fp) - 1 := by
  have e : r⁻¹ • (unit3 d * r) - r⁻¹ ^ 2 • (unit3 d * r * (unit3 d * r)) = unit3 d - unit3 d ^ 2 := by
    simp only [smul_eq_mul]; field_simp
  rw [e, unit3_trit, smul_eq_mul, inv_mul_cancel_left₀ omega_diff]
theorem total_trits (ι : Type) [Fintype ι] (view : ℕ → Fp) (w : ℕ) : ∃ N w', ∀ F,
    (trits ι).total view w F = N * ∑' e : ι → Fin 3, F (fun i => (((e i).val : ℕ) : Fp) - 1) w' := by
  let s := since ι view w
  refine ⟨if ∀ i, s i ≠ 0 ∧ cubeRoot (s i) ^ 3 = s i then 1 else 0, w + Fintype.card ι, fun F => ?_⟩
  simp only [trits, total_bind, total_fresh, total_mul, total_tell, total_need, total_pure]
  split_ifs with h
  · let laid (e : ι → Fin 3) : ι → Fp := fun i => unit3 (e i) * cubeRoot (s i)
    have h0 (i) : cubeRoot (s i) ≠ 0 := fun e => (h i).1 (by rw [← (h i).2, e]; ring)
    have cu (e) : laid e * (laid e * laid e) = s := funext fun i => by
      show unit3 (e i) * cubeRoot (s i) * (unit3 (e i) * cubeRoot (s i) * (unit3 (e i) * cubeRoot (s i))) = s i
      linear_combination cubeRoot (s i) ^ 3 * unit3_cube (e i) + (h i).2
    have inj : Injective laid := fun e e' he => funext fun i =>
      unit3_injective (mul_right_cancel₀ (h0 i) (congrFun he i))
    rw [one_mul, ← inj.tsum_eq]
    · refine tsum_congr fun e => ?_
      rw [cu, if_pos rfl, if_pos fun i => (h i).1]
      exact congrArg (F · _) (funext fun i => trit_of (h0 i) (e i))
    · intro a ha
      have e : s = a * (a * a) := by_contra fun e => ha (if_neg e)
      have one (i) : ∃ d, unit3 d = a i * (cubeRoot (s i))⁻¹ := unit3_onto (by
        rw [mul_pow, inv_pow, (h i).2, show a i ^ 3 = s i by rw [e]; show _ = a i * (a i * a i); ring, mul_inv_cancel₀ (h i).1])
      choose d hd using one
      exact ⟨d, funext fun i => by show unit3 (d i) * cubeRoot (s i) = a i; rw [hd, inv_mul_cancel_right₀ (h0 i)]⟩
  · rw [zero_mul, ENNReal.tsum_eq_zero]
    intro a
    split_ifs with e h'
    · refine absurd (fun i => ?_) h
      have hs : s i = a i * (a i * a i) := congrFun e i
      have hi : a i * (a i * a i) ≠ 0 := h' i
      exact ⟨hs ▸ hi, hs ▸ root_cube (left_ne_zero_of_mul hi)⟩
    all_goals rfl
def digit : (Fin 2 → Fin 3) ≃ Fin 9 where
  toFun t := ⟨t 0 + 3 * t 1, by omega⟩
  invFun d := ![⟨d % 3, by omega⟩, ⟨d / 3, by omega⟩]
  left_inv := by decide
  right_inv := by decide
def digits : (Trit → Fin 3) ≃ Signs :=
  (Equiv.curry _ _ _).trans ((Equiv.piCongrRight fun _ => digit).trans (Equiv.sumArrowEquivProdArrow _ _ _))
theorem keyOn_trit (e : Trit → Fin 3) : keyOn (fun j => (((e j).val : ℕ) : Fp) - 1) = modP (keyOf (digits e)) := by
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
  · show _ = ((((e (.inl i, 0)).val + 3 * (e (.inl i, 1)).val : ℕ) - 4 : ℤ) : Fp)
    simp only [keyOn, smul_eq_mul]; push_cast; ring
  · show _ = ((((e (.inr i, 0)).val + 3 * (e (.inr i, 1)).val : ℕ) - 4 : ℤ) : Fp)
    simp only [keyOn, smul_eq_mul]; push_cast; ring
end MoulinUnaided.Box
