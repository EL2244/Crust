import Graupel.LockHides.Proof.Lead
import Common.Tools.GaussTheta
import Common.OracleGames.Proof.ReprogramWhole
/-! # A uniform sample gives a uniform symbol -/
noncomputable section
namespace Graupel.Lock
open Classical Finset Function Common
open Common.Reprogram (unif_equiv unif_prod unif_update)
theorem gauss_add {s : ℝ} (hs : s ≠ 0) (c : ℝ) (i : ℤ) : gauss s (c + i) = (gauss s c).map (· + i) := by
  ext z
  rw [PMF.map_apply, tsum_eq_single (z - i)]
  · rw [if_pos (by omega), Gauss.gauss_apply hs, Gauss.gauss_apply hs, Gauss.theta_add_int]
    congr 3; push_cast; ring
  · intro y hy; rw [if_neg]; omega
theorem wireMod_eq (rest V : ℝ) : noisyMod rest V = (noisy rest V).map Int.cast := by first | rfl | exact PMF.map_id _
variable {rest : ℝ} (h : rest ≠ 0)
include h
theorem wireMod_add (V : ℝ) (i : ℤ) : noisyMod rest (V + i / 2 ^ 11) = (noisyMod rest V).map (· + (i : Symbol)) := by
  rw [wireMod_eq, wireMod_eq, noisy, noisy, show (2 : ℝ) ^ 11 * (V + i / 2 ^ 11) = 2 ^ 11 * V + i by ring, gauss_add h, PMF.map_comp, PMF.map_comp]
  exact congrArg (PMF.map · _) (funext fun y => Int.cast_add y i)
theorem wireMod_whole {V V' : ℝ} (w : Whole (V' - V)) : noisyMod rest V' = noisyMod rest V := by
  obtain ⟨z, hz⟩ := w
  have zero : ((2 ^ 11 * z : ℤ) : Symbol) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 ⟨z, by push_cast; ring⟩
  rw [show V' = V + (2 ^ 11 * z : ℤ) / 2 ^ 11 by push_cast; linear_combination hz, wireMod_add h, zero]
  simp only [add_zero]; exact PMF.map_id _
omit h in
theorem unif_of_shift {P : PMF Symbol} (keep : P.map (· + 1) = P) : P = unif Symbol := by
  have step (x : Symbol) : P (x + 1) = P x := by
    conv_lhs => rw [← keep]
    rw [PMF.map_apply, tsum_eq_single x, if_pos rfl]
    exact fun y hy => if_neg fun e => hy (add_right_cancel e).symm
  have all (k : ℕ) : P k = P 0 := by
    induction k with
    | zero => rw [Nat.cast_zero]
    | succ k ih => rw [Nat.cast_succ, step, ih]
  have same (x : Symbol) : P x = P 0 := by rw [← ZMod.natCast_zmod_val x, all]
  have total := P.tsum_coe
  rw [tsum_fintype, sum_congr rfl fun x _ => same x, sum_const, card_univ, nsmul_eq_mul] at total
  ext x
  rw [same, PMF.uniformOfFintype_apply]
  exact ENNReal.eq_inv_of_mul_eq_one_left (by rw [mul_comm]; exact total)
theorem wire_uniform (V : ℝ) (N : ℕ) [NeZero N] (dv : 2 ^ 11 ∣ N) :
    ((unif (Fin N × ZP)).bind fun w => noisyMod rest (V + (gridPoint w.1 + w.2.val) / P)) = unif Symbol := by
  obtain ⟨c, hc⟩ := dv
  have N0 : (N : ℝ) ≠ 0 := NeZero.ne _
  have : NeZero (P * N) := ⟨mul_ne_zero (by decide) (NeZero.ne N)⟩
  let e : Fin N × ZP ≃ Fin (P * N) := (Equiv.prodComm _ _).trans (finProdFinEquiv (m := P) (n := N))
  let F (y : Fin (P * N)) := noisyMod rest (V + y.val / (P * N))
  have grid : (fun w : Fin N × ZP => noisyMod rest (V + (gridPoint w.1 + w.2.val) / P)) = fun w => F (e w) := funext fun w => by
    have : (e w).val = w.1.val + N * w.2.val := rfl
    simp only [F, this, gridPoint]
    congr 2
    push_cast
    field_simp
  rw [grid, unif_equiv e F]
  refine unif_of_shift ?_
  rw [PMF.map_bind, ← unif_equiv (Equiv.addRight (Fin.ofNat (P * N) (P * c))) F]
  refine congrArg _ (funext fun y => ?_)
  have one := wireMod_add h (V + y.val / (P * N)) 1
  rw [Int.cast_one, Int.cast_one] at one
  refine one.symm.trans (wireMod_whole h ⟨(y.val + P * c) / (P * N), ?_⟩)
  have a : (Equiv.addRight (Fin.ofNat (P * N) (P * c)) y).val = (y.val + P * c) % (P * N) := by
    simp [Fin.val_add]
  have b : ((y.val + P * c : ℕ) : ℝ) = (P * N : ℕ) * ((y.val + P * c) / (P * N) : ℕ) + ((y.val + P * c) % (P * N) : ℕ) := by
    exact_mod_cast (Nat.div_add_mod _ _).symm
  have c' : (N : ℝ) = 2 ^ 11 * c := by rw [hc]; push_cast; ring
  have c0 : (c : ℝ) ≠ 0 := fun z => N0 (by rw [c', z, mul_zero])
  rw [a, show ((y.val + P * c) / (P * N) : ℤ) = ((y.val + P * c) / (P * N) : ℕ) by push_cast; rfl, Int.cast_natCast]
  have := p_ne
  generalize ((y.val + P * c) / (P * N) : ℕ) = k at b ⊢
  generalize ((y.val + P * c) % (P * N) : ℕ) = r at b ⊢
  push_cast at b
  field_simp
  linear_combination (2 ^ 11) * b + P * c'
omit h in
theorem uniformWire : UniformSymbol := fun _ V h =>
  ⟨by have := wireMod_add h V 1; rwa [Int.cast_one, Int.cast_one] at this, fun N _ dv => wire_uniform h V N dv⟩
end Graupel.Lock
