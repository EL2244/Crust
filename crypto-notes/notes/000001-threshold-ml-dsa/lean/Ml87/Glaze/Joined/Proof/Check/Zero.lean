import Ml87.Glaze.Joined.Proof.Check.Bounds
import Ml87.Glaze.Centred.Proof.Check.Zero
-- A copy of `Glaze.Joined.Proof.Check.Zero` at the constants of ML-DSA-87.
/-! # The check passes the rest zero, and refuses long rests -/
noncomputable section
namespace Glaze.Game.Joined.Check
open Common hiding Vec
open Common.KeyOnly JointTest Classical Row
open Finset hiding image
open Centred (waves_cancel wave_zero)
variable {L : Line}

theorem checkShort : CheckShort := by
  intro L hL x e
  rw [check_eq] at e
  split_ifs at e with c
  swap; · exact absurd e (by simp)
  have short (j k) : |polyOf x j k| < 2 ^ 21 := not_le.1 fun l => (long_room (inside hL) l).not_ge c.1.1
  refine ⟨fun i => ?_, fun i => ?_⟩ <;> obtain ⟨⟨j, k⟩, rfl⟩ := finProdFinEquiv.surjective i
  · simpa [polyOf] using short (j.castLE (by norm_num)) k
  · simpa [polyOf] using short (j.natAdd 7) k

theorem zero_passes (h : In L) : (L.keyCheck 0).isSome := by
  have g0 : L.gamma 0 = 0 := funext fun t => by simp [gamma, show ∀ j, polyOf 0 j = 0 from fun j => funext fun k => by simp [polyOf], polyMul]
  obtain ⟨hb, hh, -, s0, s1⟩ := h.numbers
  have tg (z) : target L 0 z = L.follow.scale / 2 ^ 20 * 2 ^ 54 / 2 ^ 76 := by
    rw [target, show atRoot 0 z = 0 by simp [atRoot], Int.zero_ediv, zero_mul,
      show Int.sqrt (max ((0 + 2 ^ 63) / 2 ^ 64) (2 ^ 44) * 2 ^ 64) = 2 ^ 54 by decide +kernel]
  have c0 : 0 ≤ L.follow.scale / 2 ^ 20 * 2 ^ 54 / 2 ^ 76 ∧ L.follow.scale / 2 ^ 20 * 2 ^ 54 / 2 ^ 76 ≤ 2 ^ 43 := by omega
  generalize L.follow.scale / 2 ^ 20 * 2 ^ 54 / 2 ^ 76 = c at tg c0
  have ct {t} (z : t ≠ 0) : clipped L 0 t = 0 := by
    have a := waves_cancel z
    have b : |c * ∑ z, cosine t z| ≤ 2 ^ 43 * 2 ^ 12 := by rw [abs_mul, abs_of_nonneg c0.1]; gcongr; exact c0.2
    simp only [clipped, tg, ← mul_sum, if_neg z]
    rw [abs_le] at b
    omega
  have cz : clipped L 0 0 = (128 * (c * 2 ^ 48) + 2 ^ 86) / 2 ^ 87 := by simp [clipped, tg, wave_zero]
  have ar (z) : atRoot (clipped L 0) z = 2 ^ 48 * clipped L 0 0 := by
    rw [atRoot, sum_eq_zero fun t ht => by rw [ct (mem_filter.1 ht).2, zero_mul], mul_zero, add_zero]
  have k0 : 0 ≤ kappa L.toRow L.follow.scale 0 0 ∧ kappa L.toRow L.follow.scale 0 0 ≤ 2051 := by
    simp only [kappa_eq, if_true, ar, tg, inf'_const, cz]; omega
  have kg : selfAdjoint (kappa L.toRow L.follow.scale 0) = Pi.single 0 (kappa L.toRow L.follow.scale 0 0) := funext fun i => by
    have z {t} (z : t ≠ 0) : kappa L.toRow L.follow.scale 0 t = 0 := by rw [kappa_eq, if_neg z, ct z]
    by_cases e : i = 0
    · subst e; rfl
    · have e' : i.val ≠ 0 := fun e' => e (Fin.ext e')
      rw [Pi.single_eq_of_ne e, selfAdjoint]
      split_ifs
      exacts [z fun h => e' (congrArg Fin.val h), rfl, neg_eq_zero.2 (z fun h => by have : 256 - i.val = 0 := congrArg Fin.val h; omega)]
  rw [check_eq, g0, kg, if_pos]
  · rfl
  generalize kappa L.toRow L.follow.scale 0 0 = k at k0
  have kk : k ^ 2 ≤ 2051 ^ 2 := pow_le_pow_left₀ k0.1 k0.2 2
  have bb : (2 ^ 14) ^ 2 ≤ L.follow.b ^ 2 := pow_le_pow_left₀ (by norm_num) hb 2
  have one (v : ℤ) : ∑ t : Fin 256, (Pi.single 0 v : Fin 256 → ℤ) t ^ 2 = v ^ 2 := by simp [Pi.single_apply]
  have two : polyMul (Pi.single 0 k) (Pi.single 0 k) = (Pi.single 0 (k ^ 2) : Fin 256 → ℤ) := funext fun t => by
    simp [polyMul, Pi.single_apply, sq]
  refine ⟨by simp only [K4, room]; norm_num; omega, by rw [abs_le]; omega, ?_⟩
  rw [K3, two, one, one, sub_self, mul_zero]
  exact ⟨by omega, sq_nonneg _⟩

theorem checkDecides : CheckDecides := fun L h => ⟨zero_passes (inside h), Option.not_isSome_iff_eq_none.1 fun e =>
  absurd ((checkShort L h _ e).1 0) (by norm_num), fun e => by
    have a : ∀ L ∈ lines, ¬ 256 * 7 * (⌊1000 * L.width.1⌋ * L.D) ^ 2 * (List.lookup (L.T, L.N, L.T') [((7, 10, 7), (1856 : ℤ)), ((13, 19, 13), 2246), ((13, 19, 19), 389), ((17, 25, 17), 2402), ((17, 25, 25), 353)]).getD 1000 / 10 ^ 9 / 2 ≤ 0 := by
      decide +kernel
    exact a L h (by simpa using e.1)⟩

end Glaze.Game.Joined.Check
