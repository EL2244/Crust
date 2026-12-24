import MoulinCores.Proof.Circuits.Nonce
import MoulinCores.Proof.Table.Magnitudes

/-! # Controls on the programs for nonces -/
noncomputable section
namespace MoulinCores.Witness
open Common SeedEngine MoulinCores.Circuits Finset Classical

/-- The sign, if its square opens modulo `2^12` alone: the root comes from the reply in the smaller ring. -/
def shortSign (ϱ : Short) : Short :=
  let r : Short := (root (n := 11) (square (ϱ.val : ZMod (2 ^ 12)))).val
  (ϱ - r) * Ring.inverse (-1 - 2 * r)
/-- **Control.** Let the sign be lifted modulo `2^12`. At the drawn value `2^12` the sign bit is 0 and the lifted wire is this bit modulo `2^12`, but for
each magnitude `m` the wire `m - 31 s` lies outside `[-31, 31]`. -/
theorem short_sign_fails : parity (n := 16) (2 ^ 12) = 0 ∧ ((shortSign (2 ^ 12)).val : ZMod (2 ^ 12)) = 0 ∧
    ∀ m : Fin 32, 31 < |((m.val : Short) - 31 * shortSign (2 ^ 12)).valMinAbs| := by
  have z : root (n := 11) (square (0 : ZMod (2 ^ 12))) = 0 :=
    Proof.eq_of_square (root_square (n := 11) 0).2 ((root_square (n := 11) 0).1.trans (by decide))
  have v : (((2 ^ 12 : Short).val : ℕ) : ZMod (2 ^ 12)) = 0 := by decide +kernel
  have i : Ring.inverse (-1 : Short) = -1 := Ring.inverse_unit (-1)
  have e : shortSign (2 ^ 12) = -2 ^ 12 := by
    simp only [shortSign, v, z, ZMod.val_zero, Nat.cast_zero, mul_zero, sub_zero, i, mul_neg, mul_one]
  rw [e]; decide +kernel

/-- **Control.** No function of 64 fair bits draws the magnitudes, so a cell index with one bit too few misses the table. -/
theorem one_bit_short (f : Pick 4 60 → Fin 32) : (unif (Pick 4 60)).map f ≠ byMass magnitudes := fun h => by
  have a := congrArg (fun p => mean p fun m => ind (m = 28)) h
  have m : magnitudes 28 = 1 := by rw [magnitudes_eq]; decide +kernel
  have c : Fintype.card (Pick 4 60) = 2 ^ 64 := by simp
  simp only [mean_map] at a
  rw [mean_ind_eq, CoinCheck.byMass_eq _ aliasTables.2.1 (by norm_num), m, mean_unif, c] at a
  obtain ⟨n, hn⟩ : ∃ n : ℕ, ∑ x, ind (f x = 28) = n := ⟨∑ x, if f x = 28 then 1 else 0, by
    rw [Nat.cast_sum]; exact sum_congr rfl fun x _ => by by_cases e : f x = 28 <;> simp [ind, e]⟩
  rw [hn] at a
  have b := congrArg ENNReal.toReal a
  simp only [ENNReal.toReal_div, ENNReal.toReal_natCast] at b
  rw [div_eq_div_iff (by positivity) (by positivity)] at b
  rw [← Nat.cast_mul, ← Nat.cast_mul, Nat.cast_inj] at b
  omega

/-- **Control.** The product of three source bits is no single gate. -/
theorem three_bits_no_gate : ¬ Kept (Set.range fun (i : Fin 3) (ω : Fin 3 → Bit) => ω i) [fun ω => ω 0 * ω 1 * ω 2] := fun h => by
  have z : ∑ ω : Fin 3 → Bit, ω 0 * ω 1 * ω 2 = 0 := by
    refine Submodule.span_induction (p := fun g _ => ∑ ω, g ω = 0) ?_ (by simp) (fun a b _ _ x y => by simp [sum_add_distrib, x, y])
      (fun c a _ x => by simp [← mul_sum, x]) h.1
    rintro _ ⟨a, ha | ⟨i, rfl⟩, b, hb | ⟨j, rfl⟩, rfl⟩
    · subst ha hb; decide
    · subst ha; revert j; decide
    · subst hb; revert i; decide
    · revert i j; decide
  revert z; decide

end MoulinCores.Witness
