import Moulin.Proof.Signer.Whole.AlgRingMul
open Common
noncomputable section
namespace Moulin.Proof.Up
open Classical Finset Function Shared.Games
open scoped ENNReal

theorem gram_slots (r : Row) (s : Pair) (i : Fin 128) :
    nth (intt (slots (r.sc1 ^ 2) (r.sc2 ^ 2) (modP s) (modP s))) i = (gram r s (i.castLE (by decide)) : ℤ) := by
  have := pairs (r.sc1 ^ 2) (r.sc2 ^ 2) s s
  push_cast at this
  rw [this, intt_ntt, nth, dif_pos (by omega)]
  rfl
theorem gram_scaled (c : Class) (s : Pair) (k : Fin 256) :
    ((c.row.sc1 : Fp) ^ 2)⁻¹ • ((gram c.row s k : ℤ) : Fp) = (gram' c.row s k : ℤ) := by
  obtain ⟨m, hm⟩ : ∃ m : ℕ, c.row.sc2 = c.row.sc1 * m := by cases c; exacts [⟨4, rfl⟩, ⟨4, rfl⟩]
  have h0 : c.row.sc1 ≠ 0 ∧ c.row.sc1 < P := by cases c <;> decide
  have h1 : (c.row.sc1 : Fp) ≠ 0 := fun e =>
    absurd (Nat.le_of_dvd (Nat.pos_of_ne_zero h0.1) ((ZMod.natCast_eq_zero_iff _ _).1 e)) (not_le.2 h0.2)
  obtain ⟨z, hz⟩ : (c.row.sc1 : ℤ) ^ 2 ∣ gram c.row s k :=
    dvd_add (dvd_mul_right _ _) (Dvd.dvd.mul_right (pow_dvd_pow_of_dvd (by rw [hm]; push_cast; exact dvd_mul_right _ _) 2) _)
  rw [gram', hz, Int.mul_ediv_cancel_left _ (pow_ne_zero 2 (Int.natCast_ne_zero.2 h0.1)), smul_eq_mul]
  push_cast
  rw [inv_mul_cancel_left₀ (pow_ne_zero 2 h1)]
theorem sides_eq (f : Fin 256 → ℤ) : sides f = ∑ i : Fin 127, f (i.succ.castLE (by decide)) := by
  refine (sum_bij (fun (i : Fin 127) _ => i.succ.castLE (by decide)) (fun i _ => ?_) (fun i _ j _ e => ?_) (fun k hk => ?_)
    fun _ _ => rfl).symm
  · exact mem_filter.2 ⟨mem_univ _, Nat.succ_pos _, i.2⟩
  · exact Fin.succ_injective _ (Fin.castLE_injective _ e)
  · have := (mem_filter.1 hk).2
    exact ⟨⟨k.val - 1, by omega⟩, mem_univ _, Fin.ext (by show k.val - 1 + 1 = _; omega)⟩
theorem caps_lt (c : Class) : c.row.cap0 < P ∧ c.row.cap1 < P := by cases c <;> decide

end Moulin.Proof.Up
