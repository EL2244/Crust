import Ml87.Glaze.Groups.Proof.Relation.Laws
-- A copy of `Ml87.Glaze.Joined.Proof.Relation.Key` for keys on small groups.
/-! # The relation of a key block -/
noncomputable section
namespace Glaze.Game.Joined.Relation
open Finset MvPolynomial Matrix

theorem bit_cases {u : Score} (h : u ^ 2 - u = 0) : u = 0 ∨ u = 1 := by
  rw [sq, ← mul_sub_one, mul_eq_zero, sub_eq_zero] at h; exact h
theorem bit_square (b : Bool) : (b.toNat : Score) ^ 2 - b.toNat = 0 := by cases b <;> simp
theorem eval_kappa (w : Spot .key → Score) (t : Fin 128) :
    eval w (kappaForm t) = weigh (fun n => w (spot n)) (reach t).2.1 (reach t).2.2 (2 * (reach t).1) - (reach t).1 := by
  simp only [kappaForm, map_sub, eval_ranged w, entry, eval_X, map_intCast]
theorem eval_tie (s : KeyClaim) (w : Spot .key → Score) {κ : Fin 128 → ℤ} (h : ∀ t, eval w (kappaForm t) = κ t) (j : Fin 4) :
    eval w (keyForm s (.inr j)) = w (spot j) + (s.Υ *ᵥ hat κ) j - s.t j := by
  simp only [keyForm, entry, map_sub, map_add, map_sum, smul_eval, eval_X, eval_C, h, mulVec, dotProduct, hat_eq, sum_selfAdjoint (zeta_pow _), mul_sum, mul_assoc]
theorem eval_bit (s : KeyClaim) (w : Spot .key → Score) (i : Fin 1286) : eval w (keyForm s (.inl i)) = w (spot (4 + i)) ^ 2 - w (spot (4 + i)) := by
  simp only [keyForm, entry, map_sub, map_pow, eval_X]
theorem reach_eq (t : Fin 128) : t = 0 ∧ reach t = (29524, 4, 16) ∨ (t ≠ 0 ∧ t.val ≠ 0) ∧ reach t = (364, 10 + 10 * t.val, 10) := by
  by_cases h : t = 0
  · exact .inl ⟨h, if_pos h⟩
  · exact .inr ⟨⟨h, fun e => h (Fin.ext e)⟩, if_neg h⟩

theorem keyLifts : KeyLifts := fun Γ s => by
  refine ⟨fun w h => ⟨fun t => ?_, funext fun j => ?_⟩, fun x w h e l => ?_⟩
  · have bit (n) (a : 4 ≤ n) (b : n < 1290) : w (spot n) = 0 ∨ w (spot n) = 1 := by
      have := bit_cases ((eval_bit s w ⟨n - 4, by omega⟩).symm.trans (h (.inl _)))
      rwa [Nat.add_sub_cancel' a] at this
    have ht := t.2
    show |(eval w (kappaForm t)).valMinAbs| ≤ _
    rw [eval_kappa]
    rcases reach_eq t with ⟨d, r⟩ | ⟨⟨d, d'⟩, r⟩ <;> simp only [r]
    · obtain ⟨x, a, b, e⟩ := weigh_mem (β := fun n => w (spot n)) 4 16 (R := 2 * 29524) (by norm_num) fun i _ => bit _ (by omega) (by omega)
      rw [e, ← Int.cast_sub, Argument.valMinAbs_cast (abs_le.2 (by omega)), if_pos d, abs_le]; omega
    · obtain ⟨x, a, b, e⟩ := weigh_mem (β := fun n => w (spot n)) (10 + 10 * t) 10 (R := 2 * 364) (by norm_num) fun i _ => bit _ (by omega) (by omega)
      rw [e, ← Int.cast_sub, Argument.valMinAbs_cast (abs_le.2 (by omega)), if_neg d, abs_le]; omega
  · have := (eval_tie s w (κ := (keyOf w).1) (fun t => (ZMod.coe_valMinAbs _).symm) j).symm.trans (h (.inr j))
    exact (sub_eq_zero.1 this).symm
  · rcases l with i | j
    · refine (eval_bit s w i).trans ?_
      rw [e _ (by omega), keyEntry, if_neg (by omega)]
      exact bit_square _
    · refine (eval_tie s w (κ := x.1) (fun t => ?_) j).trans ?_
      · have ht := t.2
        have short := abs_le.1 (h.1 t)
        have bits (i) (hi : i < (reach t).2.2) : w (spot ((reach t).2.1 + i)) = (bitOf (2 * (reach t).1) (x.1 t + (reach t).1) i).toNat := by
          have : (if (reach t).2.1 + i < 20 then 0 else Fin.ofNat 128 (((reach t).2.1 + i) / 10 - 1)) = t ∧ 4 ≤ (reach t).2.1 ∧ (reach t).2.1 + i < 1290 := by
            rcases reach_eq t with ⟨d, r⟩ | ⟨⟨d, d'⟩, r⟩ <;> simp only [r] at hi ⊢
            · exact ⟨by rw [if_pos (by omega), d], by omega⟩
            · exact ⟨by rw [if_neg (by omega)]; exact Fin.ext (by rw [Fin.val_ofNat]; omega), by omega⟩
          rw [e _ this.2.2, keyEntry, if_neg (by omega)]
          simp only [this.1, Nat.add_sub_cancel_left]
        have range : 2 * (reach t).1 < 2 ^ (reach t).2.2 ∧ 0 ≤ x.1 t + (reach t).1 ∧ x.1 t + (reach t).1 ≤ 2 * (reach t).1 := by
          rcases reach_eq t with ⟨d, r⟩ | ⟨⟨d, d'⟩, r⟩ <;> simp only [r]
          · rw [if_pos d] at short; omega
          · rw [if_neg d] at short; omega
        rw [eval_kappa, weigh_bits range.1 range.2.1 range.2.2 bits, Int.cast_add, add_sub_cancel_right]
      · rw [e _ (by omega), keyEntry, if_pos j.2, Fin.ofNat_val_eq_self, h.2]
        exact sub_self _

end Glaze.Game.Joined.Relation
