import Glaze.Vole.Statement.Figures
import Glaze.Vole.Proof.Table
import Glaze.Vole.Proof.Sound
import Glaze.Vole.Proof.Batch
/-! # Fields, codes and terms -/
set_option exponentiation.threshold 3000
noncomputable section
namespace Glaze.Vole
open Finset
open Common hiding P
open Glaze.Samples (P K root)

theorem le_rpow {x y : ℝ} (n : ℕ) (hn : n ≠ 0) (m : ℤ) (e : x * n = m) (h : y ^ n ≤ (2 : ℝ) ^ m) : y ≤ (2 : ℝ) ^ x := by
  refine le_of_pow_le_pow_left₀ hn (by positivity) ?_
  rwa [← Real.rpow_natCast (2 ^ x), ← Real.rpow_mul two_pos.le, e, Real.rpow_intCast]
theorem above : (2 : ℝ) ^ (219.5 : ℝ) < P ^ 5 := by
  refine lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_
  rw [← Real.rpow_natCast (2 ^ _), ← Real.rpow_mul two_pos.le, show (219.5 : ℝ) * (2 : ℕ) = (439 : ℕ) by norm_num, Real.rpow_natCast]; norm_num [P]
theorem field5 : Field5 := by
  refine ⟨Samples.prime_P, Samples.isField, ?_, above, ?_, fun Δ => ?_⟩
  · rw [← Nat.card_eq_of_bijective _ Samples.pack_bijective, Nat.card_fun, Nat.card_zmod, Nat.card_eq_fintype_card, Fintype.card_fin]
  · refine lt_of_pow_lt_pow_left₀ 5 (by positivity) ?_
    rw [← Real.rpow_natCast (2 ^ _), ← Real.rpow_mul two_pos.le, show (219.6 : ℝ) * (5 : ℕ) = (1098 : ℕ) by norm_num, Real.rpow_natCast]; norm_num [P]
  · obtain ⟨x, rfl⟩ := Samples.pack_bijective.2 Δ
    refine ⟨fun i => (x i.1).val.testBit i.2, ?_⟩
    rw [Fintype.sum_prod_type, Samples.pack]
    refine sum_congr rfl fun b _ => ?_
    have bits (k n : ℕ) : n < 2 ^ k → ∑ a : Fin k, (if n.testBit a then 2 ^ a.val else 0) = n := by
      induction k generalizing n with
      | zero => intro h; simp; omega
      | succ k ih =>
        intro h
        have := ih (n / 2) (by omega)
        rw [Fin.sum_univ_succ]
        have e (a : Fin k) : (if n.testBit a.succ then 2 ^ a.succ.val else 0) = 2 * if (n / 2).testBit a then 2 ^ a.val else 0 := by
          rw [Fin.val_succ, Nat.testBit_succ, pow_succ']; split_ifs <;> rfl
        rw [sum_congr rfl fun a _ => e a, ← mul_sum, this, Fin.val_zero, Nat.testBit_zero]
        split_ifs with c <;> simp at c <;> omega
    conv_rhs => rw [← ZMod.natCast_zmod_val (x b), ← bits 44 _ ((ZMod.val_lt _).trans (by norm_num [P])), Nat.cast_smul_eq_nsmul, nsmul_eq_mul, Nat.cast_sum, sum_mul]
    exact sum_congr rfl fun a _ => by split_ifs <;> simp
theorem codes : Codes := by
  refine ⟨⟨by norm_num, orderOf_eq_of_pow_and_pow_div_prime (by norm_num) (by simp only [P]; reduce_mod_char) fun p hp hd => ?_, rfl⟩, by norm_num,
    orderOf_eq_of_pow_and_pow_div_prime (by norm_num) (by simp only [P]; reduce_mod_char) fun p hp hd => ?_⟩
  · rw [show 122848 = 2 ^ 5 * 11 * 349 from rfl, hp.dvd_mul, hp.dvd_mul] at hd
    obtain (h | h) | h := hd
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 (hp.dvd_of_dvd_pow h); simp only [P]; reduce_mod_char; decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 11)).1 h; simp only [P]; reduce_mod_char; decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 349)).1 h; simp only [P]; reduce_mod_char; decide
  · rw [show 31990 = 2 * 5 * 7 * 457 from rfl, hp.dvd_mul, hp.dvd_mul, hp.dvd_mul] at hd
    obtain ((h | h) | h) | h := hd
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 h; simp only [P]; reduce_mod_char; decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_five).1 h; simp only [P]; reduce_mod_char; decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 7)).1 h; simp only [P]; reduce_mod_char; decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 457)).1 h; simp only [P]; reduce_mod_char; decide
theorem terms : Terms :=
  ⟨le_rpow 10 (by norm_num) (-2049) (by norm_num) (by norm_num [P, Nat.choose_two_right]), le_rpow 5 (by norm_num) (-1003) (by norm_num) (by norm_num [P]),
    by norm_num [Nat.choose], by norm_num, le_rpow 5 (by norm_num) (-1249) (by norm_num) (by norm_num), le_rpow 5 (by norm_num) (-516) (by norm_num) (by norm_num [P])⟩
theorem onRelation : OnRelation := by
  intro _ K _ _ _ Γ _ _ adv h card laws few hq hh
  refine (sound _ K _ _ Γ adv _ h (fun x l => by obtain ⟨y, e⟩ := laws x; rw [e]; exact Relation.degrees y l) hq hh).trans ?_
  have c : (Fintype.card Γ.Chain : ℝ) ≤ 2 ^ 40 := by exact_mod_cast few
  rw [card, add_div, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat]
  refine add_le_add (le_trans (by gcongr) terms.2.2.2.2.2) ?_
  rw [div_eq_mul_inv, Real.rpow_neg two_pos.le]
  exact mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) above.le) h.cast_nonneg

theorem onCode : OnCode := by
  intro _ c hc C
  have places : ∑ t, #(C.used t) = 4 * (c.1 + 1) := by
    show ∑ t : Fin 4 × Fin 34, #{l : Fin (2 ^ c.2.2.2) | l.val ≤ if t.2.val < c.2.2.1 then c.2.1 else c.2.1 + 1} = _
    simp only [← Nat.lt_succ_iff, Fin.card_filter_val_lt]
    revert c; decide +kernel
  refine ⟨places, fun K _ _ _ e A card => ?_⟩
  have : Nonempty C.T := ⟨((0, 0) : Fin 4 × Fin 34)⟩
  refine (Batch.verifier _ K e C A).trans (add_le_add_right (le_trans ?_ terms.2.1) _)
  have : c.1 + 1 ≤ 122849 := (show ∀ c ∈ [(122848, 3612, 27, 12), (31990, 939, 3, 10)], c.1 + 1 ≤ 122849 by decide) c hc
  rw [places, card]; push_cast; gcongr; exact_mod_cast this

end Glaze.Vole
