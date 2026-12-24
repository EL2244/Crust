import Graupel.Statement.LockMask
/-! # The leading secret -/
noncomputable section
namespace Graupel.Lock
open Classical Finset Function Common
instance prime : Fact P.Prime := ⟨by norm_num [P]⟩
theorem p_ne : (P : ℝ) ≠ 0 := by norm_num [P]
theorem tt_eq : (P4 : ℝ) = (P : ℝ) ^ 4 := Nat.cast_pow P 4
theorem digit_eq {l l' n i : ℕ} (h : l ≡ l' [MOD P ^ n]) (hi : i < n) : digitP i l = digitP i l' := by
  have h' : l ≡ l' [MOD P ^ i * P] := h.of_dvd (by rw [← pow_succ]; exact pow_dvd_pow P hi)
  unfold digitP
  rw [ZMod.natCast_eq_natCast_iff', ← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self, h']
theorem quotient_eq {l l' n : ℕ} {u : ℤ} (h : (l : ℤ) - l' = P ^ n * u) : u = (l / P ^ n : ℕ) - (l' / P ^ n : ℕ) := by
  have m : l' ≡ l [MOD P ^ n] := (Nat.modEq_iff_dvd).2 ⟨u, by push_cast; exact h⟩
  have a : (l : ℤ) = P ^ n * (l / P ^ n : ℕ) + (l % P ^ n : ℕ) := by exact_mod_cast (Nat.div_add_mod l (P ^ n)).symm
  have b : (l' : ℤ) = P ^ n * (l' / P ^ n : ℕ) + (l % P ^ n : ℕ) := by
    rw [← show l' % P ^ n = l % P ^ n from m]; exact_mod_cast (Nat.div_add_mod l' (P ^ n)).symm
  have z : ((P : ℤ) ^ n) ≠ 0 := by norm_num [P]
  refine mul_left_cancel₀ z ?_
  rw [← h]; linear_combination a - b
theorem scaled (j n : ℕ) (y u : ℤ) : (P : ℝ) ^ j * y * ((P : ℤ) ^ n * u : ℤ) / P4 = y * u * (P : ℝ) ^ ((j + n : ℤ) - 4) := by
  rw [tt_eq, zpow_sub₀ p_ne, zpow_add₀ p_ne]
  push_cast
  simp only [zpow_natCast, zpow_ofNat]
  field_simp
theorem leading : Leading := fun l l' ne => by
  intro d
  have d0 : d ≠ 0 := fun h => ne (Fin.ext (by have : (l.val : ℤ) - l'.val = 0 := h; omega))
  obtain ⟨u, hu⟩ := padicValInt_dvd (p := P) d
  generalize hn : padicValInt P d = n at hu
  have unit : ¬ (P : ℤ) ∣ u := fun ⟨v, hv⟩ => by
    have := (padicValInt_dvd_iff (p := P) (n + 1) d).1 ⟨v, by rw [hu, hv]; ring⟩
    omega
  have small : n ≤ 3 := by
    by_contra big
    have dv : ((P : ℤ) ^ 4) ∣ d := (pow_dvd_pow _ (by omega)).trans ⟨u, hu⟩
    have a : l.val < 769 ^ 4 := l.2
    have b : l'.val < 769 ^ 4 := l'.2
    have := Int.le_of_dvd (abs_pos.2 d0) ((dvd_abs _ _).2 dv)
    have e : d = l.val - l'.val := rfl
    have : (769 : ℤ) ^ 4 ≤ |d| := this
    rcases abs_cases d with h | h <;> omega
  have cast : (u : ZP) = digitP n l - digitP n l' := by rw [quotient_eq hu]; unfold digitP; push_cast; rfl
  refine ⟨n, u, small, hu, unit, fun i hi => digit_eq ?_ hi, cast, fun h => unit ?_, fun b => ?_, ?_, fun j y hj => ?_⟩
  · exact ((Nat.modEq_iff_dvd).2 ⟨u, by push_cast; exact hu⟩ : l'.val ≡ l.val [MOD P ^ n]).symm
  · rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, cast, h, sub_self]
  · rw [lead, if_pos d0, hn]
  · interval_cases n <;> rfl
  · intro t
    have ht : t = y * u * (P : ℝ) ^ ((j + n : ℤ) - 4) := by rw [← scaled, ← hu]
    refine ⟨ht, fun h => ⟨y * u * P ^ (j + n - 4), ?_⟩, fun h => ?_⟩
    · rw [ht, show (j + n : ℤ) - 4 = (j + n - 4 : ℕ) by omega]; push_cast; rw [zpow_natCast]
    · rw [ht, show (j + n : ℤ) - 4 = -1 by omega, zpow_neg_one, div_eq_mul_inv]
theorem lead_none {d b : ℤ} : lead d b = none ↔ d = 0 ∧ b = 0 := by
  unfold lead; split_ifs <;> simp_all
theorem mask_level (A D b x) : mask A D 0 b x = b * product (A 4) (D 4) x / P := by simp [mask]
theorem level : Level := fun a l' => by
  refine ⟨fun h => ?_, lead_none, fun h A D x => ?_⟩
  · have e : l' = a.v := Fin.ext (by have : (a.v.val : ℤ) - l'.val = 0 := h; omega)
    refine ⟨e, ?_, fun A D x => by rw [h, mask_level]⟩
    rw [h, lead, if_neg (by simp), Picked.rejected, e]
    split_ifs <;> simp_all
  · rw [(lead_none.1 h).1, (lead_none.1 h).2, mask_level]; simp
end Graupel.Lock
