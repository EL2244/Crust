import Mathlib
import Common.Basic
open Common

noncomputable section
namespace Shared.Games.Strong
open Classical Finset Function

namespace Format

theorem ofDigits_digit' (b : ℕ) (hb : 1 < b) : ∀ (L : List ℕ), (∀ a ∈ L, a < b) → ∀ i,
    Nat.ofDigits b L / b ^ i % b = L.getD i 0
  | [], _, i => by simp
  | a :: L, h, 0 => by
    simp only [Nat.ofDigits_cons, pow_zero, Nat.div_one, List.getD_cons_zero]
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (h a (by simp))]
  | a :: L, h, i + 1 => by
    simp only [Nat.ofDigits_cons, List.getD_cons_succ]
    have ha := h a (by simp)
    rw [pow_succ', ← Nat.div_div_eq_div_mul]
    have : (a + b * Nat.ofDigits b L) / b = Nat.ofDigits b L := by
      rw [Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt ha, zero_add]
    rw [this]
    exact ofDigits_digit' b hb L (fun x hx => h x (by simp [hx])) i

def bytesOf' (N L : ℕ) : Bytes := List.ofFn fun j : Fin L => Fin.ofNat 256 (N / 256 ^ j.val)

theorem ofDigits_bytesOf' (N : ℕ) : ∀ L, Nat.ofDigits 256 ((bytesOf' N L).map Fin.val) = N % 256 ^ L
  | 0 => by simp [bytesOf', Nat.mod_one]
  | L + 1 => by
    have h := ofDigits_bytesOf' (N / 256) L
    simp only [bytesOf', List.ofFn_succ, List.map_cons, Nat.ofDigits_cons, Fin.val_zero, pow_zero, Nat.div_one,
      Fin.val_succ] at h ⊢
    have e : (List.ofFn fun j : Fin L => Fin.ofNat 256 (N / 256 ^ (j.val + 1))) =
        List.ofFn fun j : Fin L => Fin.ofNat 256 (N / 256 / 256 ^ j.val) := by
      congr 1; funext j; rw [pow_succ', Nat.div_div_eq_div_mul]
    rw [e, h, Fin.val_ofNat, pow_succ', Nat.mod_mul]

def fieldsOf' (a : Fin 1280 → ℕ) : ℕ := Nat.ofDigits (2 ^ 20) (List.ofFn a)

theorem field_fieldsOf' (a : Fin 1280 → ℕ) (ha : ∀ i, a i < 2 ^ 20) (i : Fin 1280) :
    fieldsOf' a / 2 ^ (20 * i.val) % 2 ^ 20 = a i := by
  have := ofDigits_digit' (2 ^ 20) (by norm_num) (List.ofFn a) (by
    intro x hx; obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hx; exact ha j) i
  rw [pow_mul, fieldsOf', this, List.getD_eq_getElem _ _ (by rw [List.length_ofFn]; exact i.isLt), List.getElem_ofFn]

theorem fieldsOf_lt' (a : Fin 1280 → ℕ) (ha : ∀ i, a i < 2 ^ 20) : fieldsOf' a < 256 ^ 3200 := by
  have := Nat.ofDigits_lt_base_pow_length (b := 2 ^ 20) (l := List.ofFn a) (by norm_num) (by
    intro x hx; obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hx; exact ha j)
  simp only [List.length_ofFn] at this
  calc fieldsOf' a < (2 ^ 20) ^ 1280 := this
    _ = 2 ^ (20 * 1280) := (pow_mul 2 20 1280).symm
    _ = (2 ^ 8) ^ 3200 := by rw [← pow_mul]
    _ = 256 ^ 3200 := by norm_num

theorem unpack_field' {v : Fq} (h : -524288 < v.valMinAbs ∧ v.valMinAbs ≤ 524288) :
    (524288 - v.valMinAbs).toNat < 2 ^ 20 ∧ (524288 - ((524288 - v.valMinAbs).toNat : ℕ) : Fq) = v := by
  refine ⟨by omega, ?_⟩
  have e : (((524288 - v.valMinAbs).toNat : ℕ) : ℤ) = 524288 - v.valMinAbs := Int.toNat_of_nonneg (by omega)
  have e2 : (((524288 - v.valMinAbs).toNat : ℕ) : Fq) = ((524288 - v.valMinAbs : ℤ) : Fq) := by
    rw [← e]; push_cast; rfl
  rw [e2]
  push_cast
  ring

end Format
end Shared.Games.Strong
