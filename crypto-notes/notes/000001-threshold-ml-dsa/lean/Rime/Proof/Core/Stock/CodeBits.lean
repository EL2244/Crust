import Rime.Proof.Core.Stock.Plan
import Shared.Members.Bytes
noncomputable section
namespace Shared.Games.Roster.Core.Stock
open Classical Finset Function Common
open Shared.Games.Groups (le)

theorem sum_succ (B : ℕ) {n : ℕ} (v : Fin (n + 1) → ℕ) :
    ∑ i, v i * B ^ i.val = v 0 + B * ∑ i : Fin n, v i.succ * B ^ i.val := by
  rw [Fin.sum_univ_succ, mul_sum]
  simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ]
  congr 1
  exact sum_congr rfl fun i _ => by ring
theorem sum_lt (B : ℕ) : ∀ {n : ℕ} (v : Fin n → ℕ), (∀ i, v i < B) → ∑ i, v i * B ^ i.val < B ^ n
  | 0, _, _ => by simp
  | n + 1, v, h => by
    have h1 := sum_lt B (fun i => v i.succ) fun i => h _
    have h0 := h 0
    rw [sum_succ, pow_succ]
    nlinarith
theorem digit (B : ℕ) : ∀ {n : ℕ} (v : Fin n → ℕ), (∀ i, v i < B) → ∀ j : Fin n,
    (∑ i, v i * B ^ i.val) / B ^ j.val % B = v j
  | 0, _, _, j => j.elim0
  | n + 1, v, h, j => by
    have h0 := h 0
    rw [sum_succ]
    refine Fin.cases ?_ (fun j => ?_) j
    · simp [Nat.mod_eq_of_lt h0]
    · rw [Fin.val_succ, pow_succ, mul_comm (B ^ j.val), ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ (by omega),
        Nat.div_eq_of_lt h0, zero_add]
      exact digit B (fun i => v i.succ) (fun i => h _) j
theorem bitPack_length {n : ℕ} (b : ℕ) (v : Fin n → ℕ) : (bitPack b v).length = n * b / 8 := List.length_ofFn
theorem bitPack_digit {n b m : ℕ} (hm : n * b = 8 * m) (v : Fin n → ℕ) (h : ∀ i, v i < 2 ^ b) (j : Fin n) :
    number (bitPack b v) / 2 ^ (b * j.val) % 2 ^ b = v j := by
  have e : bitPack b v = le (n * b / 8) (∑ i, v i * 2 ^ (b * i.val)) := rfl
  have hl := sum_lt (2 ^ b) v h
  have hp : (2 ^ b) ^ n = 256 ^ (n * b / 8) := by
    rw [← pow_mul, mul_comm b n, hm, Nat.mul_div_cancel_left _ (by norm_num), pow_mul]; norm_num
  rw [e, number_le]
  simp only [pow_mul]
  rw [← hp, Nat.mod_eq_of_lt hl]
  exact digit _ v h j

theorem keys : Keys := by
  rintro ⟨rho, A, t1⟩
  have hr : (fun i : Fin 32 => (Groups.Stock.Key.encode (rho, A, t1)).getD i 0) = rho := by
    funext i
    rw [Groups.Stock.Key.encode_form, List.getD_append _ _ _ _ (by rw [List.length_ofFn]; exact i.isLt), List.getD_eq_getElem _ _ (by rw [List.length_ofFn]; exact i.isLt),
      List.getElem_ofFn]
  have hd : (Groups.Stock.Key.encode (rho, A, t1)).drop 32 = bitPack 10 fun i => (t1 i).val := by
    rw [Groups.Stock.Key.encode_form]; exact List.drop_left' List.length_ofFn
  refine ⟨?_, hr, ?_⟩
  · rw [Groups.Stock.Key.encode_form, List.length_append, List.length_ofFn, bitPack_length]
  · rewrite [Roster.Stock.decode_form]
    dsimp only
    rw [hr, hd]
    refine Prod.ext rfl (Prod.ext rfl (funext fun i => Fin.ext ?_))
    exact bitPack_digit (b := 10) (m := 2560) (by norm_num) (fun i => (t1 i).val) (fun i => (t1 i).isLt) i
end Shared.Games.Roster.Core.Stock
