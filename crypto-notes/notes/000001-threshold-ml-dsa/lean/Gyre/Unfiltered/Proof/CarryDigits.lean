import Gyre.Unfiltered.Proof.Plan
open Common

noncomputable section
namespace Gyre.Unfiltered
open Classical Finset

namespace Carry

theorem sum_lt {B : ℕ} {v : ℕ → ℕ} (hv : ∀ i, v i < B) (m : ℕ) : ∑ i ∈ range m, B ^ i * v i < B ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, pow_succ]
    calc _ < B ^ m * (v m + 1) := by rw [mul_add, mul_one]; omega
      _ ≤ B ^ m * B := Nat.mul_le_mul_left _ (hv m)

theorem digit_sum {B : ℕ} {v : ℕ → ℕ} (hv : ∀ i, v i < B) {m j : ℕ} (hj : j < m) :
    (∑ i ∈ range m, B ^ i * v i) / B ^ j % B = v j := by
  have hB : 0 < B := lt_of_le_of_lt (Nat.zero_le _) (hv 0)
  induction j generalizing v m with
  | zero =>
    obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    have : ∑ i ∈ range (m + 1), B ^ i * v i = v 0 + B * ∑ i ∈ range m, B ^ i * v (i + 1) := by
      rw [sum_range_succ', mul_sum, add_comm]
      simp [pow_succ, mul_comm, mul_assoc]
    rw [this, pow_zero, Nat.div_one, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hv 0)]
  | succ j ih =>
    obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    have : ∑ i ∈ range (m + 1), B ^ i * v i = v 0 + B * ∑ i ∈ range m, B ^ i * v (i + 1) := by
      rw [sum_range_succ', mul_sum, add_comm]
      simp [pow_succ, mul_comm, mul_assoc]
    rw [this, pow_succ', ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ hB, Nat.div_eq_of_lt (hv 0), zero_add]
    exact ih (fun i => hv (i + 1)) (by omega)

theorem eq_of_digits {B m S S' : ℕ} (h : S < B ^ m) (h' : S' < B ^ m)
    (hd : ∀ j < m, S / B ^ j % B = S' / B ^ j % B) : S = S' := by
  induction m generalizing S S' with
  | zero => simp at h h'; omega
  | succ m ih =>
    rw [pow_succ'] at h h'
    have h0 := hd 0 (by omega)
    rw [pow_zero, Nat.div_one, Nat.div_one] at h0
    have h1 : S / B = S' / B := ih (Nat.div_lt_of_lt_mul h) (Nat.div_lt_of_lt_mul h') fun j hj => by
      have := hd (j + 1) (by omega)
      rwa [pow_succ', ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul] at this
    rw [← Nat.div_add_mod S B, ← Nat.div_add_mod S' B, h0, h1]

theorem nth_lt {n B : ℕ} (hB : 0 < B) {v : Fin n → ℕ} (hv : ∀ i, v i < B) (i : ℕ) : nth v i < B := by
  unfold nth
  split_ifs
  · exact hv _
  · exact hB

theorem nth_val {α : Type} [Zero α] {n : ℕ} (v : Fin n → α) (i : Fin n) : nth v i = v i := by
  simp [nth]

theorem bitPack_length {n : ℕ} (b : ℕ) (v : Fin n → ℕ) : (bitPack b v).length = n * b / 8 := by
  simp [bitPack]

theorem bitPack_sum {n : ℕ} (b : ℕ) (v : Fin n → ℕ) :
    ∑ i, v i * 2 ^ (b * i) = ∑ i ∈ range n, (2 ^ b) ^ i * nth v i := by
  rw [sum_range]
  exact sum_congr rfl fun i _ => by rw [nth_val, pow_mul, mul_comm]

theorem bitPack_inj {n b : ℕ} (hn : n * b / 8 * 8 = n * b) {v v' : Fin n → ℕ} (hv : ∀ i, v i < 2 ^ b)
    (hv' : ∀ i, v' i < 2 ^ b) (h : bitPack b v = bitPack b v') : v = v' := by
  have hB : 0 < 2 ^ b := by positivity
  have hp : (2 ^ b) ^ n = 256 ^ (n * b / 8) := by
    rw [← pow_mul, show (256 : ℕ) = 2 ^ 8 by norm_num, ← pow_mul, mul_comm 8, hn, mul_comm]
  have hs : ∑ i ∈ range n, (2 ^ b) ^ i * nth v i = ∑ i ∈ range n, (2 ^ b) ^ i * nth v' i := by
    refine eq_of_digits (B := 256) (hp ▸ sum_lt (nth_lt hB hv) n) (hp ▸ sum_lt (nth_lt hB hv') n) fun j hj => ?_
    have := congrFun (List.ofFn_injective h) ⟨j, hj⟩
    rw [← bitPack_sum, ← bitPack_sum]
    exact congrArg Fin.val this
  funext i
  rw [← nth_val v, ← nth_val v', ← digit_sum (nth_lt hB hv) i.2, ← digit_sum (nth_lt hB hv') i.2, hs]

end Carry

theorem encodings : Encodings := by
  refine ⟨fun w1 => ?_, fun w w' h => ?_, fun rho t => ?_⟩
  · rw [w1Encode_form, Carry.bitPack_length]
  · have := Carry.bitPack_inj (b := 4) (by norm_num) (fun i => ZMod.val_lt (w i)) (fun i => ZMod.val_lt (w' i)) ((w1Encode_form _).symm.trans (h.trans (w1Encode_form _)))
    exact funext fun i => ZMod.val_injective _ (congrFun this i)
  · rw [pkEncode_form, List.length_append, List.length_ofFn, Carry.bitPack_length]

end Gyre.Unfiltered
