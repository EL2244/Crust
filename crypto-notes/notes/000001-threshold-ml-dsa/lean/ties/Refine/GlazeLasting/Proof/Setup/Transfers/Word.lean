import Refine.GlazeLasting.Proof.Setup.Transfers.Bits
/-! # The product with x in each byte of a word -/
noncomputable section
namespace Refine.GlazeLasting.Setup.Turns
open Finset

def spaced (a : Fin 256) : ℕ := ∑ b ∈ range 8, 2 ^ (8 * b) * (a.val / 2 ^ b % 2)
theorem spaced_bits : ∀ a : Fin 256, ∀ e < 64, bit (spaced a) e = (if e % 8 = 0 then bit a (e / 8) else 0) ∧
    bit (spaced a * 27 % 2 ^ 64) e = if e % 8 ∈ [0, 1, 3, 4] then bit a (e / 8) else 0 := by decide +kernel
theorem low_bits' : ∀ e < 64, bit 72340172838076673 e = (if e % 8 = 0 then 1 else 0) ∧ bit (127 * 72340172838076673) e = if e % 8 = 7 then 0 else 1 := by
  decide +kernel
theorem gather_bits : ∀ a b c d e f g h : ZMod 2, ∃ x : Fin 256, ∀ k < 8, bit x k = [a, b, c, d, e, f, g, h].getD k 0 := by decide +kernel
theorem tops (x : ℕ) : ∃ a : Fin 256, ∀ k < 8, bit a k = bit x (8 * k + 7) := by
  obtain ⟨a, h⟩ := gather_bits (bit x 7) (bit x 15) (bit x 23) (bit x 31) (bit x 39) (bit x 47) (bit x 55) (bit x 63)
  exact ⟨a, fun k hk => by rw [h k hk]; interval_cases k <;> rfl⟩
theorem times_word {s : Bits} {w x : ℕ} (h : ∀ e < 64, bit x e = s (64 * w + e)) {e : ℕ} (he : e < 64) :
    bit ((x &&& 127 * 72340172838076673) <<< 1 % 2 ^ 64 ^^^ (x >>> 7 &&& 72340172838076673) * 27 % 2 ^ 64) e = timesX s (64 * w + e) := by
  obtain ⟨a, ha⟩ := tops x
  have : x >>> 7 &&& 72340172838076673 = spaced a := eq_of_bits_below (k := 64) (Nat.and_le_right.trans_lt (by norm_num))
    (by revert a; exact fun a _ => (by decide +kernel : ∀ a, spaced a < 2 ^ 64) a) fun k hk => by
      rw [bit_and, bit_shr, (low_bits' k hk).1, (spaced_bits a k hk).1]
      split_ifs with c
      · rw [ha _ (by omega), mul_one]; congr 1; omega
      · simp
  rw [this, bit_xor, (spaced_bits a e he).2, bit_mod, if_pos he, bit_shl, ha _ (by omega), h _ (by omega), timesX,
    show (64 * w + e) % 8 = e % 8 by omega, show 8 * ((64 * w + e) / 8) + 7 = 64 * w + (8 * (e / 8) + 7) by omega]
  congr 1
  split_ifs with p q q
  · rw [bit_and, (low_bits' _ (by omega)).2, if_pos (by omega), mul_zero]
  · rw [bit_and, (low_bits' _ (by omega)).2, if_neg (by omega), mul_one, h _ (by omega)]; congr 1; omega
  · rfl
  · omega

end Refine.GlazeLasting.Setup.Turns
