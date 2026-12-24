import MoulinTables.Statement.Engine.Layered
import MoulinTables.Statement.Two.Engine.Layered
import MoulinCores.Proof.Join.Figures

/-! # The price of keys after a pass, in numbers -/
namespace MoulinTables
open MoulinCores (bits)

set_option exponentiation.threshold 600 in
theorem Layer.figure {N q m : ℕ} {δ : ℝ} (hN : N ≤ 25) (hδ : δ ≤ 1 / 2 ^ 260) (hq : q ≤ 2 ^ 128) (hm : m ≤ 2 ^ 128) :
    (q : ℝ) / (2 ^ 256 : ℕ) + q / (2 ^ 384 : ℕ) + (q + m) * m / (2 ^ 512 : ℕ) + (N + 1) * m * δ < bits 126 := by
  have a : (q : ℝ) ≤ 2 ^ 128 := by exact_mod_cast hq
  have b : (m : ℝ) ≤ 2 ^ 128 := by exact_mod_cast hm
  have c : (N : ℝ) ≤ 25 := by exact_mod_cast hN
  rw [MoulinCores.Join.bits_ofNat 126]
  simp only [Nat.cast_pow, Nat.cast_ofNat]
  calc _ ≤ (2 : ℝ) ^ 128 / 2 ^ 256 + 2 ^ 128 / 2 ^ 384 + (2 ^ 128 + 2 ^ 128) * 2 ^ 128 / 2 ^ 512 + (25 + 1) * 2 ^ 128 * (1 / 2 ^ 260) := by
        refine add_le_add (by gcongr) ((mul_le_mul_of_nonneg_left hδ (by positivity)).trans (by gcongr))
    _ < _ := by norm_num
theorem Run.layeredNumbers : Run.LayeredNumbers := fun _ _ _ _ _ L δ q m hN a b c hδ hq hm => by
  rw [Run.Frame.Layers.cost, a, b, c]; exact Layer.figure hN hδ hq hm
theorem Two.Run.layeredNumbers : Two.Run.LayeredNumbers := fun _ _ _ _ _ L δ q m hN a b c hδ hq hm => by
  rw [Two.Run.Frame.Layers.cost, a, b, c]; exact Layer.figure hN hδ hq hm

end MoulinTables
