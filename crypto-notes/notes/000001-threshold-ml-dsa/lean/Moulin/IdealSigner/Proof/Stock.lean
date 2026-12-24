import Moulin.IdealSigner.Statement.Stock
import Common.KeyOnly.Main
import Common.LowBits.Main
/-! # From key-only forgery and key recovery to the standard's game -/
namespace Moulin.IdealSigner
open Common LowBits
theorem toStock_holds : ToStock := fun C A pre S N L h h' => by
  have up (B) : World.rom.nma65 true B ≤ World.rom.euf65 false L (LowBits.reduce .rom pre S N (silent .rom B)) +
      (1 / 2 ^ 200 + cone N + N / 2 ^ 512) :=
    (Common.LowBits.Main.keyOnly .rom true Stock.key L B).trans_le ((Common.LowBits.Main.forStockKeys L h h').1 pre S N _).1
  have a := up ((forger C).run A)
  have b := up (KeyOnly.signWith .rom pre (2 ^ 17) ((finder C).run A))
  have c := KeyOnly.recovered_key_forges.1 Stock.key pre (2 ^ 17) ((finder C).run A) short_key
  have d := KeyOnly.stock_signer_answers.2 pre
  unfold toForgery toStock
  unfold World.nma65 at a b ⊢
  generalize (2 : ℝ) ^ 512 = u at *; generalize 1 / (2 : ℝ) ^ 171 = u' at *; generalize (2 ^ 17 : ℕ) = K at *
  linarith
end Moulin.IdealSigner
