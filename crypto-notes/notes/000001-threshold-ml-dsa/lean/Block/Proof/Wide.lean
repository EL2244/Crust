import Block.Statement.Wide
import Block.Proof.Wide.Gate
import MoulinTracked.Signer.Proof.Kits
/-! # The ideal signer at the kit for up to 128 signers -/
noncomputable section
namespace Block
open Common Moulin MoulinTracked.Signer

@[reducible] def widths : @Widths wide18 :=
  @Widths.mk wide18 (9716, 1050) (show (0 : ℝ) < 477308375200 by norm_num) (show (0 : ℝ) < 165 by norm_num)
theorem testedWide : @Tested wide18 0.0627 9409 := @tested_new wide18 widths _ _ fun s =>
  @Wide.tested (@old wide18 widths) _ rfl (funext fun i => by fin_cases i <;> rfl) rfl rfl rfl rfl rfl rfl rfl s
theorem ditheredWide : @Dithered wide18 := ⟨(9716, 1050), by simp,
  @leaves_of wide18 widths 477308375200 165 rfl rfl _ _ _ (by decide +kernel),
  @leaves_of wide18 widths 477308375200 165 rfl rfl _ _ _ (by decide +kernel)⟩
theorem wideSigner : WideSigner :=
  ⟨(@row_holds wide18 _ _ widths.var_pos widths.split_pos testedWide ditheredWide 305 54 459 65 119 187 1424 _ 1071 128 (70957 / 2 ^ 20)
      (by norm_num) le_rfl (by norm_num) _ (by norm_num) (by simp only [Nat.cast_ofNat]; convert MoulinTracked.rejection18.2.2.2.2.1.1 <;> rfl)
      (by decide +kernel)).1,
    (@row_holds wide18 _ _ widths.var_pos widths.split_pos testedWide ditheredWide 217 57 185 67 57 192 480 _ 1339 130 (305466 / 2 ^ 20)
      (by norm_num) (by norm_num) (by norm_num) _ (by norm_num) (by simp only [Nat.cast_ofNat]; convert MoulinTracked.rejection18.2.2.2.2.2.1 <;> rfl)
      (by decide +kernel)).1⟩
end Block
