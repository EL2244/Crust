import Block.Proof.Wide
import MoulinTracked.Signer.Witness.Controls
/-! # The kit for up to 128 signers meets the premises, and its game can be played -/
noncomputable section
namespace Block.Witness
open Common Moulin MoulinTracked.Signer

/-- All premises of `MoulinTracked.Signer.General` hold together at this kit: the test is fair, the dithers leave smooth widths, and the nonce has
its rejection theorem. -/
def WidePremised : Prop := @MoulinTracked.Signer.Witness.Premises wide18 0.0627 9409 1424 (305 / 2 ^ 54) (459 / 2 ^ 65) (119 / 2 ^ 187)
/-- A caller can draw and make a block, have a response released and win against the ideal signer, with a positive chance. -/
def WidePlays : Prop := @MoulinTracked.Signer.Witness.Plays wide18
/-- The dithers of this kit with the scales 5 and 20 and their lifts. -/
@[reducible] def narrow : Kit := { wide18 with size := .small }
/-- Control: these dithers are too narrow for the smaller scales. -/
def Narrow : Prop := ¬ @Dithered narrow

theorem wide_premised : WidePremised :=
  ⟨widths.var_pos, widths.split_pos, by norm_num, by positivity, by positivity, by positivity, testedWide, ditheredWide,
    @MoulinTracked.Signer.Witness.bounded_of wide18 _ _ 305 54 459 65 119 187 1424
      (by simp only [Nat.cast_ofNat]; convert MoulinTracked.rejection18.2.2.2.2.1.1 <;> rfl)⟩
theorem wide_plays : WidePlays := @MoulinTracked.Signer.Witness.plays wide18 (by unfold MoulinTracked.Signer.Witness.Plain; decide +kernel)
theorem narrow_fails : Narrow := by
  rintro ⟨f, hf, -, -, -, -, -, room⟩
  have low : (1050 : ℝ) ≤ f.2 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl <;> norm_num
  have sq : Moulin.Proof.Lines.Chain.Dither.squares (19, 754 * 2 ^ 41) ≤ 1600 ^ 2 * Moulin.P ^ 2 / 175 := by decide +kernel
  have w : IdealSigner.width (19, 754 * 2 ^ 41) ^ 2 ≤ 1600 ^ 2 := by
    rw [width_eq, @Moulin.Proof.Lines.Chain.Dither.width_sq (@old wide18 widths), div_le_iff₀ (by norm_num)]
    have : (Moulin.Proof.Lines.Chain.Dither.squares (19, 754 * 2 ^ 41) : ℝ) ≤ 1600 ^ 2 * (Moulin.P : ℝ) ^ 2 / 175 :=
      (Nat.cast_le.2 sq).trans (Nat.cast_div_le.trans (by push_cast; norm_num))
    have p : (0 : ℝ) ≤ (Moulin.P : ℝ) ^ 2 := sq_nonneg _
    nlinarith
  have g : (1300 : ℝ) ^ 2 ≤ (q * (49152 : ℕ) / Moulin.P * √((477308375200 : ℝ) / 165)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num), show ((Moulin.P : ℕ) : ℝ) = 16476570255361 by norm_num, show ((q : ℕ) : ℝ) = 8380417 by norm_num [q]]
    norm_num
  have room : (f.2 : ℝ) ^ 2 + (q * (49152 : ℕ) / Moulin.P * √((477308375200 : ℝ) / 165)) ^ 2 ≤ IdealSigner.width (19, 754 * 2 ^ 41) ^ 2 := room
  have l : (1050 : ℝ) ^ 2 ≤ f.2 ^ 2 := pow_le_pow_left₀ (by norm_num) low 2
  exact absurd ((add_le_add l g).trans (room.trans w)) (by norm_num)
end Block.Witness
