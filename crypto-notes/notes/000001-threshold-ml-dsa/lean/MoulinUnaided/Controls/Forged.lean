import MoulinUnaided.Proof.Controls.ForgedTop
/-! # Broken forms of unaided Moulin lose the game on forgery -/
namespace MoulinUnaided.Controls

theorem key_signs : Forged.KeySigns := Forged.keySigns
theorem varied_same : Forged.Same := Forged.same
theorem spent_needed : Forged.SpentNeeded := Forged.spentNeeded
theorem mask_needed : Forged.MaskNeeded := Forged.maskNeeded
theorem forged_often : Forged.Often := Forged.often

end MoulinUnaided.Controls
