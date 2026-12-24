import Refine.LargeEngine.Proof.CheckFields.Bit
import Refine.LargeEngine.Proof.CheckFields.Q
/-! # The check rings of bits and of residues -/
namespace Refine.LargeEngine

open Refine.SeedEngine (Words64)

theorem checkBit_laws (h : Words64) : CheckLaws checkBit .Bit readBit := @Proof.Fields.laws_Bit ⟨h⟩
theorem checkQ_laws (h : Words64) : CheckLaws checkQ .Q readQ := @Proof.Fields.laws_Q ⟨h⟩

end Refine.LargeEngine
