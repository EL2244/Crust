import NistP.Models.Vartime.P384Ifma256
import NistP.Models.Vartime.Entries

/-! # P-384, IFMA-256 design, variable time: the stored tables of `G` -/
namespace NistP.Models.Vartime.P384Ifma256
open NistP.Word NistP.Models.P384Avx512f

asm_words mul2Words "tables/P384Ifma256.S" "mul2"
asm_words halfWords "tables/P384Ifma256.S" "half"

theorem mul2_check : areCombs params384 plain (params384.gx, params384.gy)
    ((List.range 2).map fun h => tableOf (mul2Teeth h 0).1 (mul2Teeth h 0).2) (wordTables mul2Words 2) = true := by
  decide +kernel

theorem half_check : areCombs params384 plain (params384.gx, params384.gy)
    ((List.range 2).map fun h => tableOf (byteTeeth h 0).1 (byteTeeth h 0).2) (wordTables halfWords 2) = true := by
  decide +kernel

/-- STATUS: The stored tables of `G` for `[a] G + [b] P` are right. -/
theorem mul2_tables : ∀ h < 2, Holds (mul2Teeth h 0) P384.G (entryAt (wordTables mul2Words 2) h) 1 := fun h hh i hi =>
  jac_one_aff.2 ⟨_, _, by
    have := holds_of_areCombs P384.G_isAff mul2_check h hh i
    interval_cases h <;> exact this hi, rfl, rfl⟩

/-- STATUS: The stored tables of `G` for scalars of half the length are right. -/
theorem half_tables : ∀ h < 2, Holds (byteTeeth h 0) P384.G (entryAt (wordTables halfWords 2) h) 1 := fun h hh i hi =>
  jac_one_aff.2 ⟨_, _, by
    have := holds_of_areCombs P384.G_isAff half_check h hh i
    interval_cases h <;> exact this hi, rfl, rfl⟩

end NistP.Models.Vartime.P384Ifma256
