import Fips204.Witness.Run.Set44
import Fips204.Witness.Run.Key65
import Fips204.Witness.Run.Sign65
import Fips204.Witness.Run.Hashed65
import Fips204.Witness.Run.Verify65
import Fips204.Witness.Run.Refuse65
import Fips204.Witness.Run.Key87
import Fips204.Witness.Run.Sign87
import Fips204.Witness.Run.Verify87
import Fips204.Witness.Positive
/-! # The witnesses hold -/
namespace Fips204.Witness

private theorem s44 : Stock ml44 := .inl rfl
private theorem s65 : Stock ml65 := .inr (.inl rfl)
private theorem s87 : Stock ml87 := .inr (.inr rfl)

theorem keyGens : KeyGens :=
  ⟨KeyCase.holds s44 key44_check, KeyCase.holds s65 key65_check, KeyCase.holds s87 key87_check⟩
theorem signs_published : Signs :=
  ⟨SignCase.holds s44 sign44_check, SignCase.holds s65 sign65_check, SignCase.holds s87 sign87_check,
    HashCase.holds s65 hashed65_check⟩
theorem accepts_published : Accepts :=
  ⟨verifies_spec s44 verify44_check, verifies_spec s65 verify65_check, verifies_spec s87 verify87_check⟩
theorem refuses : Refuses :=
  ⟨verifies_spec s65 refuse65_check, verifies_spec s65 short65_check, by rw [verify, if_pos (by rw [List.length_replicate]; omega)]⟩
theorem positiveChance : PositiveChance := positive

end Fips204.Witness
