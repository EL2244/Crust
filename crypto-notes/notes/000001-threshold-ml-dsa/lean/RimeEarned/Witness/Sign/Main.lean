import RimeEarned.Witness.Sign
/-! # Witness: an honest run with earned responses signs -/
namespace RimeEarned.Witness
theorem signs : Wit.Signs := Wit.signsHolds
theorem pinned : Wit.Pinned := Wit.pinned
end RimeEarned.Witness
