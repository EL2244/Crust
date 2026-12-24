import Graupel.Keygen.Links.Witness.CorruptClaims
/-! # Rounds 23 to 32 on real messages: the witnesses with corrupt parties, proved -/
namespace Graupel.Keygen.Links.Witness
theorem endsWithCorrupt : Control.EndsWithCorrupt := Corrupt.ends
theorem wonWithCorrupt : Control.WonWithCorrupt := Corrupt.won
end Graupel.Keygen.Links.Witness
