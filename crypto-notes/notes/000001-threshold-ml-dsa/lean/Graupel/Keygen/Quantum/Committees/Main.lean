import Graupel.Keygen.Quantum.Proof.Committees.Top
import Graupel.Keygen.Quantum.Proof.Committees.Coded
import Graupel.Keygen.Quantum.Main
/-! # Graupel with no dealer and many committees, against quantum adversaries: top theorems -/
namespace Graupel.Keygen.Quantum.Committees.Main

theorem systems : All := allClaim
theorem seated : Seated := seatedClaim Quantum.Main.ties
theorem played : Played := Committees.played
theorem named : Named := Committees.named
theorem reaches : Reaches := sum_le
theorem caps : Caps := Committees.caps
theorem solvers : Solvers := Committees.solvers Early.Main.named Ideal.Main.named Ideal.Main.behind
theorem coded : Coded := Committees.coded
theorem secure : Secure := Committees.secure Quantum.Main.secure
theorem from_standard : FromStandard := fromStandard Quantum.Main.from_standard
end Graupel.Keygen.Quantum.Committees.Main
