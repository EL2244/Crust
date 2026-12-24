import NunatakCores.Plain.Wire.Proof.Top
import NunatakCores.Plain.Main
/-! # Cores with the hash left alone, on messages: the theorems -/
namespace NunatakCores.Plain.Wire.Main

theorem realizes : Realizes := Wire.realizes
theorem unforgeable : Unforgeable := Wire.unforgeable Plain.Main.unforgeable

end NunatakCores.Plain.Wire.Main
