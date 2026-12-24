import NunatakCores.Wire.All.Proof.Top
import NunatakCores.Main
/-! # Nunatak on cores on messages: the theorems -/
namespace NunatakCores.Wire.Main

theorem realizes : Realizes := Wire.realizes
theorem unforgeable : Unforgeable := Wire.unforgeable NunatakCores.Main.unforgeable
theorem inNumbers : InNumbers := Wire.inNumbers NunatakCores.Main.inNumbers
theorem hides : All.Hides := All.hides
theorem allUnforgeable : All.Unforgeable := All.unforgeable unforgeable
theorem allInNumbers : All.InNumbers := All.inNumbers inNumbers

end NunatakCores.Wire.Main
