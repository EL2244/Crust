import NunatakCores.Entries.Proof.Many
import NunatakCores.Main
/-! # Nunatak on cores with all honest entries: the theorems -/
namespace NunatakCores.Entries.Main

theorem hides : Hides := Entries.hides
theorem unforgeable : Unforgeable := Entries.unforgeable NunatakCores.Main.unforgeable
theorem inNumbers : InNumbers := Entries.inNumbers NunatakCores.Main.inNumbers

end NunatakCores.Entries.Main
