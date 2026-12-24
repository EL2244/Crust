import Block.Plain.Quantum.Proof
/-! # The theorems on blocks on the lattice engine, against quantum adversaries -/
namespace Block.Plain.Quantum.Main
theorem played : Played := Quantum.played
theorem covers : Covers := Quantum.covers
theorem lifted : Lifted := liftedClaim
theorem solvers : Solvers := Quantum.solvers
theorem secure : Lines := lines
theorem priced : Priced := Quantum.priced
end Block.Plain.Quantum.Main
