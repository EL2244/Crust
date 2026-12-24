import Graupel.Adaptive.Keygen.Proof.Committees.Join
/-! # Many committees on the lattice engine under adaptive corruption: the theorems -/
namespace Graupel.Adaptive.Keygen.Seats
theorem split : Committees.Splits := Committees.splits
theorem costs : Committees.Costs := Committees.costs
theorem unforgeable : Committees.Holds Net.plain := Committees.plain
theorem from_standard : Committees.FromStandard := Committees.fromStandard
theorem machines : Committees.Seats := Committees.seats
end Graupel.Adaptive.Keygen.Seats
