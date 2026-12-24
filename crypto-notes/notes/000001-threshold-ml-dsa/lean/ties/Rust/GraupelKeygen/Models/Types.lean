import Aeneas
/-! # Two types of graupel-fhe that only the calls of src/ext.rs read

A dealer is made from five vectors and fixed tables, so it is read as these vectors. The tables of the adjoint are
fixed, so they are read as the one value of Unit. -/
open Aeneas Aeneas.Std

namespace graupel_keygen
def graupel_fhe.dealer.Dealer : Type := Slice I64 × Slice I64 × Slice I64 × Slice I64 × Slice I64
def graupel_fhe.adjoint.Adjoint : Type := Unit
end graupel_keygen
