import Proof.Sample.Spec
/-! # The samplers of ML-KEM and ML-DSA -/
namespace PQ.Sample

def kemSample (a64 : Bool) : Shape :=
  { a64, stride := 12, bits := 12, rule := .below 3329, entry := 2, block := 168, blocks := 5, spare := 64, over := 32, timed := true, known := true }

def dsaSample (a64 : Bool) : Shape :=
  { a64, stride := 24, bits := 23, rule := .below 8380417, entry := 4, block := 168, blocks := 5, spare := 64, over := 64, timed := true, known := true }

/-- A small number as a byte. -/
def byte (x : Int) : Nat := (x % 256).toNat

def dsaEta2 (a64 : Bool) : Shape :=
  { a64, stride := 4, bits := 4, rule := .table ((List.range 15).map fun (z : Nat) => some (byte (2 - z % 5))), entry := 1,
    block := 136, blocks := 0, spare := 64, over := 64, timed := true, known := false }

def dsaEta4 (a64 : Bool) : Shape :=
  { a64, stride := 4, bits := 4, rule := .table ((List.range 9).map fun (z : Nat) => some (byte (4 - z))), entry := 1,
    block := 136, blocks := 0, spare := 64, over := 64, timed := true, known := false }

end PQ.Sample
