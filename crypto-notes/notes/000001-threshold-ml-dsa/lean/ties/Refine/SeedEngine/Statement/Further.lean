import Refine.SeedEngine.Statement.Gr
import Refine.SeedEngine.Statement.Images
import Refine.SeedEngine.Statement.Kernels
import Refine.SeedEngine.Statement.Lam
import Refine.SeedEngine.Statement.Large
import Refine.SeedEngine.Statement.LiftModel
import Refine.SeedEngine.Statement.Pieces
import Refine.SeedEngine.Statement.PrimeCalls
import Refine.SeedEngine.Statement.Short
import Refine.SeedEngine.Statement.WideRoots
/-! # The arithmetic of the further rings

The claims on the calls for values modulo 2^n, p = 1021 and the two primes of 49 bits. Batches are in Batch.lean. -/
namespace Refine.SeedEngine.Further

/-- Values modulo 2^n: the Galois ring of points, lifts, the check ring and the integer kernels of draws. -/
def Binary : Prop := Galois ∧ Images ∧ InG ∧ ScaledG ∧ Lifts ∧ LiftModel ∧ InLam ∧ Products ∧ Narrow ∧ WideSums
/-- Residues modulo p and their check field. -/
def Short : Prop := FieldP ∧ FaithfulP ∧ InS ∧ BytesS ∧ InP26
/-- Residues modulo P, their check field, and bits and trits. -/
def Prime : Prop := PrimeFields ∧ InP ∧ InSix ∧ DrawsP ∧ BytesP ∧ WideRoots ∧ BitsAndTritsP
/-- Residues modulo the large prime, and pieces for callers. -/
def Larger : Prop := Large.Fields ∧ Large.InP ∧ Large.InSix ∧ Large.Draws ∧ Large.OnBytes ∧ Large.AddsPads ∧ HandsPieces
/-- All four. -/
def Claim : Prop := Binary ∧ Short ∧ Prime ∧ Larger

end Refine.SeedEngine.Further
