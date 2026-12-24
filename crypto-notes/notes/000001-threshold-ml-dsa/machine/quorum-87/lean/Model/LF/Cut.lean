import Model.Problems
import Model.Lighter.Fun
namespace E2E.PF2
open Fields
/-- The eight rows and seven columns of a matrix, and eight polynomials from flat values. -/
def cutA (A : Mat) : Mat := fun r c => if r < 8 ∧ c < 7 then A r c else 0
def vq (v : Nat → Fq) : Lighter.Vq := fun i => if i < 8 then polyQ v 0 i else 0
end E2E.PF2
