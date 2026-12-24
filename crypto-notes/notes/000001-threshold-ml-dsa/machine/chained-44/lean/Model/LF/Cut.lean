import Model.Problems
import Model.Lighter.Fun
namespace E2E.PF2
open Fields
/-- The four rows and four columns of a matrix, and four polynomials from flat values. -/
def cutA (A : Mat) : Mat := fun r c => if r < 4 ∧ c < 4 then A r c else 0
def vq (v : Nat → Fq) : Lighter.Vq := fun i => if i < 4 then polyQ v 0 i else 0
end E2E.PF2
