import Model.Problems
import Model.Lighter.Fun
namespace E2E.PF2
open Fields
/-- The six rows and five columns of a matrix, and six polynomials from flat values. -/
def cutA (A : Mat) : Mat := fun r c => if r < 6 ∧ c < 5 then A r c else 0
def vq (v : Nat → Fq) : Lighter.Vq := fun i => if i < 6 then polyQ v 0 i else 0
end E2E.PF2
