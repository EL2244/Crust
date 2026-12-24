import Seed.Statement.Dealing
/-! # Extraction of vectors, and squares on extracted values

The keys phase extracts its values a and its sharings of zero from the counted dealers' dealings by Vandermonde sums,
and then opens A^2 + ζ for each extracted pair. These statements join Seed.Statement.Dealing's extraction and squares.
W is the set of corrupt members, fixed here. The dealings' public responses and capsules are outside. -/
noncomputable section
namespace Seed.Dealing
open Classical Finset Polynomial
variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

/-- Extraction of vectors. From one vector y_j in F^n of each counted dealer j in D, the vectors sum over j of j^i y_j for
i < |D| - f are uniform and independent, given the vectors of any f dealers, when the others are uniform. -/
def ExtractionVec : Prop := ∀ (f n : ℕ) (D corrupt : Finset F) (yc : F → Fin n → F), corrupt ⊆ D → #corrupt ≤ f →
  ∀ E : (Fin (#D - f) → Fin n → F) → Prop,
    share (fun y : D → Fin n → F =>
      E fun i => ∑ j : D, (j : F) ^ i.val • (if (j : F) ∈ corrupt then yc j else y j)) = share E

/-- The draws of the dealers of D: for each, a polynomial of degree at most f (its constant and further coefficients) and
a sharing of zero of degree at most 2f. A corrupt dealer's draws are not dealt, and their points at W are only coins. -/
abbrev SqDraws (F : Type) (f : ℕ) (D : Finset F) := D → (F × (Fin f → F)) × (Fin (2 * f) → F)
/-- How the corrupt dealers pick their polynomials: after they have seen their points of the honest ones. -/
abbrev Rushing (F : Type) [Field F] (D : Finset F) := (D → F → F × F) → F → F[X]

variable {f : ℕ} {D : Finset F} (corrupt W : Finset F)
/-- The points of each dealer's two polynomials at the members of W. -/
def seen (z : SqDraws F f D) : D → F → F × F := fun j w =>
  if w ∈ W then ((poly (z j).1.1 (z j).1.2).eval w, (poly 0 (z j).2).eval w) else 0
/-- The extracted sharings A_l of values and ζ_l of zero: Vandermonde sums of the dealers' polynomials. -/
def outA (Ac : Rushing F D) (z : SqDraws F f D) (l : Fin (#D - f)) : F[X] :=
  ∑ j : D, C ((j : F) ^ l.val) * if (j : F) ∈ corrupt then Ac (seen W z) j else poly (z j).1.1 (z j).1.2
def outZ (Zc : Rushing F D) (z : SqDraws F f D) (l : Fin (#D - f)) : F[X] :=
  ∑ j : D, C ((j : F) ^ l.val) * if (j : F) ∈ corrupt then Zc (seen W z) j else poly 0 (z j).2

/-- Extracted sharings are uniform given the points that W holds of every dealer: their joint distribution with these
points does not change when each A_l gains any polynomial of degree at most f that vanishes on W, and each ζ_l any
polynomial of degree at most 2f that vanishes at 0 and on W. For at most f members, none at 0, the first kind takes each
value at 0, so the extracted values are uniform. -/
def ExtractedUniform : Prop := ∀ (f : ℕ) (D corrupt W : Finset F) (Ac Zc : Rushing F D)
  (uA uZ : Fin (#D - f) → F[X]), corrupt ⊆ D → #corrupt ≤ f →
  (∀ l, (uA l).natDegree ≤ f ∧ ∀ w ∈ W, (uA l).eval w = 0) →
  (∀ l, (uZ l).natDegree ≤ 2 * f ∧ (uZ l).eval 0 = 0 ∧ ∀ w ∈ W, (uZ l).eval w = 0) →
  ∀ E : (D → F → F × F) → (Fin (#D - f) → F[X]) → (Fin (#D - f) → F[X]) → Prop,
    share (fun z : SqDraws F f D => E (seen W z) (outA corrupt W Ac z) (outZ corrupt W Zc z)) =
      share (fun z : SqDraws F f D => E (seen W z) (outA corrupt W Ac z + uA) (outZ corrupt W Zc z + uZ))

/-- Squares on extracted values. The corrupt dealers' sharings of values have degree at most f, which the dealing's check
gives. The event E reads the points that W holds, each opened A_l^2 + ζ_l, and all extracted sharings but A_i. It is as
likely beside A_i(0) = x as beside A_i(0) = -x. So each sign is uniform given the view and the other values, and the
signs are jointly uniform given the view. -/
def SquaresExtracted : Prop := ∀ (f : ℕ) (D corrupt W : Finset F) (Ac Zc : Rushing F D) (i : Fin (#D - f)) (x : F),
  corrupt ⊆ D → #corrupt ≤ f → #W ≤ f → 0 ∉ W → (∀ t j, (Ac t j).natDegree ≤ f) →
  ∀ E : (D → F → F × F) → (Fin (#D - f) → F[X]) → (Fin (#D - f) → F[X]) → Prop,
    let beside (y : F) (z : SqDraws F f D) : Prop :=
      E (seen W z) (outA corrupt W Ac z ^ 2 + outZ corrupt W Zc z) (Function.update (outA corrupt W Ac z) i 0) ∧
        (outA corrupt W Ac z i).eval 0 = y
    share (beside x) = share (beside (-x))

def VecClaim : Prop := ExtractionVec (F := F) ∧ ExtractedUniform (F := F) ∧ SquaresExtracted (F := F)
end Seed.Dealing
