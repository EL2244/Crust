import ExactSeeds.Statement.Values
/-! # What an attempt shows of its nonce

The *middle run* puts an independent uniform `w` in place of `A y`. There nothing that an attempt shows reads the key. Two
numbers, which depend on the matrix alone, measure how far a real run is from it. `wide` is for a view that is finer than all
that an attempt shows before its response. `kept` is for the view of an attempt that ends at its low part, taken together
with the three polynomials of the nonce that a later attempt uses again. Both are small in the mean over a uniform
matrix. For a fixed ExpandA, such as the one from SHAKE128, a small mean over seeds is a premise. It is no named problem, and
nobody can compute these numbers for a given seed. -/
noncomputable section
namespace ExactSeeds
open Classical Finset Common
open scoped BigOperators

/-- The summand of a gate that the adversary lacks: ten uniform bits at each place of the low part. -/
abbrev Gate := Vec 6 (Fin 1024)
/-- The high bits of a vector. -/
abbrev Tops := Vec 6 (ZMod 16)
def tops (w : Vec 6 Fq) : Tops := fun k => top (w k)
/-- The real draw of `(y, A y)`. -/
def realDraw (A : Mat) : PMF (Vec 5 ℤ × Vec 6 Fq) := (fun y => (y, A.app (modq y))) <$> nonce 5
/-- The middle draw of `(y, w)`, with `w` uniform and independent of `y`. -/
def middleDraw : PMF (Vec 5 ℤ × Vec 6 Fq) := do pure (← nonce 5, ← unif (Vec 6 Fq))

/-! ## The finer view -/

/-- The near values of the nonce, the high bits, `O = κ + m`, and the masks at some places. -/
abbrev Finer := Vec 5 (Option ℤ) × Tops × Vec 6 ℤ × Vec 6 (Option (Fin 1024))
/-- The finer view. A mask shows where the window `[O - 1023, O]` leaves the far values of its cell, or where `O` lies in
the set that `D` names for this place. The sets may depend on all high bits. They stand for the places in doubt. -/
def finer (D : Tops → Vec 6 (Finset ℤ)) (x : Vec 5 ℤ × Vec 6 Fq) (m : Gate) : Finer :=
  let O : Vec 6 ℤ := fun k => kappa (x.2 k) + (m k).val
  (fun i => if kindY (x.1 i) = .far then none else some (x.1 i), tops x.2, O,
    fun k => if ¬ (512 ≤ O k - 1023 ∧ O k ≤ G - 513) ∨ O k ∈ D (tops x.2) k then some (m k) else none)
def finerLaw (D : Tops → Vec 6 (Finset ℤ)) (draw : PMF (Vec 5 ℤ × Vec 6 Fq)) : PMF Finer := do
  pure (finer D (← draw) (← unif Gate))
/-- `ε_w` for gates with values in `[0, B]`: over all sets of at most `B` values, the largest distance between the finer views
of the real and the middle run, or the largest real chance that more than 200 masks show. The strong game needs this cap. -/
def wide (B : ℕ) (A : Mat) : ℝ :=
  ⨆ D : {D : Tops → Vec 6 (Finset ℤ) // ∀ a k, #(D a k) ≤ B},
    max (statDist (finerLaw D (realDraw A)) (finerLaw D middleDraw))
      ((finerLaw D (realDraw A)).toOuterMeasure {v | 200 < #{k | v.2.2.2 k ≠ none}}).toReal

/-! ## Kept polynomials -/

/-- The high bits, with the near values of `w`. -/
def lowView (w : Vec 6 Fq) : Vec 6 (ZMod 16 × Option Fq) :=
  fun k => (top (w k), if kindW (w k) = .far then none else some (w k))
/-- `ε_k`: the distance between the real and the middle run on the three kept polynomials of `y`, the high bits and the near
values of `w`. -/
def kept (A : Mat) : ℝ :=
  statDist ((fun x => (keptOf x.1, lowView x.2)) <$> realDraw A) ((fun x => (keptOf x.1, lowView x.2)) <$> middleDraw)

/-! ## The claims -/

/-- The middle run reads no key: the high bits with all leaks have one distribution, whatever shifts the high bits pick. -/
def MiddleLeaks : Prop := ∀ (eW : Tops → Vec 6 ℤ) (eY : Tops → Vec 5 ℤ),
  (fun x => (tops x.2, leakW x.2 (eW (tops x.2)), leakY x.1 (eY (tops x.2)))) <$> middleDraw =
    (fun x => (tops x.2, leakW x.2 0, leakY x.1 0)) <$> middleDraw
/-- For a uniform `w`, given its high bits and that all places pass, `u = κ + e` is uniform on the passing values, and the
part overflows with a chance that reads neither the shift nor the high bits. -/
def MiddleLow : Prop := ∀ (σ : Sorting 6) (a : Tops) (e : Vec 6 ℤ), (∀ k, |e k| ≤ 196) →
  (∀ u : Vec 6 ℤ, (∀ k, 197 ≤ u k ∧ u k ≤ G - 197) →
    #{w : Vec 6 Fq | tops w = a ∧ (∀ k, ¬ Refused (leakW w e k)) ∧ ∀ k, kappa (w k) + e k = u k} = 1) ∧
  (#{w : Vec 6 Fq | tops w = a ∧ (∀ k, ¬ Refused (leakW w e k)) ∧ σ.Over (near (leakW w e))} : ℝ) =
    523383 ^ 1536 * σ.rate (631 / 523383)
/-- The same for a part of the nonce: given that all places pass, it overflows with a chance that does not read the shift. -/
def MiddleNonce : Prop := ∀ (n : ℕ) (σ : Sorting n) (e : Vec n ℤ), (∀ i, |e i| ≤ 196) →
  ((nonce n).toOuterMeasure {y | (∀ i, ¬ Refused (leakY y e i)) ∧ σ.Over (near (leakY y e))}).toReal =
    (1048183 / 1048576) ^ (n * 256) * σ.rate (631 / 1048183)
/-- For gates that sum at most 13 numbers of ten bits, so for `f ≤ 12`, `ε_w` has mean at most `2^-220` over a uniform matrix. -/
def MeanWide : Prop := ∀ B ≤ 13 * 1023, 𝔼 A, wide B A ≤ 1 / 2 ^ 220
/-- `ε_k` has mean at most `2^-198` over a uniform matrix. -/
def MeanKept : Prop := 𝔼 A, kept A ≤ 1 / 2 ^ 198
end ExactSeeds
