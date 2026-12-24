import Sylvanite.Spec.Lemmas.Math.Nizk.TailAZkNull
/-! The prover of tail A with `z` and `δ` given: its rows, messages, leaves and view, and the good challenges. -/
open Polynomial Finset
namespace Sylvanite.Nizk.ZkA
open TailA
variable {F K St X : Type} [Field F] [Field K] [Algebra F K] [DecidableEq F] [DecidableEq K]
  [Inhabited X] {m k l η e nz : ℕ} (T : TailA F K St X m k l η e nz)

/-- `U₀` with `U₀[0] + U₁[1] = δ`. -/
noncomputable def gU₀ (δ : K) (c : Coins F K m k l η) : K[X] :=
  ofFn _ (Function.update c.u₀ 0 (δ - (U₁ c).coeff 1))

noncomputable def grows (W : Fin m → Fin k → F) (δ : K) (c : Coins F K m k l η) : Row m e → F[X]
  | .inl (.inl i) => rowW W c.ρ i
  | .inl (.inr t) => T.plane (U₁ c) t
  | .inr t => T.plane (gU₀ δ c) t

noncomputable def gtab (W : Fin m → Fin k → F) (δ : K) (c : Coins F K m k l η) : ℕ → K[X] :=
  tabW T.μ (rowW W c.ρ) (gU₀ δ c) (U₁ c)

/-- The prover's message with `z` and `δ` given. -/
noncomputable def gmsg (st : St) (z : Fin nz → F) (W : Fin m → Fin k → F) (δ : K)
    (c : Coins F K m k l η) (xs : List X) : Msg F K (k + l) η nz :=
  if xs.length = 1 then .c (degMsg (T.chalΓ xs) (grows T W δ c) c.M)
  else if xs.length = 2 then .z z
  else if xs.length < T.μ + 3 then
    .s (roundMsg T.μ (tabA T.μ (T.formA st (xs.getD 1 default) (T.chalγ xs))) (gtab T W δ c)
      (T.chalr xs))
  else .v (toFn _ (foldAll T.μ (T.chalr xs) (gtab T W δ c) 0))

noncomputable def gleaf (W : Fin m → Fin k → F) (δ : K) (c : Coins F K m k l η) (i : ℕ) :
    Leaf F (Row m e) η := leafAt (grows T W δ c) c.M (T.pt i)

noncomputable def gview (st : St) (z : Fin nz → F) (W : Fin m → Fin k → F) (δ : K) (xs : List X)
    (S : List ℕ) (c : Coins F K m k l η) : List (Msg F K (k + l) η nz) × List (Leaf F (Row m e) η) :=
  ((List.range xs.length).map fun i => gmsg T st z W δ c (xs.take (i + 1)), S.map (gleaf T W δ c))

/-- The challenges `r_j` avoid 0 and 1 and the rank is full. -/
def Good (st : St) (xs : List X) : Prop :=
  (∀ r ∈ T.chalr xs, r ≠ 0 ∧ r ≠ 1) ∧
    (mat T.μ (tabA T.μ (T.formA st (xs.getD 1 default) (T.chalγ xs))) (T.chalr xs)).det ≠ 0

end Sylvanite.Nizk.ZkA
