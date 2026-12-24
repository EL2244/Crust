import GyreHelped.Proof.Blame.LazyFinal
/-! # Public blame, simulation: the engines between the game and the reduction

The game's parties run with `trueEngine`; the reduction's with `simEngine` over the wrapped game. Between them stand two
engines on the same parties. `oEngine` is the true one that also opens each row as the reduction does, when its last
honest message is sent, and accepts only an opened sum. `hEngine` draws the public values and the honest messages as the
reduction does, with rows of its own in place of the wrapped game's. -/
noncomputable section
namespace GyreHelped.Blame
open Classical Finset Function Common
open scoped BigOperators

variable {N r : ℕ}

/-- The opened rows of each attempt, with the sum that each opened. -/
abbrev Opened := ℕ × ℕ → Row → Option (Vec 6 Fq)

section Open
variable (Γ : Setting N) (s₁ : Vec 5 Fq)

/-- The true sum of a row whose hidden row is `X`: on the nonce row, `X + 8 c s₁`. -/
def truthOf (X : Vec 6 Fq) (row : Row) (c : Fin 256 → ℤ) : Vec 6 Fq := X + toRow (8 • scale (rowChal row c) s₁)

/-- What the last honest message of a row opens, as the reduction opens it: the digits in round 1; in round 2 the nonce,
the rounding and, if the view passes the public test, the mask. -/
def openRow (id : ℕ × ℕ) (d : Vec 6 Fq) (c : Fin 256 → ℤ) (X : Row → Vec 6 Fq) (o : Opened) : Row → Opened
  | .digits => update o id (update (o id) .digits (some (X .digits)))
  | .nonce => update o id fun
      | .digits => o id .digits
      | .nonce => some (truthOf s₁ (X .nonce) .nonce c)
      | .rounding => some (X .rounding)
      | .mask => if Passes d Γ.t c (Γ.view d c ((o id .digits).getD 0) (truthOf s₁ (X .nonce) .nonce c) (X .rounding))
          then some (X .mask) else none
  | _ => o

/-- Signer `j`'s message is the last honest one of the row: every other honest signer of the batch has sent it. -/
def IsLast (B : Batch N r) (t : Attempt N r) (j : Fin N) (row : Row) : Prop :=
  ∀ i ∈ B.S.erase j \ Γ.C, (t.sent i row).isSome
end Open

section Engines
variable {Q : Type} {R : Q → Type} (Γ : Setting N) (A : Mat) (sh : Fin N → Vec 5 Fq) (s₁ : Vec 5 Fq)

/-- **The true preprocessing with opened rows.** It sends the true messages, opens each row as the reduction does, and
accepts only an opened sum. -/
def oEngine : Engine Q R N r (Hidden × Opened) where
  load S sg co := pure (loadPub S sg co sh)
  prepare id B d sg co z := do
    let pX ← (trueEngine (Q := Q) (R := R) A sh).prepare id B d sg co z.1
    pure (pX.1, (pX.2, z.2))
  send id B t j row _ c z :=
    pure (message B t j row c, (z.1, if IsLast Γ B t j row then openRow Γ s₁ id t.d c (z.1 id) z.2 row else z.2))
  accepts id row M z := z.2 id row = some M

/-- **The reduction's preprocessing with rows of its own.** Public values are uniform as `simEngine` draws them, a
non-last honest message is uniform, and the last one makes the sums equal the opened row and each signer's expected tag. -/
def hEngine : Engine Q R N r (Hidden × Opened) where
  load S sg co := do
    let P := loadPub S sg co sh
    let δ ← sample (unif (Fin N → Vec 5 Fq))
    let g ← sample (unif (Fin N → Fin 256 → Tag r)); let g₀ ← sample (unif (Fin N → Fin 256 → Tag r))
    pure ⟨fun j => if j ∈ S \ Γ.C then δ j else P.delta j, fun i => if i ∈ S then g i else 0,
      fun j => if j ∈ S \ Γ.C then g₀ j else P.keyCorr0 j⟩
  prepare id B d sg co z := do
    let pX ← (trueEngine (Q := Q) (R := R) A sh).prepare id B d sg co z.1
    let P := attPub B sg co 0
    let Δ ← sample (unif (Row → Vec 6 Fq))
    let g ← sample (unif (Fin N → Row → Tag r)); let g₀ ← sample (unif (Fin N → Row → Tag r))
    pure (⟨Δ, fun i => if i ∈ B.S then g i else 0, fun j => if j ∈ B.S \ Γ.C then g₀ j else P.corr0 j⟩, (pX.2, z.2))
  send id B t j row _ c z := do
    let others := B.S.erase j
    let p ← if IsLast Γ B t j row then do
        let o := openRow Γ s₁ id t.d c (z.1 id) z.2 row
        let X := (o id row).getD 0
        let other (i : Fin N) : Msg N r := if i ∈ Γ.C then message B t i row c else (t.sent i row).getD 0
        pure ((X - t.pub.handed row - ∑ i ∈ others, (other i).1,
          fun v => sumTag B t v row c X - ∑ i ∈ others, (other i).2.1 v), (z.1, o))
      else do pure (← sample (unif (Vec 6 Fq × (Fin N → Tag r))), z)
    let tags : Fin N → Tag r := fun v => if v ∈ B.S then p.1.2 v else 0
    pure ((p.1.1, tags, shareTag B t j row c p.1.1 tags), p.2)
  accepts id row M z := z.2 id row = some M
end Engines


section Affine
variable {V : Type} [AddCommGroup V] [Module Fq V] [Fintype V] [Nonempty V]

/-- The values `(yⱼ)ⱼ` on `U` (zero off `U`), uniform among those with `∑_{j ∈ U} yⱼ = s`: a uniform `x` shifted on each
coordinate of `U` by the same `(s - ∑ x)/|U|`. -/
def affU (U : Finset (Fin N)) (s : V) : PMF (Fin N → V) :=
  (unif (Fin N → V)).map fun x j => if j ∈ U then x j + ((U.card : Fq)⁻¹ • (s - ∑ i ∈ U, x i)) else 0
end Affine

end GyreHelped.Blame
