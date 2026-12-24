import Aggregate.Inner.Statement.Opening
/-! # The opening of the inner proof for unregistered keys

This module defines the opening of the inner proof in the form for unregistered keys. It follows section 9 of specs/aggregate-inner-proof.md, with seven claims
on group 1 in place of nine, as section 5 of specs/unregistered-keys.md says. It reuses the base form's definitions of the ring switch, the sumcheck rounds, the levels and
the parameter type `Pins`. The condition `Pins.Ok` keeps the error charged for nine claims, which is the larger one.
The module also states round-by-round soundness of this opening and a control on honest data. -/
open Aggregate.Iop.Inner.Open

open Finset Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Prot
open scoped Classical

namespace Aggregate.Iop.Inner.Any.Open

open Aggregate.Iop.Inner.Open (Pins ext rounds switch boundaries Cantor)

variable {K E : Type} [Field K] [Algebra (ZMod 2) K] [Field E] [Algebra K E] [Fintype E]

/-- The opening of section 9 of specs/aggregate-inner-proof.md, for the committed tables `f₀` and `f₁`, one point claim
`c` on group 0 and seven claims `cs` on group 1. The verifier tests 64 sent values against the value of `c` and runs
the ring switch of group 0; it then batches the seven claims by powers of `u`, runs sumcheck rounds over the row,
column and bit coordinates of group 1, tests 64 more sent values and runs the ring switch of group 1. The levels
`P.levels` follow, on the results `R` and `G` of the two switches with the joining challenge `zj`. -/
noncomputable def opening (β : Module.Basis (Fin 64) (ZMod 2) K) (cm : ℕ → K) (P : Pins)
    (f₀ f₁ : Tab K) (c : PointClaim E) (cs : Fin 7 → Claim E) : Prot Unit :=
  send (Fin 64 → E) fun sl₀ => check (∑ b : Fin 64, eqv 6 c.pbit b * sl₀ b = c.val) <|
  switch β P.c₀ P.g₀.kappa P.ids₀ f₀ c.prow c.pcol sl₀ fun R u =>
  rounds 0 (6 + P.g₁.kappa + P.g₁.logMsg) (∑ t : Fin 7, u ^ (t : ℕ) * (cs t).val) 0 0 fun h pt _ =>
  let pc := drop 6 pt
  let pr := drop (6 + P.g₁.kappa) pt
  send (Fin 64 → E) fun sl₁ =>
  check (h = (∑ t : Fin 7, u ^ (t : ℕ) * eqPt P.g₁.logMsg (cs t).prow pr *
      Open.ext P.g₁.kappa (cs t).wcol pc * Open.ext 6 (cs t).wbit pt) * ∑ b : Fin 64, eqv 6 pt b * sl₁ b) <|
  switch β P.c₁ P.g₁.kappa P.ids₁ f₁ pr pc sl₁ fun G zj =>
  boundaries cm P.pow 0 P.levels R (some G) zj

/-- Round-by-round soundness of `opening`, for fields `K` and `E` of characteristic 2 with `E` finite and a basis `β` of
64 elements of `K` over `ZMod 2`. It assumes that `cm` satisfies `Cantor` and that the parameters `P` satisfy `P.Ok`
for the size of `E` and the error `κ`. Take any committed tables `f₀` and `f₁`, a claim `c` and seven claims `cs`.
Suppose that no candidate `a` in the list of `f₀` and candidate `b` in the list of `f₁` make `c` hold on `a` and all
seven claims hold on `b`. Then the opening is `Doomed` with error `κ` for each round, where every accepting end counts
as a success of the prover. -/
def OpenStmt : Prop :=
  ∀ (K E : Type) [Field K] [Algebra (ZMod 2) K] [Field E] [Algebra K E] [Fintype E] [CharP E 2]
    (β : Module.Basis (Fin 64) (ZMod 2) K) (cm : ℕ → K) (P : Pins) (κ : ℚ),
    Cantor cm → P.Ok (Fintype.card E) κ →
    ∀ (f₀ f₁ : Tab K) (c : PointClaim E) (cs : Fin 7 → Claim E),
      (∀ a ∈ listAt cm P.g₀ P.ids₀ f₀, ∀ b ∈ listAt cm P.g₁ P.ids₁ f₁,
        ¬ (c.Holds β P.g₀ a ∧ ∀ i, (cs i).Holds β P.g₁ b)) →
      Doomed (ENNReal.ofReal κ) (fun _ => True) (opening β cm P f₀ f₁ c cs)

/-- The control for `OpenStmt`: on honest commitments and true claims, `opening` is not `Doomed` at error `δ`, so some
prover passes each round with a chance above `δ`. It assumes `Cantor cm` and `P.Ok` for the size of `E` and some error
`κ`. The bound `δ` is at least 0, below 1 - 3/|E|, and below 2^-(`P.pow l`) for each `l` up to the number of levels.
The tables `a` and `b` satisfy `On` for the columns `P.ids₀` and `P.ids₁` of their groups, `a` is not zero, and `f₀`
and `f₁` commit to `a` and `b`. The claim `c` holds on `a`, and all seven claims `cs` hold on `b`. -/
def OpenLiveStmt : Prop :=
  ∀ (K E : Type) [Field K] [Algebra (ZMod 2) K] [Field E] [Algebra K E] [Fintype E] [CharP E 2]
    (β : Module.Basis (Fin 64) (ZMod 2) K) (cm : ℕ → K) (P : Pins) (κ δ : ℚ) (a : Tab K),
    Cantor cm → P.Ok (Fintype.card E) κ → 0 ≤ δ → δ < 1 - 3 / Fintype.card E →
    (∀ l ≤ P.levels.length, δ < 1 / 2 ^ P.pow l) → On P.g₀ P.ids₀ a → a ≠ 0 →
    ∀ (b f₀ f₁ : Tab K) (c : PointClaim E) (cs : Fin 7 → Claim E),
      On P.g₁ P.ids₁ b → Commits cm P.g₀ P.ids₀ a f₀ → Commits cm P.g₁ P.ids₁ b f₁ →
      c.Holds β P.g₀ a → (∀ i, (cs i).Holds β P.g₁ b) →
      ¬ Doomed (ENNReal.ofReal δ) (fun _ => True) (opening β cm P f₀ f₁ c cs)

end Aggregate.Iop.Inner.Any.Open
