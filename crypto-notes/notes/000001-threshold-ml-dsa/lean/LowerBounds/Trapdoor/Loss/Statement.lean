import LowerBounds.Trapdoor.Statement
/-! # Losing a factor does not spare the trapdoor

A reduction may guess, and win only with a share `ρ` of the attacker's success. This file bounds such extractors when
they hold no trapdoor: the state in which the extractor leaves its set-up can be drawn again from the view. That is so
when the game draws the set-up, or the set-up is a constant. No hiding is assumed.

The attacker signs and runs the inner prover, then plays the extractor `n` times on its own inner proof, and sends nothing
if a run returns signer `j`'s signature. An extractor that returns it with chance `p` then wins with chance at most
`p (1 - p)^n ≤ 1 / (n + 1)`, apart from forgeries. So the attacker must nearly always fall silent in the real game, and
`n` guesses must hold the signature. The count of `LowerBounds.Trapdoor.CountClaim` then holds with `log₂ n` bits less.

The premises name the programs to which they apply, so no class of efficient programs is needed. Some `draw` exists for
every extractor. The claim binds when `draw` is efficient, for then extraction is owed beside the probing attacker, which
costs `n` runs of `draw`, the outer prover and the extractor. `GivenClaim` names such a `draw` for a set-up that the game
hands over, which is efficient if the extractor's `init` is. What `LowerBounds.Trapdoor.Statement` leaves out is left out here too. -/
noncomputable section
namespace LowerBounds.Trapdoor
open Classical Function Common
variable {Γ : Scheme} {u : ℕ}

/-- The attacker that runs the decoder `d` on its own inner proof `n` times, and sends nothing if a run returns signer
`j`'s signature. Otherwise it is the honest attacker. -/
def Merge.probing (S : Merge Γ u) (j : Fin u) (d : S.Decoder) (n : ℕ) : S.Attacker := fun w => do
  match ← sample (S.trial w) with
  | some (σ, y) =>
    let g ← sample (each n fun _ => d w y)
    if ∃ i, g i = σ j then pure none else some <$> S.outer w.2 (pub w.1) y
  | none => pure none

namespace Extractor
variable {S : Merge Γ u} {j : Fin u} (E : Extractor S j)
/-- The extractor holds no trapdoor: `draw` gives its state from the view, with the right joint distribution. -/
def Open (draw : S.View → PMF E.St) : Prop := E.planted = E.view.bind fun w => (draw w).map fun st => (w, st)
/-- The decoder that draws a state from the view and then decodes as the extractor does. -/
def redraw (draw : S.View → PMF E.St) : S.Decoder := fun w y => (draw w).bind fun st => E.decode st w y
/-- The extractor is handed its set-up, drawn from `fixed` with no oracle call, and makes its state by `init`. This is an
equality of programs, so a constant set-up must be written as a draw from a point mass. A set-up that is read off an oracle,
which the extractor may program, lies outside. -/
def Given (fixed : (Fin u → Γ.PK) → PMF S.PP)
    (init : (Fin u → Γ.PK) → ((i : Fin u) → i ≠ j → Γ.SK) → S.PP → Asks Γ E.St) : Prop :=
  ∀ pks sks, E.start pks sks = do let pp ← sample (fixed pks); pure (pp, ← init pks sks pp)
/-- Running `init` again on the view, which holds `j`'s secret key. -/
def again (init : (Fin u → Γ.PK) → ((i : Fin u) → i ≠ j → Γ.SK) → S.PP → Asks Γ E.St) (w : S.View) : PMF E.St :=
  (distr ((init (pub w.1) (others w.1 j) w.2).serve (Γ.oracle (w.1 j).2) [])).map Prod.fst
end Extractor

/-- The premises: no trapdoor, completeness, extraction with a share `ρ` beside the probing attackers, and strong
unforgeability against the two forgers of `LowerBounds.Trapdoor.Statement`. -/
structure Lossy {S : Merge Γ u} (E : (j : Fin u) → Extractor S j) (draw : (j : Fin u) → S.View → PMF (E j).St)
    (n : ℕ) (ρ δ δ' φ : ℝ) : Prop where
  noTrapdoor : ∀ j, (E j).Open (draw j)
  complete : 1 - δ ≤ S.accept S.honest
  extracts : ∀ j, ρ * (S.accept (S.probing j ((E j).redraw (draw j)) n) - δ') ≤
    (E j).extract (S.probing j ((E j).redraw (draw j)) n)
  strong : ∀ j, Γ.suf Env.closed (E j).quiet ≤ φ ∧ Γ.suf Env.closed (E j).forger ≤ φ

/-- **Loss.** With no trapdoor, the inner proof carries `minBits (κ - log₂ n) β ζ` bits for each private signer. -/
def LossClaim : Prop :=
  ∀ (S : Merge Γ u) [Fintype S.Y] [Nonempty S.Y] (E : (j : Fin u) → Extractor S j)
    (draw : (j : Fin u) → S.View → PMF (E j).St) (n : ℕ) (ρ δ δ' φ κ β ζ : ℝ),
    Lossy E draw n ρ δ δ' φ → KeysSpread S κ β → 0 < ρ → 0 < n → Real.logb 2 n ≤ κ → 0 < ζ →
    δ + δ' + (1 / (n + 1) + 2 * φ) / ρ ≤ ζ → u * minBits (κ - Real.logb 2 n) β ζ ≤ Real.logb 2 (Fintype.card S.Y)

/-- **A set-up from the game, or a constant drawn from a point mass.** Such an extractor holds no trapdoor. -/
def GivenClaim : Prop :=
  ∀ (S : Merge Γ u) (j : Fin u) (E : Extractor S j) fixed init, E.Given fixed init → E.Open (E.again init)

/-- If all extractors are handed the same set-up, it hides the signer, and `LowerBounds.Trapdoor.HidesClaim` applies at distance zero. -/
def FixedClaim : Prop :=
  ∀ (S : Merge Γ u) (E : (j : Fin u) → Extractor S j) fixed
    (init : (j : Fin u) → (Fin u → Γ.PK) → ((i : Fin u) → i ≠ j → Γ.SK) → S.PP → Asks Γ (E j).St),
    (∀ j, (E j).Given fixed (init j)) → Hides E 0

/-- **At ML-DSA-65.** With a share of `2^-40`, `2^54` runs, errors `δ + δ'` of at most `2^-20` and forgers at `2^-60`, the
inner proof carries 25,531 bits for each private signer, of a signature's 26,472. -/
def Mldsa65LossClaim : Prop :=
  ∀ (H : Bytes → Out) (expandA : Rho → Mat) (full : Bool) (L : ℕ) (S : Merge (mldsa H expandA full L) u)
    [Fintype S.Y] [Nonempty S.Y] (E : (j : Fin u) → Extractor S j) (draw : (j : Fin u) → S.View → PMF (E j).St)
    (δ δ' : ℝ), L ≤ 1024 → Lossy E draw (2 ^ 54) (1 / 2 ^ 40) δ δ' (1 / 2 ^ 60) → δ + δ' ≤ 1 / 2 ^ 20 →
    25531 * u ≤ Real.logb 2 (Fintype.card S.Y)

end LowerBounds.Trapdoor
