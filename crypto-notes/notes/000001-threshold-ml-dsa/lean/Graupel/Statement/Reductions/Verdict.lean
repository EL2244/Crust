import Graupel.Statement.Reductions.Sums
/-! # Graupel's reductions: weights, added errors and the verdict

The file gives small parts of the games on sums: the weighted sum of coefficients that a list of resharing shows, the
table with added errors, and the test of a forgery at the end of a game. -/
noncomputable section
namespace Graupel.Proof.Up.Held
open Classical Finset Function Common
open Graupel (Key)
open Common (Game Layer Nothing)
open Graupel.Proof.Sign (Engine Public Top Caps Output)
open Graupel.NoiseDraw (bits)
variable {Q Y α : Type} {E : Engine} {S : Setup E}

/-- The sum of the coefficients of an element times the weights `ρ`. The claims on signing alone never evaluate it. -/
def weigh (S : Setup E) (ρ : Vec 60 ℤ) : S.R →ₗ[ZQ] ZQ := Fintype.linearCombination ZQ (fun i => (ρ i : ZQ)) ∘ₗ S.coef.toLinearMap
/-- The table with `e` added to the halves c0 of the rows under ok. The claims add 0 alone. -/
def added (T : Table E) (e : E.sub.R) : Table E := { T with sub := T.sub + e }

/-- A last step reads an output, the public key, the noted values μ and the oracles. Used in the proof alone. -/
abbrev Ends (E : Engine) (α : Type) := α → PK → List Bytes → Prog Sign.Top (Top.Ans E) Bool
/-- The output is a message with a signature that passes verification, with no limit on the hints, and its μ is not noted.
Used in the proof alone. -/
def forging : Ends E Output := fun o pk mus => o.elim (pure false) fun f => do
  let ok ← verify (hashing call) pk f.1 f.2; let mu ← digest (hashing call) pk f.1; pure (decide (ok ∧ mu ∉ mus))

end Graupel.Proof.Up.Held
