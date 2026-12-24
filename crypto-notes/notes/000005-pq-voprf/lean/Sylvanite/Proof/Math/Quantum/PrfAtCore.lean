import Sylvanite.Proof.Math.Quantum.PrfAtSearch
import Sylvanite.Proof.Math.Quantum.SharpClaims
/-!
Abbreviations for the reductions through `Thin`: `Stops`, that `run` realizes the search on `B` that stops at one of
the first `m` queries or requests, and `four`, the value `okVal` of `W` in game R4.
-/
open ENNReal
set_option linter.unusedSectionVars false
namespace Sylvanite.Final
open Model Scheme Bridge Suite Suite.QPrf QPrf Sylvanite.Cost
open Quantum hiding hon
open Sylvanite.Comp hiding pure
set_option maxRecDepth 8000
variable {P : Params} {C : Consts P} {N : Proofs P C.hashes} {T : Setting C N} {M : Reg Bytes}
  {α : Type}

namespace Setting.PrfKit
variable (κ : T.PrfKit) (ρ E Y c pub)

/-- `run` is the search on `B` that stops at one of the first `m` queries or requests. -/
abbrev Stops (u : ℕ) (B : (T.qmodel M).Adv Srv (Srv.Ans ℕ) α) (two : Bool) (m : ℕ+) (run : Run C N) :
    Prop := (T.thin ρ E Y c pub).Realizes (fun L => search T (standIn κ.π) (κ.X (u + 1))
      (T.restFrom L B) two m) run

/-- The chance that in game R4 the key ids differ, the extractor succeeds and `W` holds. -/
noncomputable abbrev four (u : ℕ) (B : (T.qmodel M).Adv Srv (Srv.Ans ℕ) α) (W : α → Prop) : ℝ≥0∞ :=
  okVal T (standIn κ.π) (κ.X (u + 1)) (κ.points _) (T.restFrom [] B) W

end Setting.PrfKit
end Sylvanite.Final
