import Graupel.Adaptive.Keys.Proof.SignEnds
import Graupel.Adaptive.Keys.Proof.SignLate
import Graupel.Adaptive.Keys.Proof.SignLock
import Graupel.Moves.Proof.NumCosts
/-! # Across resharing under adaptive corruption: the hops give each claim -/
namespace Graupel.Reshare.Moves
open Common
open Graupel.Adaptive.After (Drift Right Chain Ends Hop12 Hop8 Hop9 Hop10)
attribute [local irreducible] Chain Adaptive.After.Rows Ends Hop12 Hop8 Hop9 Hop10 Right Bounded limit forge forgeBy Adaptive.After.Dealt.table
  Adaptive.After.Ideal.table
variable (h : Hops)
include h
theorem Hops.bounds {S : Source} {D : Drift S} {table Correct} (pos : ∀ rel B, 0 ≤ table rel B) (rows : Adaptive.After.Rows D table)
    (ends : Ends D) (right : ∀ E ε, Correct E ε → Right S E ε) : Bounds D table Correct :=
  have u := joined h S D table pos (Adaptive.After.chained Adaptive.After.hop12 Adaptive.After.hop8 Adaptive.After.hop9
    Adaptive.After.hop10 S D table rows ends)
  fun E L kem F A ε δ γ q M n z e ok => u E L kem F A ε δ γ q M n z e (right E ε ok)
open Adaptive.After in
theorem Hops.altered : Moves.Altered := by unfold Moves.Altered; exact h.bounds dealt_nonneg rows_dealt ends_dealt premises.1
open Adaptive.After in
theorem Hops.afterIdeal : Moves.AfterIdeal := by unfold Moves.AfterIdeal; exact h.bounds ideal_nonneg rows_drawn ends_drawn premises.2
theorem Hops.costs : Costs := costs_of h.fronted h.imitated h.paid
theorem Hops.fromStandard : FromStandard := Moves.fromStandard h.costs h.altered h.afterIdeal
theorem Hops.standardSolvers : StandardSolvers := Moves.standardSolvers h.costs
end Graupel.Reshare.Moves
