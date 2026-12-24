import MoulinMajority.Sealed.OnBytes.Keys.Relay
import MoulinMajority.Sealed.OnBytes.Tables.Plan
/-! # The plan of the step from bytes to the process with key generation -/
noncomputable section
namespace MoulinMajority.Sealed.OnBytes.Keys.Making
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority.Sessions hiding Use Oracle Form Link Cell Books Both move counts play Place Book cell answer front relay toGame startRuns failing forgery model setup plain Coins
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
open scoped ENNReal
variable {G : Setup} {α β : Type}

def Wide.law (G : Setup) : (z : Wide G) → PMF (Wide.Ans G z) := laws (Oracle.law G) (laws (laws Fun.law Point.law) More.law)
/-- Calls of the adversary on bytes, and calls of the process. -/
abbrev Mixed (G : Setup) := Octet G ⊕ Oracle G
abbrev Mixed.Ans (G : Setup) : Mixed G → Type := Two (Octet.Ans G) (Oracle.Ans G)
abbrev Mixeds (G : Setup) := Prog (Mixed G) (Mixed.Ans G)
variable (T : Site) (pk : Party G → Bytes) (cx : Bytes)
/-- Both kinds of calls in the game on bytes. -/
def onLeft : (z : Mixed G) → Octets G (Mixed.Ans G z) | .inl z => .ask z .ret | .inr z => T.oracle pk cx z
/-- Both kinds of calls under the relay. -/
def onRight : (z : Mixed G) → Wides G (Mixed.Ans G z) | .inl z => back T pk cx z | .inr z => .ask (.inl z) .ret
/-- The input of the hash of the committee. -/
abbrev Site.cohortIn : Fun := .hash (encode [label "cohort", T.bytes pk])
/-- A program that first reads the hash of the committee sees the same tables on both sides, but for spent streams. -/
def Swaps : Prop := ∀ (G : Setup) (T : Site) (pk : Party G → Bytes), G.Ok → (T.setting pk).Apart → ∀ P : Dig → Mixeds G Prop,
  lazy (Octet.law G) (.ask (.inl (.inr (.inl (T.cohortIn pk)))) fun c => (P c).via (onLeft T pk (List.ofFn c))) (fun _ => none) True ≤
    lazy (Wide.law G) (.ask (.inr (.inl (.inl (T.cohortIn pk)))) fun c => (P c).via (onRight T pk (List.ofFn c))) (fun _ => none) True + .ofReal (1 / 2 ^ 1900)
end MoulinMajority.Sealed.OnBytes.Keys.Making
