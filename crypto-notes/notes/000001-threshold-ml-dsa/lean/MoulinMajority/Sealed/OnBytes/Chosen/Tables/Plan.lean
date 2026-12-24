import MoulinMajority.Sealed.OnBytes.Chosen.Relay
import MoulinMajority.Sealed.OnBytes.Tables.Plan
/-! # The plan of the step from bytes to the process with chosen keys -/
noncomputable section
namespace MoulinMajority.Sealed.OnBytes.Chosen.Making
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
variable (T : Site) (pk : Party G → Bytes)
/-- Both kinds of calls in the game on bytes. -/
def onLeft : (z : Mixed G) → Octets G (Mixed.Ans G z) | .inl z => .ask z .ret | .inr z => T.oracle pk z
/-- Both kinds of calls under the relay. -/
def onRight : (z : Mixed G) → Wides G (Mixed.Ans G z) | .inl z => back T pk z | .inr z => .ask (.inl z) .ret
/-- A program sees the same tables on both sides, but for spent streams. -/
def Swaps : Prop := ∀ (G : Setup) (T : Site) (pk : Party G → Bytes), G.Ok → (T.setting pk).Apart → ∀ P : Mixeds G Prop,
  lazy (Octet.law G) (P.via (onLeft T pk)) (fun _ => none) True ≤ lazy (Wide.law G) (P.via (onRight T pk)) (fun _ => none) True + .ofReal (1 / 2 ^ 1900)
end MoulinMajority.Sealed.OnBytes.Chosen.Making
