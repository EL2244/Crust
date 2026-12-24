import MoulinMajority.Sealed.OnBytes.Statement
import Common.Hops.Proof.Eval
/-! # The steps from the game on bytes to the process -/
noncomputable section
namespace MoulinMajority.Sealed.OnBytes
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority.Sessions hiding Use Oracle Form Link Cell Books Both move counts play Place Book cell answer front relay toGame startRuns failing forgery model setup plain
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
open scoped ENNReal
variable {G : Setup} {V α β : Type}

def Broad.law (G : Setup) : (z : Broad G) → PMF (Broad.Ans G z) := laws (Oracle.law G) (laws Fun.law Point.law)
/-- Calls of the adversary on bytes, and calls of the process. -/
abbrev Mixed (G : Setup) := Octet G ⊕ Oracle G
abbrev Mixed.Ans (G : Setup) : Mixed G → Type := Two (Octet.Ans G) (Oracle.Ans G)
variable (N : Setting G V)
/-- Both kinds of calls in the game on bytes. -/
def onLeft : (z : Mixed G) → Octets G (Mixed.Ans G z) | .inl z => .ask z .ret | .inr z => N.oracle z
/-- Both kinds of calls under the relay. -/
def onRight : (z : Mixed G) → Broads G (Mixed.Ans G z) | .inl z => back N z | .inr z => .ask (.inl z) .ret
/-- An input names one atom. -/
def OneToOne : Prop := ∀ (G : Setup) (V : Type) (N : Setting G V), G.Ok → N.Apart → ∀ (a a' : Atom G) f, a.input N = some f → a'.input N = some f → a = a'
/-- A program sees the same tables on both sides, but for spent streams. -/
def Swaps : Prop := ∀ (G : Setup) (V : Type) (N : Setting G V), G.Ok → N.Apart → ∀ P : Prog (Mixed G) (Mixed.Ans G) Prop,
  lazy (Octet.law G) (P.via (onLeft N)) (fun _ => none) True ≤ lazy (Broad.law G) (P.via (onRight N)) (fun _ => none) True + .ofReal (1 / 2 ^ 2000)
end MoulinMajority.Sealed.OnBytes
