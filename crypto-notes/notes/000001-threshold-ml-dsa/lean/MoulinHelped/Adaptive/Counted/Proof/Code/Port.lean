-- Counterpart under static corruption: `MoulinHelped.Counted.Proof.Programs.Port`.
import MoulinHelped.Adaptive.Counted.Proof.Code.Rep
open Cost MoulinMajority.IdealSigner
noncomputable section
namespace MoulinHelped.Adaptive.Code
attribute [local instance] Bad.none
open Classical Finset Shared.Games Moulin.Proof MoulinHelped Cost.Val Common
open Cost.Data (code)
open Moulin.Proof.Box (Ora Output)
variable {G : Setup} {α γ Q : Type} {R : Q → Type} (β : ℕ)

variable (φ : Fees)

def draft : _root_.Cost.Rep (Task G) := fun t w => sized (β + 2 ^ 17) t w ∧ (t.Ok → task t w)
def started (j : Party G) (t : Task G) : _root_.Cost.Rep (Response G) := fun x w => said x w ∧ ∀ b, x = .sent b → t.Ok ∧ j ∈ seats t
def waved (ts : List ℕ) : _root_.Cost.Rep (Response G) := fun x w => said x w ∧ ∀ b, x = .sent b → ts.length ≤ 32 ∧ ∀ τ ∈ ts, τ < 32
def looked : _root_.Cost.Rep (List Step × List (Party G × KeyInfo)) := fun x w => ∃ a b c d e, w = tuple [a, b, c, d, e] ∧ cnt x.1.length a ∧
  (∀ i : ℕ, ∀ s ∈ x.1[i]?, step s (b.get (code i).path)) ∧ cnt x.2.length c ∧ maybe (_root_.Cost.both (cnt (α := Party G)) record) x.2.head? d ∧
  ∀ i : ℕ, ∀ y ∈ x.2.reverse[i]?, _root_.Cost.both (cnt (α := Party G)) (fun r u => record r u.fst) y (e.get (code i).path).snd
def afterCall : _root_.Cost.Rep (OnlineMove G) := fun x w => match x with
  | .ora z => oraCall β z w | .look => w = tuple [num 5]
  | .next c r p => ∃ a b d, w = tuple [num 6, a, b, d] ∧ cnt c a ∧ common β r b ∧ priv p d
  | .sign c ts m => ∃ a b d, w = tuple [num 7, a, b, d] ∧ cnt c a ∧ fits (16 * β) (many (sized 9) β) ts b ∧ sized β m d
  | .fastSign c ts m x => ∃ a b d e, w = tuple [num 28, a, b, d, e] ∧ cnt c a ∧ fits (16 * β) (many (sized 9) β) ts b ∧ sized β m d ∧ vals x e
  | .fastNext c r x => ∃ a b e, w = tuple [num 29, a, b, e] ∧ cnt c a ∧ common β r b ∧ vals x e
  | .peek c r => ∃ a b, w = tuple [num 30, a, b] ∧ cnt c a ∧ common β r b
def afterReply : (x : OnlineMove G) → _root_.Cost.Rep x.Reply
  | .ora z => oraReply z | .look => fun y => looked y.2 | .next .. => said | .sign _ ts _ => waved ts
  | .fastSign _ ts .. => waved ts | .fastNext .. => said | .peek .. => step
def moveCall : _root_.Cost.Rep (Move G) := fun x w => match x with
  | .start j t => ∃ a, w = tuple [num 1, code j, a] ∧ draft β t a
  | .reply c r p => ∃ a b d, w = tuple [num 2, a, b, d] ∧ cnt c a ∧ common β r b ∧ privE p d
  | .abort c => w.fst = num 3 ∧ cnt c w.snd | .look => w = tuple [num 4] | .online y => afterCall β y w
def moveReply : (x : Move G) → _root_.Cost.Rep x.Reply
  | .start j t => started j t | .reply .. => said | .abort _ => said | .look => fun y => cnt y.2 | .online y => afterReply y
def moveFee : Move G → ℕ | .online (.ora _) | .look | .online .look => φ.ora | _ => φ.move
def movePort : Port (Move G) Move.Reply := port (moveCall β) moveReply Move.isOra (moveFee φ)
end MoulinHelped.Adaptive.Code
