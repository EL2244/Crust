import Refine.MoulinMajorityFull.Proof.ClaimSpec
/-! # The game beside the code

beside stacks a relay, the layer of approvals and the game on bytes into one game on the moves of an attacker on code.
The game on bytes has layers of its own (MoulinMajority.Model.Bytes.Game): the wire and the vault over the parties' steps,
then the safe, which holds the secrets of links and answers the hash, G and the PRF, and then ML-KEM. tabOf reads the
tables from the code's. Proof.ClaimFedLazy shows that drawing its oracles as they are read gives the mean over tables
that are drawn whole. -/
open Moulin.Proof.Box MoulinMajority MoulinMajority.Approvals
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Function Shared.Games Common MeasureTheory
open Common (Layer Nothing Game)
open scoped ENNReal
variable {G : Setup} {Z α β γ : Type} {V : Z → Type}

/-- A relay with no oracles of its own. -/
structure PlainRelay (G : Setup) (α β : Type) where
  /-- The states of the relay. -/
  (σ : Type)
  /-- The first step, which gets the host keys and gives the attacker's input. -/
  (first : (Party G → Bytes) → Prog (Approvals.Call G ⊕ Empty) (Two (Reply (G := G)) Nothing) ((Party G → Bytes) × σ))
  /-- The answer to a move, by calls of the layer of approvals. -/
  (host : (x : Move G) → σ → Prog (Approvals.Call G ⊕ Empty) (Two (Reply (G := G)) Nothing) (x.Reply × σ))
  /-- The last step, which turns the attacker's output into the output below. -/
  (last : α → σ → Prog (Approvals.Call G ⊕ Empty) (Two (Reply (G := G)) Nothing) β)
/-- The same relay as a layer. -/
def PlainRelay.layer (L : PlainRelay G α β) : Relay G α β := ⟨L.σ, Empty, Nothing, fun e => e.elim, L.first, L.host, L.last⟩
/-- The relay L above the layer of approvals above the game on bytes. out is the layer's test on the output, and last is
the verdict. -/
def beside (k : Kit G) (L : PlainRelay G α β) (out : β → D G (Bool × Win)) (last : LayerOutput G β → State G → X Bool) :
    Game (Party G → Bytes) (Move.Reply (G := G)) α :=
  L.layer.comp ((approvalLayer k out).comp (onBytes k last))
/-- The tables of that game, read from the code's: H, ExpandA and the tie weights for the steps, and the hash, G and the
PRF for the safe. The other layers have no oracle. -/
def tabOf (k : Kit G) (L : PlainRelay G α β) (out : β → D G (Bool × Win)) (last : LayerOutput G β → State G → X Bool)
    (g : Tables) : (z : (beside k L out last).Z) → (beside k L out last).V z
  | .inl e => e.elim
  | .inr (.inl e) => e.elim
  | .inr (.inr (.inl (.inl e))) => e.elim
  | .inr (.inr (.inl (.inr (.inl e)))) => e.elim
  | .inr (.inr (.inl (.inr (.inr z)))) => g.ora z
  | .inr (.inr (.inr (.inl f))) => g.fn f
  | .inr (.inr (.inr (.inr e))) => e.elim

end Refine.MoulinMajorityFull
