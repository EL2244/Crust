import Flurry.Proof.Plan
import Common.MLDSA
import Common.OracleGames.Statement.Hide
import Common.Prog
import Common.Basic
import Common.Oracle
/-! # Pair keys as a game Hide: the host and the route of a relay

The host draws the keys of all pairs at its start. A point of its oracle is an input of G on a key, and it is hidden if
the key is that of the pair which the input names (for keep, the own key of the named party). In world true such a point reads
the function of that pair, and in world false G. The parties' calls of the functions of pairs are messages, which read
those functions in both worlds. -/
noncomputable section
open Common
namespace Flurry.PairHide
open Classical Finset Function
variable {G : Setting}

abbrev Keys (G : Setting) := Party G → Party G → PairKey
/-- The pair whose function a point on the key p reads in world true, if the point is hidden. -/
def hitAt (s : Keys G) (p : PairKey) : Paired G → Option (Party G × Party G)
  | .deal _ a b _ => if s (min a b) (max a b) = p then some (min a b, max a b) else none
  | .keep l .. => if s l l = p then some (l, l) else none
  | .mask _ _ lo hi => if s (min lo hi) (max lo hi) = p then some (min lo hi, max lo hi) else none
  | .tag _ a b _ => if s (min a b) (max a b) = p then some (min a b, max a b) else none
  | .key _ a b => if s (min a b) (max a b) = p then some (min a b, max a b) else none
/-- A message names the function of a pair and its input. A point is a key and an input. -/
abbrev Msg (G : Setting) := Party G × Party G × Paired G
abbrev Pt (G : Setting) := PairKey × Paired G
abbrev Msg.Reply : Msg G → Type := fun m => m.2.2.Ans
abbrev Pt.Ans : Pt G → Type := fun p => p.2.Ans
def host : Hide.Host (Msg.Reply (G := G)) (Pt.Ans (G := G)) (Own.Ans (G := G)) where
  σ := Keys G
  ν := Own.law
  start := sample (unif _)
  send m s := (·, s) <$> call (Own.hidden m.1 m.2.1 m.2.2)
  read b s p := if b then (hitAt s p.1 p.2).elim (call (Own.g (.pair p.1 p.2))) fun ij => call (Own.hidden ij.1 ij.2 p.2)
    else call (Own.g (.pair p.1 p.2))
  hit s p := pure (hitAt s p.1 p.2).isSome
abbrev HCall (G : Setting) := Hide.Call (Msg G) (Pt G)
abbrev HReply (G : Setting) := Hide.Call.Reply (Msg.Reply (G := G)) (Pt.Ans (G := G))
/-- The relay sends the parties' calls of the functions of pairs as messages and the calls of G on a key as asks. Other
calls are side calls. -/
def route : (z : Bytes ⊕ Own G) → Prog (HCall G ⊕ (Bytes ⊕ Own G)) (Two (HReply G) (Plain G)) (Plain G z)
  | .inl y => call (Sum.inr (Sum.inl y))
  | .inr (.g (.pair p x)) => call (Sum.inl (Hide.Call.ask (p, x)))
  | .inr (.hidden i j x) => call (Sum.inl (Hide.Call.send (i, j, x)))
  | .inr (.g x) => call (Sum.inr (Sum.inr (Own.g x)))
  | .inr (.pad st d) => call (Sum.inr (Sum.inr (Own.pad st d)))
def carried (A : Mat) : Code G (Mid G) (Two (HReply G) (Plain G)) := (hiddenKeys A).via route
end Flurry.PairHide
