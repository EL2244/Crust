import MoulinMajority.Threshold.Statement
/-! # The scheme refuses no move, a key is born, and the game can be won

A bound on forgeries says little on a scheme that never makes a key. This file states that the resource of the scheme can reach each
state that the game of Model/Game can reach with replies that name no attempts to spend, that some course ends with a protected key, and that the win is within
reach at bad oracles. The oracles are fixed functions here, and a course is possible, with no bound on its chance. The
courses here use the matrix 0 and a constant hash. A course that ends in a signature is in Threshold/Signs. -/
open Common.Threshold
noncomputable section
namespace MoulinMajority.Threshold
open Classical Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora)
variable {G : Setup}

/-- A move other than a reply that names attempts to spend. -/
def Unnamed : Move G → Prop | .reply _ r _ | .online (.next _ r _) => r.request.1 = [] | _ => True
/-- The states that such moves reach in the game of Model/Game. -/
inductive Plays (o : (z : Ora) → z.Ans) : GameState G → Prop
  | init : Plays o .init
  | step {x z y z'} : Plays o z → Unnamed x → (y, z') ∈ (fixed o (core x z)).support → Plays o z'
/-- The states that moves reach in the common game. -/
inductive Reaches (o : (z : Ora) → z.Ans) : Config (scheme G) → Prop
  | first : Reaches o ⟨⟨(), G.corrupt.toList.map .corrupt⟩, fun _ => [], .init⟩
  | step {x c y c'} : Reaches o c → (y, c') ∈ (fixed o ((model G).answer x c)).support → Reaches o c'
/-- Each state of the first kind is the resource's state in one of the second kind, where each stored share lies on the
line of a protected key. -/
def Converse : Prop := ∀ (G : Setup) o (z : GameState G), G.Ok → Plays o z → ∃ c, Reaches o c ∧ c.shared = z ∧
  ∀ x ∈ z.2.stored, ∃ h, (model G).Protects c.log true h ∧ (model G).Line c.log true h (holding G x.2.1)
/-- Some course of the common game ends with a protected key. -/
def KeyIsBorn : Prop := ∃ (G : Setup) (o : _) (c : Config (scheme G)) (h : _), G.Ok ∧ Reaches o c ∧ (model G).Protects c.log true h
/-- At oracles that make ML-DSA worthless, some course with as many corrupt parties as the committee bears ends where a
forgery wins at level 4. -/
def Winnable : Prop := ∃ (G : Setup) (o : _) (c : Config (scheme G)) (f : Forgery (types G)), G.Ok ∧ Reaches o c ∧
  0 < G.f f.origin.com.label ∧ (f.origin.com.parties ∩ G.corrupt).card = G.f f.origin.com.label ∧
  fixed o ((model G).unapproved 4 f c) = .pure True
end MoulinMajority.Threshold
