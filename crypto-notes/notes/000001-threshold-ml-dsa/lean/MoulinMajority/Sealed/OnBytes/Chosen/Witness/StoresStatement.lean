import MoulinMajority.Sealed.OnBytes.Chosen.Game
/-! # A run on bytes that ends in stored shares

A network sends fixed strings of bytes to three honest machines at one table of H, Hash, XOF and PRF. Each machine ends key generation with a share of one key. This holds
whatever tag the spare table gives, so each tag that a machine tests lies on the bytes of its entry. The witness is one path of the game. It has no corrupt machine, and
its key, its hashes and its tags are 0. -/
noncomputable section
namespace MoulinMajority.Sealed.OnBytes.Chosen.Making
open Classical Finset Common Common.Threshold Shared.Games Moulin.Proof
open MoulinMajority.Sessions (Mac)
open Moulin.Proof.Box (Ora)
variable {G : Setup} (T : Site) (K : MoulinMajority.Kem)

/-- The network sends the bids of the list in order. -/
def sending : List (Party G × Bid) → Prog (Threshold.Move (onBytes T K G)) Threshold.Move.Reply Unit
  | [] => .ret ()
  | x :: l => .ask (.step x.1 0 (.inr x.2)) fun _ => sending l
/-- The tables g and f, and spare tables that give the tag m on each echo and 0 elsewhere. -/
def tableAt (g : (z : Ora) → z.Ans) (f : (x : Fun) → x.Ans) (m : Mac) : (z : Octet G) → Octet.Ans G z
  | .inl (.inl z) => g z
  | .inl (.inr (.inl x)) => f x
  | .inl (.inr (.inr (.keyed _ (.echo ..)))) => m
  | .inl (.inr (.inr x)) => x.cut 0
  | .inr x => x.cut 0
/-- Each machine stores a share of one key, within the budget and the caps, and no machine makes one ciphertext with two secrets. -/
def Stores : Prop := ∃ (G : Setup) (T : Site) (K : MoulinMajority.Kem) (g : _) (f : _) (l : List (Party G × Bid)) (key : KeyInfo), G.Ok ∧ RealKem.Sized K ∧ K.fail = 0 ∧
  G.members T.home = univ ∧ 0 < G.n ∧ ∀ m, ∃ y ∈ (fixed (tableAt g f m) ((Model.static fun c => c.T - 1 : Model (onBytes T K G)).play G.corrupt fun _ => sending T K l)).support,
    let c := RealKem.plain (asRead y.2)
    Budget c.log ∧ Capped c.log ∧ Stored c.log key ∧ ¬ RealKem.Twice K (T.wire K) (asRead y.2) ∧ ∀ i, ∃ r ∈ (c.state i).2.records, r.1 = key
end MoulinMajority.Sealed.OnBytes.Chosen.Making
