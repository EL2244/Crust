import MoulinMajority.Sealed.OnBytes.ChosenMoves.Statement
/-! # A run on bytes that makes a key and moves it

A network sends fixed strings of bytes to six honest machines at one table of H, Hash, XOF and PRF. Three of them end key generation with shares of one key, and then hand it to the other
three, which store records with the same public key. The claim reads no share and no word that a machine sends, and the set-up meets `Fits` at no count that the bounds ask. This holds whatever tag the spare table gives, so each tag that a machine tests lies on the bytes of its entry. The witness is one path of the
game. It has no corrupt machine, its tags and most of its hashes are 0, and the streams of the resharing draw 0. -/
noncomputable section
namespace MoulinMajority.Sealed.OnBytes.ChosenMoves.Making
open Classical Finset Common Common.Threshold Shared.Games Moulin.Proof
open MoulinMajority.Sessions (Mac)
open Moulin.Proof.Box (Ora)
variable {G : Setup} (K : MoulinMajority.Kem)

/-- The network sends the bids of the list in order. -/
def sending : List (Party G × Bid) → Prog (Threshold.Move (onBytes K G)) Threshold.Move.Reply Unit
  | [] => .ret ()
  | x :: l => .ask (.step x.1 0 (.inr x.2)) fun _ => sending l
/-- The tables g and f, and spare tables that give the tag m on each echo and 0 elsewhere. -/
def tableAt (g : (z : Ora) → z.Ans) (f : (x : Fun) → x.Ans) (m : Mac) : (z : Octet G) → Octet.Ans G z
  | .inl z => g z
  | .inr (.inl x) => f x
  | .inr (.inr (.inl (.keyed _ (.echo ..)))) => m
  | .inr (.inr (.inl x)) => cutSpot x 0
  | .inr (.inr (.inr x)) => cutMore x 0
/-- The members of one committee store shares of a key, and after a resharing those of another store records with the same public key. The budget and the caps hold, no machine makes one ciphertext with two
secrets, and none reads two values under one name. Each member of both committees takes five steps in the move (a step that drops would count), in no stated order to the stores. -/
def Stores : Prop := ∃ (G : Setup) (T : Site) (K : MoulinMajority.Kem) (g : _) (f : _) (l : List (Party G × Bid)) (key : KeyInfo) (ρ no : ℕ) (rid : Dig), G.Ok ∧ RealKem.Sized K ∧ K.fail = 0 ∧ Even K ∧ T.Codes G ∧
  ρ ≠ key.committee ∧ (G.members key.committee).Nonempty ∧ (G.members ρ).Nonempty ∧
  ∀ m, ∃ y ∈ (fixed (tableAt g f m) ((Model.static fun c => c.T - 1 : Model (onBytes K G)).play G.corrupt fun _ => sending K l)).support,
    let c := RealKem.plain (asRead y.2); let key' : KeyInfo := { key with runNo := no, committee := ρ }
    Budget c.log ∧ Capped c.log ∧ Stored c.log key ∧ Stored c.log key' ∧ Ran c.log (.reshare (G.members key.committee) key ρ) rid ∧ ¬ RealKem.Twice K (wire K G) (asRead y.2) ∧ ¬ Split y.2 ∧
    (∀ i ∈ G.members key.committee, ∃ r ∈ (c.state i).2.records, r.1 = key) ∧ (∀ i ∈ G.members ρ, ∃ r ∈ (c.state i).2.records, r.1 = key') ∧
    no = code rid ∧ ∀ i ∈ G.members key.committee ∪ G.members ρ, ∀ k < 5, ∃ run x y l, .step i run x y l ∈ c.log.events ∧ y.mark = some (.reshare (G.members key.committee) key ρ, rid, k)
end MoulinMajority.Sealed.OnBytes.ChosenMoves.Making
