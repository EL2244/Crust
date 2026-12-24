import MoulinHelped.Sealed.OnBytes.Keys.Game
import MoulinHelped.Sealed.OnBytes.Keys.Claims
/-! # Helped Moulin: a run on bytes that ends in stored shares

A network sends fixed strings of bytes to three honest machines at one table of H, Hash, XOF and PRF. Each machine passes the tag test and ends key generation at 2 of 3 with a share of one key. This holds
whatever tag the spare table gives, so each tag that a machine tests lies on the bytes of its entry. The other spare values are chosen, and answer only where no string of bytes names a point.
The witness is one path of the game. It has no corrupt machine, each machine is a dealer since N = 2 f + 1, and its key, its hashes and the tags of its echoes are 0. It reads no word that a machine sends,
so it does not test the sign of the late pad. Its set-up meets `Fits` at 2^128 calls and 2^59 - 3 steps, and the run takes at most 96 of them. No machine forks. Pair keys, ciphertexts and wide integers are 0 and pads do not depend on the key, which `Witness/ReadsStatement` reads on single steps. The control on the tag test is in `Witness/TestStatement`. -/
noncomputable section
namespace MoulinHelped.Sealed.OnBytes.Keys.Making
open Classical Finset Common Common.Threshold Shared.Games Moulin.Proof
open MoulinHelped.Sessions (Mac)
open Moulin.Proof.Box (Ora)
variable {G : Setup} (T : Site) (K : MoulinHelped.Kem)

/-- The network sends the bids of the list in order. -/
def sending : List (Party G × Bid) → Prog (Threshold.Move (onBytes T K G)) Threshold.Move.Reply Unit
  | [] => .ret ()
  | x :: l => .ask (.step x.1 0 (.inr x.2)) fun _ => sending l
/-- The tables g and f, and spare tables that give the tag m on each echo, the values e at the other points of OnBytes/Process and 0 at the further points. -/
def tableAt (g : (z : Ora) → z.Ans) (f : (x : Fun) → x.Ans) (e : (x : Point G) → x.Ans) (m : Mac) : (z : Octet G) → Octet.Ans G z
  | .inl (.inl z) => g z
  | .inl (.inr (.inl x)) => f x
  | .inl (.inr (.inr (.keyed _ (.echo ..)))) => m
  | .inl (.inr (.inr x)) => e x
  | .inr x => x.cut 0
/-- Each machine stores a share of one key, within the budget and the caps, and no machine makes one ciphertext with two secrets. -/
def Stores : Prop := ∃ (G : Setup) (T : Site) (K : MoulinHelped.Kem) (g : _) (f : _) (e : _) (l : List (Party G × Bid)) (key : KeyInfo), G.Ok ∧ RealKem.Sized K ∧ K.fail = 0 ∧
  G.members T.home = univ ∧ G.n = 3 ∧ G.threshold T.home = 2 ∧ Fits G (2 ^ 128 + 4 * (2 ^ 59 - 3)) ((2 ^ 59 - 3) + G.n) ∧ l.length ≤ 96 ∧
  ∀ m, ∃ y ∈ (fixed (tableAt g f e m) ((Model.static fun c => c.T - 1 : Model (onBytes T K G)).play G.corrupt fun _ => sending T K l)).support,
    let c := RealKem.plain (asRead y.2)
    Budget c.log ∧ Capped c.log ∧ Stored c.log key ∧ ¬ RealKem.Twice K T.wire (asRead y.2) ∧ ∀ i, ∃ r ∈ (c.state i).2.records, r.1 = key
end MoulinHelped.Sealed.OnBytes.Keys.Making
