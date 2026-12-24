import Moulin.Proof.Signer.U.GSpec
import MoulinUnaided.Whole.Kit
/-! # Bounds on the sizes of a setup and of a kit
This module defines `Sized`, the bounds on sizes under which the claims of `MoulinUnaided.Statement.Whole` are stated.
It states no claim. -/
noncomputable section
namespace MoulinUnaided.Whole.Parts.Sizes
open Classical Finset Shared.Games Common MoulinUnaided.Box MoulinUnaided.Join
open MoulinUnaided.Engine.Shared (simulator)
open MoulinUnaided.Whole.Pairwise (prf)
open MoulinUnaided.Whole.Pairwise.KemCode (Site Val Ans marks)
open MoulinUnaided.Whole.Pairwise.OnHosts (Public Slot Drawn Up place)
open MoulinUnaided.Whole.Pairwise.OnHosts.KemCode (keyed toKem toTable toPair hosts)
open MoulinUnaided.Whole.DigestLayer.OnHosts (coded)
open MoulinUnaided.Whole.Relaxed (keeping)
open MoulinUnaided.Whole.SeedLayer (Taking pulled)
open MoulinUnaided.Whole.KeyStore (Store)
open MoulinUnaided.Whole.CrsLayer (swapping naming)
open Common (Layer Game Gains Nothing Sends)
open Common.Hop (raise)
open Common.ExpandA (narrow expandA)
open Moulin.Proof.Chain (toOne toKey toSis)
open Moulin.Proof.Box (Ora X)
open Moulin.Proof.FirmUp (Book)
export MoulinUnaided.Whole.Committees (Split Input through)
export MoulinUnaided.Whole.Setting (Kit own front middle forged)
variable {G : Setup} {α β : Type}

variable (s : Split G) (keep : Bool) (k : Kit G) (last : α → State G → Book → X Bool)

variable {s keep k last}

variable (s keep k last)

/-- `Sized G k` bounds the sizes of the setup `G` and of the kit `k` of fixed functions and sizes. It requires `G.R ≤
2^23`, `G.Rh ≤ 2^22`, `G.B ≤ 2^64`, `G.N ≤ 2^64`, `G.coins ≤ 2^30` and `k.nb ≤ 2^64`. It also requires `k.N.count`
plus the number of slots of `k.N` to be at most 2^64, and `k.c ≤ 26`. -/
def Sized (G : Setup) (k : Kit G) : Prop := G.R ≤ 2 ^ 23 ∧ G.Rh ≤ 2 ^ 22 ∧ G.B ≤ 2 ^ 64 ∧ G.N ≤ 2 ^ 64 ∧ G.coins ≤ 2 ^ 30 ∧
  k.nb ≤ 2 ^ 64 ∧ k.N.count + Fintype.card (Slot k.N) ≤ 2 ^ 64 ∧ k.c ≤ 26
end MoulinUnaided.Whole.Parts.Sizes
