import MoulinHelped.Sealed.OnBytes.ChosenMoves.Witness.StoresStatement
/-! # Helped Moulin: a changed list in the tag test of a move stops the store

The control on the run of `Witness/StoresStatement`. After the key generation and seven replies of the move, each new party waits for the list that opens the value of the tag test. At the chosen table each tag of an
echo, each hash and each sum of tags is 0 for all entries, so the network may change the entries of the other new parties. The list of the run gives a stored share of the moved key. A list that keeps the entry of the
party and lies on a line whose value at 0 is not 0 gives none. At fixed tables, seeds and hedges no step draws, so each list of bids has one end (by reading). The claim says some end, and it states neither these zeros nor that a resharing ran, so the move, and that the tag test is what refuses, are facts of the proof. It does not start from a false tag in a share or
from a false term of an old party: it changes the opened value alone. No machine is corrupt. -/
noncomputable section
namespace MoulinHelped.Sealed.OnBytes.ChosenMoves.Making
open Classical Finset Common Common.Threshold MoulinMajority Shared.Games Moulin.Proof
variable {G : Setup}

/-- The reply among three old and three new parties s, with the entries u. Its two tags, its sum of tags and its six hashes are 0. -/
def movedTest (s : Finset (Party G)) (u : Party G → Vals) : Bytes := let c := (s.sort (· ≤ ·)).flatMap fun j => MoulinHelped.pack [(false, 8), (true, 16)] (u j)
  le 4 c.length ++ c ++ .replicate 64 0 ++ .replicate 48 0 ++ .replicate 384 0
/-- The entries of the parties s lie on a line whose value at 0 is not 0. -/
def OffLine (s : Finset (Party G)) (u : Party G → Vals) : Prop := ∃ c, (∀ j ∈ s, cut (8, 16) (u j) = curve 1 c (G.point j)) ∧ wide (c 0) ≠ 0
def MoveNeedsTest : Prop := ∃ (G : Setup) (K : MoulinHelped.Kem) (g : _) (f : _) (l : List (Party G × Bid)) (v : Party G → Vals) (key : KeyInfo) (ρ no : ℕ) (c : Config (onBytes K G)),
  G.Ok ∧ G.n = 6 ∧ G.corrupt = ∅ ∧ c.log.events = [] ∧ ρ ≠ key.committee ∧ #(G.members ρ) = 3 ∧ ∀ m, ∀ i ∈ G.members ρ, let o := tableAt g f m
    let ends (u : Party G → Vals) := (fixed o ((sending K (l ++ [(i, .feed 1 (.reply (movedTest (G.members ρ) u)))])).serve
      (Model.static fun c => c.T - 1 : Model (onBytes K G)).answer c)).support
    (c.log.pub, c.state, c.shared) ∈ (fixed o (onBytes K G).setup).support ∧
    (∃ y ∈ ends v, Stored (RealKem.plain (asRead y.2)).log key ∧ ∃ r ∈ (y.2.state i).1.1.2.records, r.1 = { key with runNo := no, committee := ρ }) ∧
    (∀ u, u i = v i → OffLine (G.members ρ) u → ∃ y ∈ ends u, (y.2.state i).1.1.2.named = []) ∧ ∃ u, u i = v i ∧ OffLine (G.members ρ) u
end MoulinHelped.Sealed.OnBytes.ChosenMoves.Making
