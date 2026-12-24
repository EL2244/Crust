import MoulinHelped.Sealed.OnBytes.Keys.Witness.StoresStatement
/-! # Helped Moulin: a changed list in the tag test stops the store

The control on the run of `Witness/StoresStatement`. After thirty replies each machine waits for the list that opens the value of the tag test. At the chosen table each tag of an echo, each hash and each sum of tags is 0
for all entries, so the network may change the entries of the other parties. The list of the run gives a stored share. A list that keeps the entry of the machine and lies on a line whose value at 0 is not 0 gives none.
At fixed tables, seeds and hedges no step draws, so each list of bids has one end (by reading). The claim says some end, and it does not state these zeros, so that the tag test is what refuses is a fact of the proof. It does not start from a false tag in a share: it changes the opened value alone. -/
noncomputable section
namespace MoulinHelped.Sealed.OnBytes.Keys.Making
open Classical Finset Common Common.Threshold MoulinMajority Shared.Games Moulin.Proof
variable {G : Setup}

/-- The reply among three parties with the entries u. Its two tags, its sum of tags and its three hashes are 0. -/
def tested (u : Party G → Vals) : Bytes := let c := (List.finRange G.n).flatMap fun j => MoulinHelped.pack [(false, 8), (true, 16)] (u j)
  le 4 c.length ++ c ++ .replicate 64 0 ++ .replicate 48 0 ++ .replicate 192 0
/-- The entries lie on a line whose value at 0 is not 0. -/
def Off (u : Party G → Vals) : Prop := ∃ c, (∀ j, cut (8, 16) (u j) = curve 1 c (G.point j)) ∧ wide (c 0) ≠ 0
def NeedsTest : Prop := ∃ (G : Setup) (T : Site) (K : MoulinHelped.Kem) (g : _) (f : _) (e : _) (l : List (Party G × Bid)) (v : Party G → Vals) (c : Config (onBytes T K G)),
  G.Ok ∧ G.n = 3 ∧ G.corrupt = ∅ ∧ c.log.events = [] ∧ ∀ m i, let o := tableAt g f e m
    let ends (u : Party G → Vals) := (fixed o ((sending T K (l ++ [(i, .feed 0 (.reply (tested u)))])).serve (Model.static fun c => c.T - 1 : Model (onBytes T K G)).answer c)).support
    (c.log.pub, c.state, c.shared) ∈ (fixed o (onBytes T K G).setup).support ∧ (∃ y ∈ ends v, (y.2.state i).1.2.named ≠ []) ∧
    (∀ u, u i = v i → Off u → ∃ y ∈ ends u, (y.2.state i).1.2.named = []) ∧ ∃ u, u i = v i ∧ Off u
end MoulinHelped.Sealed.OnBytes.Keys.Making
