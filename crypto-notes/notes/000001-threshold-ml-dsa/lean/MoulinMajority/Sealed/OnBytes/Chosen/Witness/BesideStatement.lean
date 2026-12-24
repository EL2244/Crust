import MoulinMajority.Sealed.OnBytes.Chosen.Witness.StoresStatement
/-! # A run on bytes that stores beside a corrupt member with a chosen key

The network of `Witness/StoresStatement` plays one member of three, and sends fixed strings of bytes to the two others. The bytes of the committee list a key for that member which no seed gives, and under
which all coins give one ciphertext with the coins as its secret. The witness is one path of the game and no strategy: its table gives each half of a pair key 0, so the run tests no pair key, and with random oracles
the corrupt member would not know the coins. Seeds and hedges are chosen, the KEM hides nothing, and its key, its hashes and its tags are 0. Its set-up meets `Fits` at no count that the bounds ask. -/
noncomputable section
namespace MoulinMajority.Sealed.OnBytes.Chosen.Making
open Classical Finset Common Common.Threshold Shared.Games Moulin.Proof

/-- Each start is on the bytes y, and each honest machine stores a share of one key, within the budget and the caps. -/
def Beside : Prop := ∃ (G : Setup) (T : Site) (K : MoulinMajority.Kem) (g : _) (f : _) (l : List (Party G × Bid)) (key : KeyInfo) (y : Bytes) (j : Party G), G.Ok ∧ RealKem.Sized K ∧ K.fail = 0 ∧
  G.members T.home = univ ∧ G.n = 3 ∧ G.corrupt = {j} ∧ (∀ u, keyAt y j ≠ (K.gen u).1) ∧ (∀ m, (T.wire (G := G) K).sealed y j (pad m) = (0, m)) ∧
  (∀ x ∈ l, ∀ p t n s z, x.2 = .open p t n s z → z = y) ∧
  ∀ m, ∃ r ∈ (fixed (tableAt g f m) ((Model.static fun c => c.T - 1 : Model (onBytes T K G)).play G.corrupt fun _ => sending T K l)).support,
    let c := RealKem.plain (asRead r.2)
    Budget c.log ∧ Capped c.log ∧ Stored c.log key ∧ ¬ RealKem.Twice K (T.wire K) (asRead r.2) ∧ ∀ i ≠ j, ∃ x ∈ (c.state i).2.records, x.1 = key
end MoulinMajority.Sealed.OnBytes.Chosen.Making
