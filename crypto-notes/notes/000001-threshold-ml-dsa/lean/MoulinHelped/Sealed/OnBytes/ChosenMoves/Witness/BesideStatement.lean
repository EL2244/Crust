import MoulinHelped.Sealed.OnBytes.ChosenMoves.Witness.StoresStatement
/-! # Helped Moulin: a run on bytes that moves a key to a committee with a corrupt member and a chosen key

The network of `Witness/StoresStatement` plays one member of the new committee, and sends fixed strings of bytes to the five other machines, and the two honest new parties pass the tag test before they store. All dealt values of the move are 0, so its coin is 0 and its tag test reads no block and no tag. The bytes of the new committee list a key for that member which no seed
gives, and under which all coins give one ciphertext with the coins as its secret. The witness is one path of the game and no strategy: its table gives each half of a pair key 0, so the run tests no pair key, and with random
oracles the corrupt member would not know the coins. Seeds and hedges are chosen, and the KEM hides nothing. Its tags and most of its hashes are 0, the streams of the resharing draw 0, and its set-up
meets `Fits` at no count that the bounds ask. -/
noncomputable section
namespace MoulinHelped.Sealed.OnBytes.ChosenMoves.Making
open Classical Finset Common Common.Threshold Shared.Games Moulin.Proof

/-- Each start names the bytes y for the new committee. The members of one committee store shares of a key, and after a resharing the honest members of the other store records with the same public key, within the
budget, the caps and the trust. Each honest machine takes five steps in the move (a step that drops would count), in no stated order to the stores. The claim reads no share and no word. -/
def Beside : Prop := ∃ (G : Setup) (T : Site) (K : MoulinHelped.Kem) (g : _) (f : _) (l : List (Party G × Bid)) (key : KeyInfo) (ρ no : ℕ) (rid : Dig) (y : Bytes) (j : Party G), G.Ok ∧ RealKem.Sized K ∧ K.fail = 0 ∧
  Even K ∧ T.Codes G ∧ ρ ≠ key.committee ∧ #(G.members key.committee) = 3 ∧ #(G.members ρ) = 3 ∧ j ∈ G.members ρ ∧ G.corrupt = {j} ∧ (∀ u, keyAt y j ≠ (K.gen u).1) ∧
  (∀ m, (wire K G).sealed y j (pad m) = (0, m)) ∧ (∀ x ∈ l, ∀ p t n s k old new, x.2 = .open p t n s k old new → new = y) ∧
  ∀ m, ∃ r ∈ (fixed (tableAt g f m) ((Model.static fun c => c.T - 1 : Model (onBytes K G)).play G.corrupt fun _ => sending K l)).support,
    let c := RealKem.plain (asRead r.2); let key' : KeyInfo := { key with runNo := no, committee := ρ }
    Budget c.log ∧ Capped c.log ∧ Stored c.log key ∧ Stored c.log key' ∧ Ran c.log (.reshare (G.members key.committee) key ρ) rid ∧ ¬ RealKem.Twice K (wire K G) (asRead r.2) ∧ ¬ Split r.2 ∧
    (∀ i ∈ G.members key.committee, ∃ x ∈ (c.state i).2.records, x.1 = key) ∧ (∀ i ∈ (G.members ρ).erase j, ∃ x ∈ (c.state i).2.records, x.1 = key') ∧
    no = code rid ∧ ∀ i ≠ j, ∀ k < 5, ∃ run x y l, .step i run x y l ∈ c.log.events ∧ y.mark = some (.reshare (G.members key.committee) key ρ, rid, k)
end MoulinHelped.Sealed.OnBytes.ChosenMoves.Making
