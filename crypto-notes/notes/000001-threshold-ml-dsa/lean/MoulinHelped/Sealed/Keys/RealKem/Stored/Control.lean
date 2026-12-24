import MoulinHelped.Sealed.Keys.RealKem.Stored.Statement
import MoulinHelped.Sealed.Keys.Stored.Control
/-! # Controls for stored shares of helped Moulin, with a KEM that all can run

The two networks of `Keys/Stored/Control` and `Keys/Stored/Pairs` run here under the stand-in for the KEM of `RealKem/Witness`. The first moves a key and adds a vector δ to the masked share that the old parties
open. The stored shares pass the test at δ = 0 and fail it at each other δ. The second changes handed ciphertexts, and the holders then store under two names.

Limits. Those of the two files and of `RealKem/Witness` hold. All parties are honest, the oracles are chosen, the coins are 0, and in the proof the key, the matrix and all pair keys are 0 whatever
decapsulation gives. The ciphertexts of the stand-in show their secrets, so it gives no security, and no control shows a loss under a broken KEM. No run has a copy, a corrupt party or a sharing that
is not full. Both networks meet the premises of the bounds. The first claim does not read the names, and the second does not read the test. -/
noncomputable section
namespace MoulinHelped.Sealed.Keys.RealKem
open MoulinMajority Classical Finset Common Common.Threshold Shared.Games Moulin Moulin.Proof

/-- The key moves from T = 2 f old parties, and the network meets the premises of the bounds with at most M moves of any kind. For each δ on the places of the tagged share, the run ends within the budget and the caps, and each member of either committee holds one share, under one key number. The shares
fail the test exactly if δ is not 0, and then the goal has a chance above 0. -/
def Bends : Prop := ∃ (K : MoulinHelped.Kem) (G : Setup) (W : Wire G) (dec : _) (o : (z : Oracle G) → Oracle.Ans G z) (N : ℕ) (S : Finset (Party G)) (i : Party G) (k k' : KeyInfo) (old : Party G → Vals) (u : Vals),
  Sized K ∧ K.fail = 0 ∧ G.Ok ∧ G.corrupt = ∅ ∧ W.Undoes dec ∧ (S ⊆ G.members 0 ∧ #S = G.threshold 0 ∧ #S = 2 * G.f 0) ∧
  (∃ M ≤ 2 ^ 64, Room G M ∧ ∀ δ c, Law.Calls c ((bending W dec N S δ i).via (carried (K := K))) M) ∧ G.f 0 + 1 < #(G.members 0) ∧ G.f 1 + 1 < #(G.members 1) ∧ k.committee = 0 ∧ k'.committee = 1 ∧ k'.keyNo = k.keyNo ∧
  NoCoins o ∧ ∀ δ, cut (5912, 2608) δ = δ → let p := (bending W dec N S δ i).via (carried (K := K))
    (δ ≠ 0 → 0 < reach K W (split true) fun _ => p) ∧ ∀ o', Akin o o' → NoCoins o' →
    ∃ y ∈ (fixed o' ((Model.static fun c => c.T - 1 : Model (real K W)).play G.corrupt fun _ => p)).support, let g := plain y.2
      Budget g.log ∧ Capped g.log ∧ (∀ x, x ∈ kept g ↔ x.1 ∈ G.members 0 ∧ x.2 = (k, old x.1) ∨ x.1 ∈ G.members 1 ∧ x.2 = (k', u + δ)) ∧
      (Caught (kept g) (fun ρ => o' (.inl (.inl (.a ρ)))) ↔ δ ≠ 0)
/-- The network meets the premises of the bounds with at most M moves of any kind (the c of this clause is a test on moves). The run ends within the budget and the caps, and each member holds a share. The event on names holds exactly if the network changed the ciphertext c for some member, and then the
goal has a chance above 0. -/
def Swaps : Prop := ∃ (K : MoulinHelped.Kem) (G : Setup) (W : Wire G) (dec : _) (o : (z : Oracle G) → Oracle.Ans G z) (N : ℕ) (k : KeyInfo) (c : Ct),
  Sized K ∧ K.fail = 0 ∧ G.Ok ∧ G.corrupt = ∅ ∧ W.Undoes dec ∧ 1 < #(G.members 0) ∧
  (∃ M ≤ 2 ^ 64, Room G M ∧ ∀ f c, Law.Calls c ((swapping W dec N f).via (carried (K := K))) M) ∧ NoCoins o ∧ ∀ f, let changed := ∃ i ∈ G.members 0, f i c ≠ c
    let p := (swapping W dec N f).via (carried (K := K))
    (changed → 0 < reach K W (split true) fun _ => p) ∧ ∀ o', Akin o o' → NoCoins o' →
    ∃ y ∈ (fixed o' ((Model.static fun c => c.T - 1 : Model (real K W)).play G.corrupt fun _ => p)).support, let g := plain y.2
      Budget g.log ∧ Capped g.log ∧ (∀ i ∈ G.members 0, ∃ v, (i, k, v) ∈ kept g) ∧ (Unpaired g ↔ changed)
end MoulinHelped.Sealed.Keys.RealKem
