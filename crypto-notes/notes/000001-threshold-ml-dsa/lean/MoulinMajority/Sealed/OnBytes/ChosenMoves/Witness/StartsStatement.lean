import MoulinMajority.Sealed.OnBytes.ChosenMoves.Witness
/-! # Starts on chosen keys: key generation, the side of a new party, and copied keys -/
noncomputable section
namespace MoulinMajority.Sealed.OnBytes.ChosenMoves.Making
open Classical Finset Function Common Common.Threshold Shared.Games Moulin.Proof

/-- At each table, the bytes of a key generation give the order to start at each member that takes the bytes of the committee. -/
def OpensMake : Prop := ∀ (G : Setup) (K : MoulinMajority.Kem) (pk : Party G → Bytes) (o : (z : Octet G) → Octet.Ans G z) ρ (y new : Bytes) i l p period seed, G.Ok → i ∈ G.members ρ →
  (Task.keygen ρ : Task G).Ok → Takes pk K i (.keygen ρ) (y, y) →
  let parts := written (G := G) (fun _ => List.ofFn (o (.inr (.inl (hashIn "cohort" [y]))) : Dig)) [] [] (.keygen ρ)
  Brief parts → Brief [encode parts] → Hop.eval o (order pk K i l (.open p (encode parts) period seed none y new)) = .start p (.keygen ρ) (period + 2 ^ 64 * 1, seed) parts (y, y)
/-- For a chosen KEM, among 128 members with 42 corrupt, each member takes bytes for a key generation that list for each corrupt member a key that no seed gives. -/
def MetMake : Prop := ∃ (G : Setup) (K : MoulinMajority.Kem) (x : Party G → Dig) (y : Bytes), G.Ok ∧ #(G.members 0) = 128 ∧ #(G.members 0 ∩ G.corrupt) = 42 ∧ (∀ u, K.key (K.gen u).1) ∧
  (∀ j ∈ G.members 0 ∩ G.corrupt, ∀ u, keyAt y j ≠ (K.gen u).1) ∧ ∀ i, Takes (RealKem.publicKeys K x) K i (.keygen 0) (y, y)
/-- A member refuses a partner's key that fails the test in key generation, and a new party refuses such a key of an old signer. A new party encapsulates to a corrupt old signer under the key that the old bytes list. -/
def TestsKeys : Prop := ∀ (G : Setup) (K : MoulinMajority.Kem) (pk : Party G → Bytes) (i j : Party G) ρ (old new : Bytes),
  (j ∈ (G.members ρ).erase i → ¬ K.key (keyAt old j) → ¬ Takes pk K i (.keygen ρ) (old, new)) ∧ ∀ S key, j ∉ G.members ρ →
    (i ∈ G.members ρ → j ∈ S → ¬ K.key (keyAt old j) → ¬ Takes pk K i (.reshare S key ρ) (old, new)) ∧
    (j ∈ G.corrupt → ∀ c, (wire K G).sealed (listing (.reshare S key ρ) (old, new) j) j c = RealKem.encaps K (keyAt old j) (head c))
/-- A start needs that the party takes the bytes, and a new party refuses a failing key of a new partner. -/
def StartTakes : Prop := ∀ (G : Setup) (K : MoulinMajority.Kem) (pk : Party G → Bytes),
  (∀ (o : (z : Octet G) → Octet.Ans G z) i p parts s key joins ρ ρ' about q t s' parts' about', Hop.eval o (startOn pk K i p parts s key joins ρ ρ' about) = .start q t s' parts' about' → Takes pk K i t about') ∧
  ∀ S key ρ (i j : Party G) (old new : Bytes), i ∈ G.members ρ → j ∈ (G.members ρ).erase i → ¬ K.key (keyAt new j) → ¬ Takes pk K i (.reshare S key ρ) (old, new)
/-- Two limits. A machine refuses key generation on the bytes of another committee, also if they list its key. No party takes a move on old bytes that list the key of an honest member of the new committee. -/
def Copies : Prop := ∀ (G : Setup) (K : MoulinMajority.Kem) (pk : Party G → Bytes),
  (∀ (o : (z : Octet G) → Octet.Ans G z) (c : Party G) ρ (y new : Bytes) l p task period seed, G.Ok → Set.InjOn pk {j | j ∉ G.corrupt} → Lists pk y ρ → G.committee c ≠ ρ →
    ((((decodeParts task).getD []).getD 1 []).headD 0).val = 1 → Hop.eval o (order pk K c l (.open p task period seed none y new)) = .copy p p) ∧
  ∀ S (key : KeyInfo) ρ (i a c : Party G) (old new : Bytes), key.committee ≠ ρ → a ∈ G.members key.committee → c ∈ G.members ρ \ G.corrupt → keyAt old a = pk c → ¬ Takes pk K i (.reshare S key ρ) (old, new)
/-- In the quantum bounds the term for collisions on 496 bits is at least 2^-103 at 2^128 classical calls. -/
def CollisionFloor : Prop := ∀ n d m c : ℕ, (1 : ℝ) / 2 ^ 103 ≤ ((Gains.quantum n d (2 ^ 128)).under (· + 3) m).collide 1 c (1 / 2 ^ 496)
end MoulinMajority.Sealed.OnBytes.ChosenMoves.Making
