import MoulinMajority.Sealed.OnBytes.Chosen.Statement
/-! # The sealed game on bytes with chosen keys: witnesses and controls

The premises can be met beside corrupt members, and a start is taken on keys that they chose, also where all coins give one ciphertext under such a key. A key that fails the test, two equal keys, a false
key of an honest member, a false hash of the committee and a false hash of the handed ciphertexts each end the run. `Witness/PartnerStatement` tests the steps toward a corrupt partner, and
`Witness/BesideStatement` has a run beside one. -/
noncomputable section
namespace MoulinMajority.Sealed.OnBytes.Chosen.Making
open Classical Finset Function Common Common.Threshold
open MoulinMajority.Sessions (types)
open Shared.Games Moulin.Proof

/-- Among 128 members with threshold 86 and 42 corrupt, the premises leave room for 2^23 keys and 2^54 steps, with a KEM that never fails and whose honest keys pass the test. For some seeds and bytes y of the committee,
each corrupt member has a listed key that no seed gives and under which all coins give one ciphertext with the coins as its secret, and each honest member is given the order to start key generation on y. No step runs. -/
def Met : Prop := ∃ (G : Setup) (T : Site) (K : MoulinMajority.Kem), G.n = 128 ∧ G.threshold T.home = 86 ∧ #(G.members T.home) = 128 ∧ #G.corrupt = 42 ∧ G.maxKeys = 2 ^ 23 ∧ RealKem.Sized K ∧ K.fail = 0 ∧ (∀ x, K.key (K.gen x).1) ∧
  Fits G (2 * (2 ^ 128 + 2 ^ 32 + 2 ^ 64) + 4 * 2 ^ 54) (2 ^ 54 + G.n) ∧ ∃ (x : Party G → Dig) (y : Bytes),
    (∀ j ∈ G.corrupt, (∀ u, keyAt y j ≠ (K.gen u).1) ∧ ∀ m, (T.wire (G := G) K).sealed y j (pad m) = (0, m)) ∧
    ∀ i ∉ G.corrupt, ∀ (cx : Dig) (o : (z : OnBytes.Octet G) → OnBytes.Octet.Ans G z), ∃ parts, parts.getD 3 [] = List.ofFn cx ∧
      fixed o (T.order (RealKem.publicKeys K x) K i [] (.open 0 (encode parts) 0 0 y)) = .pure (.start 0 (.keygen T.home) (2 ^ 64, 0) parts y) ∧
      (Task.keygen (G := G) T.home).Ok ∧ ({} : Desk G).holds (T.wire K) (.keygen T.home) parts = some (0, fun _ => none)
/-- A start of key generation is refused if a partner's key fails the test, if two members have one key, or if the key of an honest member is false. A party makes the first two tests, and the game makes the third. -/
def NeedsKeys : Prop := ∀ (G : Setup) (T : Site) (K : MoulinMajority.Kem) (pk : Party G → Bytes) i l p parts ρ name period seed y, let S := G.members T.home
  T.shape (G := G) parts = some (.keygen ρ, name) → ∀ task, decodeParts task = some parts →
  (∃ j ∈ S.erase i, ¬ K.key (keyAt y j)) ∨ (∃ j ∈ S, ∃ k ∈ S, j ≠ k ∧ keyAt y j = keyAt y k) ∨ (∃ j ∈ S \ G.corrupt, keyAt y j ≠ pk j) →
  T.order pk K i l (.open p task period seed y) = pure (.copy p p)
/-- At each table, a key generation does not start unless the task holds the hash of the bytes of the committee. -/
def NeedsCohort : Prop := ∀ (G : Setup) (T : Site) (K : MoulinMajority.Kem) pk (o : (z : Octet G) → Octet.Ans G z) (d : Desk G) i spare hedge b p ρ s parts (y : Bytes), y.length < 2 ^ 64 →
  parts.getD 3 [] ≠ List.ofFn (o (.inl (.inr (.inl (hashIn "cohort" [y])))) : Dig) →
  fixed o ((((d.step i (T.wire K) (.inr (.start p (.keygen ρ) s parts y))).via (Wish.real i spare hedge)).serve (RealKem.Purse.use K i) b).via (T.oracle pk)) = .pure (({}, d), b)
/-- At each table, a first reply ends a key generation in silence unless the list holds, at the place of the party, the first 64 bytes of XOF at the label private on the handed bytes. -/
def NeedsHash : Prop := ∀ (G : Setup) (T : Site) (K : MoulinMajority.Kem) pk (o : (z : Octet G) → Octet.Ans G z) (a : Seat G) i spare hedge b nonces cts (list : Listing G) (own : Bytes),
  own.length < 2 ^ 64 → list i ≠ (fun k : Fin 64 => (o (.inl (.inr (.inl (xofIn "private" [own])))) : Stream) ⟨k, k.2.trans (by norm_num)⟩) →
  fixed o ((((a.greet i (T.wire K) nonces cts list own).via (Wish.real i spare hedge)).serve (RealKem.Purse.use K i) b).via (T.oracle pk)) =
    .pure (some (.nothing, { a with proc.live := false }, none), b)
end MoulinMajority.Sealed.OnBytes.Chosen.Making
