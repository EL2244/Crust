import MoulinMajority.Sealed.OnBytes.Moves.Statement
/-! # The sealed game on bytes with key generation and resharing: witnesses and controls

The premises can be met by two committees with room for a key and a move. The parts that the crate writes for each fit task are read as that task, and the bytes of a resharing give the order to start at each old party that
holds the sharing and at each new party. The machine then still tests the hashes of the committees. A first reply whose list does not hold the hash of the handed ciphertexts ends the run, and equal keys in the committees of a run refuse each start. -/
noncomputable section
namespace MoulinMajority.Sealed.OnBytes.Moves.Making
open Classical Finset Function Common Common.Threshold
open MoulinMajority.Sessions (types)
open Shared.Games Moulin.Proof
variable {G : Setup}

/-- The parts of a sealed task as committee.rs writes them, with the hashes of the committees, the name of the sharing and the hash of its key. -/
def written (cx : ℕ → Bytes) (name keyed : Bytes) : Task G → List Bytes
  | .keygen ρ => [text "moulin-m-1", [1], [0], cx ρ, counted (((G.members ρ).sort (· ≤ ·)).map G.point), [], text "sealed"]
  | .batch S key K => let head (kind : Fin 256) := [text "moulin-m-1", [kind], [.ofNat 256 K.attempts], cx key.committee, counted ((S.sort (· ≤ ·)).map G.point), name]
    if K.slots = 0 then head 2 ++ [keyed, text "sealed"] else head 4 ++ [[.ofNat 256 K.slots, .ofNat 256 K.signerCount], keyed, text "sealed"]
  | .reshare S key ρ => [text "moulin-m-1", [3], [0], cx key.committee, .ofNat 256 #S :: (S.sort (· ≤ ·)).flatMap fun j => [.ofNat 256 (G.point j), 0], name, cx ρ, keyed, text "sealed"]
/-- Two committees of 128 members, a KEM that never fails, room for a key, a move and 2^54 steps, seeds with different keys, and a fit resharing. -/
def Met : Prop := ∃ (G : Setup) (T : Site) (K : MoulinMajority.Kem), #(G.members 0) = 128 ∧ #(G.members 1) = 128 ∧ 0 < G.maxKeys ∧ 0 < G.maxReshares ∧ RealKem.Sized K ∧ Even K ∧
  K.fail = 0 ∧ T.Codes G ∧ Fits G (3 * (2 ^ 128 + 2 ^ 32 + 2 ^ 64) + 4 * 2 ^ 54 + G.n) (2 ^ 54 + G.n) ∧ (∃ x : Party G → Dig, Injective (RealKem.publicKeys K x)) ∧
  (Task.reshare (G := G) (G.members 0) ⟨0, 0, 0, 0, 0⟩ 1).Ok
/-- The parts of each fit task are read as that task. -/
def Reads : Prop := ∀ (G : Setup) (t : Task G) cx (name keyed : Bytes), G.Ok → t.Ok → name.length = 64 →
  shape (written cx name keyed t) t.committee (target t) = some (bare t, if t matches .keygen _ then [] else name)
/-- At each table, the bytes of a fit resharing give the order to start at an old party that holds the sharing, and at a new party that is given its public part. -/
def Opens : Prop := ∀ (G : Setup) (pk : Party G → Bytes) (cx : ℕ → Bytes) (o : (z : Octet G) → Octet.Ans G z) S key ρ (name keyed : Bytes) i l p period seed, G.Ok →
  let t := Task.reshare S key ρ; let parts := written cx name keyed t
  t.Ok → Injective pk → (∀ ρ, (cx ρ).length = 64) → (∀ j, cx (G.committee j) = cx ρ → G.committee j = ρ) → name.length = 64 → fixed o (keyHash key) = .pure keyed →
  (i ∈ S → l.lookup name = some key → fixed o (order pk cx i l (.open p (encode parts) period seed none)) = .pure (.start p t (period + 2 ^ 64 * 3, seed) parts)) ∧
  (i ∈ G.members ρ → fixed o (order pk cx i l (.open p (encode parts) period seed (some key))) = .pure (.start p t (period + 2 ^ 64 * 3 + 2 ^ 72, seed) parts))
/-- At each table, a first reply ends a key run in silence unless the list holds, at the place of the party, the first 64 bytes of XOF at the label private on the handed bytes. -/
def NeedsHash : Prop := ∀ (G : Setup) (T : Site) (K : MoulinMajority.Kem) (pk cx top) (o : (z : Octet G) → Octet.Ans G z) (a : Seat G) i spare hedge b nonces cts (list : Listing G) (own : Bytes),
  own.length < 2 ^ 64 → list i ≠ (fun k : Fin 64 => (o (.inr (.inl (xofIn "private" [own]))) : Stream) ⟨k, k.2.trans (by norm_num)⟩) →
  fixed o ((((a.greet i (wire G) nonces cts list own).via (Wish.real i spare hedge)).serve (RealKem.Purse.use K i) b).via (T.oracle pk cx top)) =
    .pure (some (.nothing, { a with proc.live := false }, none), b)
/-- If two members of the committees of a run have one key, the start is refused. -/
def NeedsKeys : Prop := ∀ (G : Setup) (pk : Party G → Bytes) i p parts s key joins ρ ρ', (∃ a ∈ G.members ρ ∪ G.members ρ', ∃ b ∈ G.members ρ ∪ G.members ρ', a ≠ b ∧ pk a = pk b) →
  startOn pk i p parts s key joins ρ ρ' = pure (.copy p p)
end MoulinMajority.Sealed.OnBytes.Moves.Making
