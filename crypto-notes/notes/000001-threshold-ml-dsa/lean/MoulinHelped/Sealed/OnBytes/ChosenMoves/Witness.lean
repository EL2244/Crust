import MoulinHelped.Sealed.OnBytes.ChosenMoves.Statement
/-! # Helped Moulin, the sealed game on bytes with chosen keys and resharing: witnesses and controls

The premises can be met by three committees with corrupt members, and each honest party of a resharing takes bytes with keys that corrupt members chose. The parts that the crate writes for each fit task are read as that
task, and the bytes of a resharing give the order to start. A false hash of a committee, a key in both committees, a false key of an honest member, a key of a new member that fails the test at an old party and a false hash of the handed ciphertexts each end the run.
`Witness/StartsStatement` has key generation and the side of a new party. -/
noncomputable section
namespace MoulinHelped.Sealed.OnBytes.ChosenMoves.Making
open Classical Finset Function Common Common.Threshold
open MoulinHelped.Sessions (types)
open Shared.Games Moulin.Proof
variable {G : Setup}

/-- The parts of a sealed task as committee.rs writes them, with the hashes of the committees, the name of the sharing and the hash of its key. -/
def written (cx : ℕ → Bytes) (name keyed : Bytes) : Task G → List Bytes
  | .keygen ρ => [text "moulin-h-1", [1], [0], cx ρ, counted (((G.members ρ).sort (· ≤ ·)).map G.point), [], text "sealed"]
  | .batch S key K => let head (kind : Fin 256) := [text "moulin-h-1", [kind], [.ofNat 256 K.attempts], cx key.committee, counted ((S.sort (· ≤ ·)).map G.point), name,
      counted (K.signers.sort (· ≤ ·))]
    if K.slots = 0 then head 2 ++ [keyed, text "sealed"] else head 4 ++ [[.ofNat 256 K.slots, .ofNat 256 K.holderCount], keyed, text "sealed"]
  | .reshare S key ρ => [text "moulin-h-1", [3], [0], cx key.committee, .ofNat 256 #S :: (S.sort (· ≤ ·)).flatMap fun j => [.ofNat 256 (G.point j), 0], name, cx ρ, keyed, text "sealed"]
/-- Three committees of 128 members with T = 64, f = 63 and 63 corrupt in each, a KEM that never fails and whose honest keys pass the test, and room for 2^23 keys, a move and 2^54 steps. For some seeds and bytes y of the first two committees,
one corrupt member of the second lists the key of an honest member of the third, and each other corrupt member a key that no seed gives and under which all coins give one ciphertext. The move from the first to the second is fit, and
each honest party takes these bytes. -/
def Met : Prop := ∃ (G : Setup) (T : Site) (K : MoulinHelped.Kem), (∀ ρ < 3, #(G.members ρ) = 128 ∧ #(G.members ρ ∩ G.corrupt) = 63 ∧ G.threshold ρ = 64 ∧ G.f ρ = 63) ∧ G.maxKeys = 2 ^ 23 ∧ 0 < G.maxReshares ∧ RealKem.Sized K ∧ Even K ∧
  K.fail = 0 ∧ (∀ x, K.key (K.gen x).1) ∧ T.Codes G ∧ Fits G (4 * (2 ^ 128 + 2 ^ 32 + 2 ^ 64) + 5 * 2 ^ 54) (2 ^ 54 + G.n) ∧ ∃ (x : Party G → Dig) (y : ℕ → Bytes) (a : Party G),
    let pk := RealKem.publicKeys K x; Injective pk ∧ (a ∈ G.members 1 ∩ G.corrupt ∧ ∃ c ∈ G.members 2 \ G.corrupt, keyAt (y 1) a = pk c) ∧
    (∀ ρ < 2, ∀ j ∈ (G.members ρ ∩ G.corrupt).erase a, (∀ u, keyAt (y ρ) j ≠ (K.gen u).1) ∧ ∀ m, (wire K G).sealed (y ρ) j (pad m) = (0, m)) ∧ (∀ j, Lists pk (y 1) (G.committee j) → G.committee j = 1) ∧
    ∀ key : KeyInfo, key.committee = 0 → let t := Task.reshare (G := G) (G.members 0) key 1; t.Ok ∧ ∀ i, Takes pk K i t (y 0, y 1)
/-- The parts of each fit task are read as that task. -/
def Reads : Prop := ∀ (G : Setup) (t : Task G) cx (name keyed : Bytes), G.Ok → t.Ok → name.length = 64 →
  shape (written cx name keyed t) t.committee (target t) = some (bare t, if t matches .keygen _ then [] else name)
/-- At each table, the bytes of a fit resharing give the order to start at an old party that holds the sharing, and at a new party that is given its public part, if the party takes the bytes of the committees and their hashes differ. -/
def Opens : Prop := ∀ (G : Setup) (K : MoulinHelped.Kem) (pk : Party G → Bytes) (o : (z : Octet G) → Octet.Ans G z) S key ρ (name keyed old new : Bytes) i l p period seed, G.Ok →
  let cx (r : ℕ) : Bytes := List.ofFn (if r = ρ then o (.inr (.inl (hashIn "cohort" [new]))) else o (.inr (.inl (hashIn "cohort" [old]))) : Dig)
  let t := Task.reshare S key ρ; let parts := written cx name keyed t
  t.Ok → Takes pk K i t (old, new) → (∀ j, Lists pk new (G.committee j) → G.committee j = ρ) → cx key.committee ≠ cx ρ → name.length = 64 → Hop.eval o (keyHash key) = keyed →
  (i ∈ S → l.lookup name = some (key, old) → ∀ y, Hop.eval o (order pk K i l (.open p (encode parts) period seed none y new)) = .start p t (period + 2 ^ 64 * 3, seed) parts (old, new)) ∧
  (i ∈ G.members ρ → Hop.eval o (order pk K i l (.open p (encode parts) period seed (some key) old new)) = .start p t (period + 2 ^ 64 * 3 + 2 ^ 72, seed) parts (old, new))
/-- At each table, a first reply ends a key run in silence unless the list holds, at the place of the party, the first 64 bytes of XOF at the label private on the handed bytes. -/
def NeedsHash : Prop := ∀ (G : Setup) (K : MoulinHelped.Kem) (pk top) (o : (z : Octet G) → Octet.Ans G z) (a : Seat G) i spare hedge b nonces cts (list : Listing G) (own : Bytes),
  own.length < 2 ^ 64 → list i ≠ (fun k : Fin 64 => (o (.inr (.inl (xofIn "private" [own]))) : Stream) ⟨k, k.2.trans (by norm_num)⟩) →
  fixed o ((((a.greet i (wire K G) nonces cts list own).via (Wish.real i spare hedge)).serve (RealKem.Purse.use K i) b).via (oracle pk top)) =
    .pure (some (.nothing, { a with proc.live := false }, none), b)
/-- At each table, a resharing is refused if a key stands in both committees, if the bytes do not list a committee with the true keys of its honest members, or if, at an old party, the key of a new member fails the test. -/
def NeedsKeys : Prop := ∀ (G : Setup) (K : MoulinHelped.Kem) (pk : Party G → Bytes) (o : (z : Octet G) → Octet.Ans G z) i p (parts : List Bytes) s (key : KeyInfo) joins ρ old new, ((parts.getD 1 []).headD 0).val = 3 →
  (∃ a ∈ G.members key.committee, ∃ b ∈ G.members ρ, keyAt old a = keyAt new b) ∨ ¬ Lists pk old key.committee ∨ ¬ Lists pk new ρ ∨ (i ∉ G.members ρ ∧ ∃ j ∈ G.members ρ, ¬ K.key (keyAt new j)) →
  Hop.eval o (startOn pk K i p parts s (some key) joins key.committee ρ (old, new)) = .copy p p
/-- At each table, a start is refused unless the task holds the hash of the old committee and, in a resharing, of the new one. -/
def NeedsCohorts : Prop := ∀ (G : Setup) (K : MoulinHelped.Kem) (pk : Party G → Bytes) (o : (z : Octet G) → Octet.Ans G z) i p (parts : List Bytes) s key joins ρ ρ' old new,
  parts.getD 3 [] ≠ List.ofFn (o (.inr (.inl (hashIn "cohort" [old]))) : Dig) ∨ ((parts.getD 1 []).headD 0).val = 3 ∧ parts.getD 6 [] ≠ List.ofFn (o (.inr (.inl (hashIn "cohort" [new]))) : Dig) →
  Hop.eval o (startOn pk K i p parts s key joins ρ ρ' (old, new)) = .copy p p
end MoulinHelped.Sealed.OnBytes.ChosenMoves.Making
