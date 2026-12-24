import Gyre.Party.Bridge.Statement.Prims
import Gyre.Keyed.Statement.Typed
/-! # The map from typed inputs to the bytes that the code absorbs

Each typed input of the oracle of `Gyre.Keyed.Typed` is absorbed by the code as bytes under one label. The map is one to one on the
inputs whose keys, ciphertexts and parties have the sizes of the code, and gives nothing for others and for nonces, which the code
hashes from a link seed, fresh bytes and the task under a label of their own. A typed value is the first bytes or values of the value on bytes. -/
noncomputable section
namespace Gyre.Party.Bridge
open Common Classical Finset
open Gyre.Engine (Setup Party Rows Ext Event)
open Gyre.Keyed (Key Digest Long Primitives)
open Gyre.Keyed.Typed (Node In Head Parcel Use)

variable {p : Setup} (κ : Fixed) (wide : Bool)
def num (j : Party p) : ℕ := j.val + 1
/-- The members of a set, rising, by number. -/
def rising (G : Finset (Party p)) : List (Party p) := G.sort (· ≤ ·)
def roll {α} (M : Party p → Option α) : List (Party p) := (List.finRange p.N).filter fun i => (M i).isSome
def pair (k sid : Bytes) (i l : Party p) : Bytes := k ++ sid ++ word (num i) ++ word (num l)
def Head.bytes (h : Head p) : Bytes := (h.digests.map digestBytes).flatten ++ pack (List.ofFn fun k => List.ofFn (h.sums k)).flatten
def events : Event p → Option (ℕ × Bytes)
  | .sums o => some (3, pack o) | .coin r => some (14, pack (List.ofFn r)) | .echoed => some (5, []) | .shown o => some (6, pack o)
  | .told => some (15, []) | .message m => some (7, m) | .dealt .. => none
/-- The typed inputs on bytes, before the checks of size. -/
def raw : In p (prims κ) → Option (Label × Bytes)
  | .mask f K ct sid i l y => some (if f then .spareMask else .keyMask, pair (bytesOf K) (digestBytes sid) i l ++ digestBytes y ++ (show Bytes from ct))
  | .kappa k sid i l => some (.keyName, pair (bytesOf k) (digestBytes sid) i l)
  | .stream k sid i l => some (.points, pair (bytesOf k) (digestBytes sid) i l)
  | .half k sid i l => some (.padHalf, pair (bytesOf k) (digestBytes sid) i l)
  | .tagKey k sid i l => some (.tagKey, pair (bytesOf k) (digestBytes sid) i l)
  | .tag k sid i l y => some (.tag, pair (bytesOf k) (digestBytes sid) l i ++ digestBytes y)
  | .pad k sid i l d b => some (.pads, pair (bytesOf k) (digestBytes sid) i l ++ digestBytes d ++ word (b + 1))
  | .coin d => some (.challenge, digestBytes d)
  | .nonce .. => none
  | .hash x => match x with
    | .link u ek => some (.digest, byte 3 :: u ++ (show Bytes from ek))
    | .key rho t => some (.digest, byte 4 :: List.ofFn rho ++ pack (List.ofFn t))
    | .name sid V k => some (.digest, byte 5 :: digestBytes sid ++ digestBytes V ++ digestBytes k)
    | .task .keygen r none => some (.digest, byte 7 :: [0, 0, 0, byte wide.toNat] ++ digestBytes r)
    | .task (.sign a w B) r (some k) => some (.digest, byte 7 :: [1, byte B, byte (w + 1), byte wide.toNat] ++ digestBytes r ++ digestBytes a ++ digestBytes k)
    | .task .. => none
    | .matrix v => some (.digest, byte 8 :: pack v)
    | .objection ek vk => some (.digest, byte 11 :: (show Bytes from ek) ++ (show Bytes from vk))
    | .hello task i v ek => some (.digest, byte 12 :: digestBytes task ++ byte (num i) :: digestBytes v ++ (show Bytes from ek))
    | .list task M o => some (.digest, byte 13 :: digestBytes task ++ byte (roll M).length :: (roll M).map (byte ∘ num) ++
        ((roll M).map fun i => ((M i).elim [] fun m => digestBytes m.1 ++ (show Bytes from m.2))).flatten ++
        (((o.image fun y => 256 * num y.1 + num y.2).sort (· ≤ ·)).map fun c => [byte (c / 256), byte (c % 256)]).flatten)
    | .head sid i h => some (.digest, byte 14 :: digestBytes sid ++ byte (num i) :: Head.bytes h)
    | .gamma sid i d => some (.digest, byte 15 :: digestBytes sid ++ byte (num i) :: (d.map digestBytes).flatten)
    | .parcel none => some (.digest, [byte 16])
    | .parcel (some w) => some (.digest, byte 16 :: (show Bytes from w.ct) ++ bytesOf w.c ++ digestBytes w.kappa ++ pack w.item)
    | .statement k sid V y => some (.digest, byte 17 :: byte k :: digestBytes sid ++ digestBytes V ++ digestBytes y)
    | .group V G => some (.digest, byte 18 :: digestBytes V ++ byte #G :: (rising G).map (byte ∘ num))
    | .body v => some (.digest, byte 19 :: pack v)
    | .message m => some (.digest, byte 20 :: m)
    | .approval k m => some (.digest, byte 21 :: digestBytes k.1 ++ digestBytes k.2 ++ m)
    | .first sid D h m => if ∀ i, (h i).isSome ↔ i ∈ D then
        some (.view, digestBytes sid ++ byte 2 :: byte #D :: (rising D).map (byte ∘ num) ++
          ((rising D).map fun i => (h i).elim [] Head.bytes).flatten ++ m.elim [] digestBytes) else none
    | .next V e => (events e).map fun y => (.view, digestBytes V ++ byte y.1 :: y.2)
/-- Keys and ciphertexts have the sizes of the code, and so do lists and the parts of a typed input. The purpose of a link key has any length. -/
def Fits : In p (prims κ) → Prop
  | .mask _ _ ct .. => (show Bytes from ct).length = kemBytes
  | .pad _ _ _ _ _ b => b + 1 < 2 ^ 32
  | .hash (.link _ ek) => (show Bytes from ek).length = kemBytes
  | .hash (.task (.sign _ w B) ..) => B < 256 ∧ w + 1 < 256
  | .hash (.objection ek vk) => (show Bytes from ek).length = kemBytes ∧ (show Bytes from vk).length = 2592
  | .hash (.hello _ _ _ ek) => (show Bytes from ek).length = kemBytes
  | .hash (.list _ M o) => (∀ i, ∀ m ∈ M i, (show Bytes from m.2).length = kemBytes) ∧ ∀ y ∈ o, (M y.1).isSome ∧ (M y.2).isSome
  | .hash (.gamma _ _ d) => d.length < 256
  | .hash (.parcel (some w)) => (show Bytes from w.ct).length = kemBytes
  | .hash (.statement k ..) => k < 256
  | .hash (.first _ D h _) => 2 ≤ #D ∧ ∃ L < 256, ∀ i, ∀ k ∈ h i, k.digests.length = L
  | _ => True
/-- The typed input as the code absorbs it. -/
def encode (x : In p (prims κ)) : Option (Label × Bytes) := (raw κ wide x).filter fun b => Fits κ x ∧ b.2.length < 2 ^ 64
/-- The typed input that the code absorbs as these bytes, if there is one. -/
def decode (b : Label × Bytes) : Option (In p (prims κ)) := if h : ∃ x, encode κ wide x = some b then some h.choose else none
/-- A typed value is the first bytes or values of the value on bytes. -/
def typed : (x : In p (prims κ)) → (l : Label) → l.Out → x.Out
  | .mask .., .keyMask, v | .mask .., .spareMask, v | .half .., .padHalf, v | .tagKey .., .tagKey, v | .tag .., .tag, v =>
    bitsOf fun i => v ⟨i.val, by omega⟩
  | .kappa .., .keyName, v | .hash _, .digest, v | .hash _, .view, v => fun i => (v i : Fin 256)
  | .stream .., .points, v | .pad .., .pads, v => v
  | .coin _, .challenge, v => fun k => v ⟨k.val, by omega⟩
  | x, _, _ => (In.law x).support_nonempty.some
/-- One to one on inputs that fit. -/
def OneToOne : Prop := ∀ (p : Setup) κ wide (x y : In p (prims κ)) b, p.N < 256 → encode κ wide x = some b → encode κ wide y = some b → x = y
end Gyre.Party.Bridge
