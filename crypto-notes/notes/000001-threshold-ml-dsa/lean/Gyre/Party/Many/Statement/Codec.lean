import Gyre.Party.Many.Statement.Drawn
import Gyre.Party.Bridge.Statement.Codec
/-! # The map from typed inputs to the bytes that the code absorbs

Each typed input of the oracle of `Gyre.Records.Typed` is absorbed by the code as bytes under one label. The map is one to one on the
inputs whose keys, ciphertexts, numbers and lists have the sizes of the code, and gives nothing for others and for nonces, which the code
hashes from a link seed, fresh bytes and the task under a label of their own. A typed value is the first bytes or values of the value on bytes. -/
noncomputable section
namespace Gyre.Party.Many
open Common Classical Finset
open Gyre.Engine (Setup)
open Gyre.Engine (Party Rows Ext Event Plan)
open Gyre.Keyed (Key Digest Long)
open Gyre.Party.Bridge (Seed32 bitsOf bytesOf keyOf digestOf digestBytes Sizes events)
open Gyre.Records.Typed (Node In Head Parcel Use)

variable {p : Setup} (κ : Fixed) (K : ℕ) (wide : Bool)
def pair (k sid : Bytes) (i l : ℕ) : Bytes := k ++ sid ++ word i ++ word l
def giftBytes (w : Records.Typed.Gift (primitives p κ K)) : Bytes := (show Bytes from w.1) ++ pack (List.ofFn w.2)
/-- The typed inputs on bytes, before the checks of size. -/
def raw : In p (primitives p κ K) → Option (Label × Bytes)
  | .mask f K ct sid i l y => some (if f then .spareMask else .keyMask, pair (bytesOf K) (digestBytes sid) i l ++ digestBytes y ++ (show Bytes from ct))
  | .kappa k sid i l => some (.keyName, pair (bytesOf k) (digestBytes sid) i l)
  | .stream k sid i l => some (.points, pair (bytesOf k) (digestBytes sid) i l)
  | .half k sid i l => some (.padHalf, pair (bytesOf k) (digestBytes sid) i l)
  | .tagKey k sid i l => some (.tagKey, pair (bytesOf k) (digestBytes sid) i l)
  | .tag k sid i l y => some (.tag, pair (bytesOf k) (digestBytes sid) l i ++ digestBytes y)
  | .pad k sid i l d b => some (.pads, pair (bytesOf k) (digestBytes sid) i l ++ digestBytes d ++ word (b + 1))
  | .give k ct sid V i j => some (.give, pair (bytesOf k) (digestBytes sid) i j ++ digestBytes V ++ (show Bytes from ct))
  | .coin d => some (.challenge, digestBytes d)
  | .nonce .. => none
  | .hash x => match x with
    | .purpose label origin parent f T ids => some (.digest, byte 1 :: label ++ digestBytes origin ++ digestBytes parent ++
        [byte f, byte T, byte ids.length] ++ (show List Bytes from ids).flatten)
    | .record u links => some (.digest, byte 2 :: digestBytes u ++ (show List Bytes from links).flatten)
    | .link u ek => some (.digest, byte 3 :: digestBytes u ++ (show Bytes from ek))
    | .key rho t => some (.digest, byte 4 :: List.ofFn rho ++ pack (List.ofFn t))
    | .name sid V k => some (.digest, byte 5 :: digestBytes sid ++ digestBytes V ++ digestBytes k)
    | .task (.keygen c) r none none => some (.digest, byte 7 :: [0, c.1, c.2, byte wide.toNat] ++ digestBytes r)
    | .task (.sign a w B) r (some k) none => some (.digest, byte 7 :: [1, byte B, byte (w + 1), byte wide.toNat] ++ digestBytes r ++ digestBytes a ++ digestBytes k)
    | .task (.reshare a c) r (some k) (some n) =>
      some (.digest, byte 7 :: [2, c.1, c.2, byte wide.toNat] ++ digestBytes r ++ digestBytes a ++ digestBytes k ++ digestBytes n)
    | .task .. => none
    | .matrix v => some (.digest, byte 8 :: pack v)
    | .objection ek vk => vk.map fun vk => (.digest, byte 11 :: (show Bytes from ek) ++ (show Bytes from vk))
    | .hello task i v ek => some (.digest, byte 12 :: digestBytes task ++ byte i :: digestBytes v ++ (show Bytes from ek))
    | .list task M o => some (.digest, byte 13 :: digestBytes task ++ byte M.length :: M.map (byte ·.1) ++
        (M.map fun m => digestBytes m.2.1 ++ (show Bytes from m.2.2)).flatten ++ (o.map fun c => [byte c.1, byte c.2]).flatten)
    | .head sid i h => some (.digest, byte 14 :: digestBytes sid ++ byte i :: h)
    | .gamma sid i d => some (.digest, byte 15 :: digestBytes sid ++ byte i :: (d.map digestBytes).flatten)
    | .parcel none => some (.digest, [byte 16])
    | .parcel (some w) => some (.digest, byte 16 :: (show Bytes from w.ct) ++ bytesOf w.c ++ digestBytes w.kappa ++ pack w.item)
    | .statement k sid V y => some (.digest, byte 17 :: byte k :: digestBytes sid ++ digestBytes V ++ digestBytes y)
    | .group V G => some (.digest, byte 18 :: digestBytes V ++ byte G.length :: G.map byte)
    | .body v => some (.digest, byte 19 :: pack v)
    | .message m => some (.digest, byte 20 :: m)
    | .approval k m => some (.digest, byte 21 :: digestBytes k.1 ++ digestBytes k.2 ++ m)
    | .given task sid V d => some (.digest, byte 22 :: digestBytes task ++ digestBytes sid ++ digestBytes V ++ (d.map digestBytes).flatten)
    | .gift w => some (.digest, byte 23 :: giftBytes κ K w)
    | .receipt a r => some (.digest, byte 25 :: digestBytes a ++ digestBytes r)
    | .first sid D rest => some (.view, digestBytes sid ++ byte 2 :: byte D.length :: D.map byte ++ rest)
    | .next V e => (events e).map fun y => (.view, digestBytes V ++ byte y.1 :: y.2)
/-- Keys and ciphertexts have the sizes of the code, and so do purposes, lists and the parts of a typed input. -/
def Fits : In p (primitives p κ K) → Prop
  | .mask _ _ ct _ i l _ | .give _ ct _ _ i l => (show Bytes from ct).length = kemBytes ∧ i < 256 ∧ l < 256
  | .kappa _ _ i l | .stream _ _ i l | .half _ _ i l | .tagKey _ _ i l | .tag _ _ i l _ => i < 256 ∧ l < 256
  | .pad _ _ i l _ b => i < 256 ∧ l < 256 ∧ b + 1 < 2 ^ 32
  | .hash (.purpose label _ _ f T ids) => label.length = 32 ∧ f < 256 ∧ T < 256 ∧ ids.length < 256 ∧ ∀ k ∈ ids, (show Bytes from k).length = 2592
  | .hash (.record _ links) => ∀ k ∈ links, (show Bytes from k).length = kemBytes
  | .hash (.link _ ek) => (show Bytes from ek).length = kemBytes
  | .hash (.task (.sign _ w B) ..) => B < 256 ∧ w + 1 < 256
  | .hash (.objection ek vk) => (show Bytes from ek).length = kemBytes ∧ ∀ k ∈ vk, (show Bytes from k).length = 2592
  | .hash (.hello _ i _ ek) => i < 256 ∧ (show Bytes from ek).length = kemBytes
  | .hash (.list _ M o) => M.length < 256 ∧ (∀ m ∈ M, m.1 < 256 ∧ (show Bytes from m.2.2).length = kemBytes) ∧ ∀ y ∈ o, y.1 < 256 ∧ y.2 < 256
  | .hash (.gamma _ i d) => i < 256 ∧ d.length < 256
  | .hash (.parcel (some w)) => (show Bytes from w.ct).length = kemBytes
  | .hash (.gift w) => (show Bytes from w.1).length = kemBytes
  | .hash (.statement k ..) => k < 256
  | .hash (.head _ i _) => i < 256
  | .hash (.group _ G) | .hash (.first _ G _) => G.length < 256 ∧ ∀ i ∈ G, i < 256
  | _ => True
/-- The typed input as the code absorbs it. -/
def encode (x : In p (primitives p κ K)) : Option (Label × Bytes) := (raw κ K wide x).filter fun b => Fits κ K x ∧ b.2.length < 2 ^ 64
/-- The typed input that the code absorbs as these bytes, if there is one. -/
def decode (b : Label × Bytes) : Option (In p (primitives p κ K)) := if h : ∃ x, encode κ K wide x = some b then some h.choose else none
/-- A typed value is the first bytes or values of the value on bytes. -/
def typed : (x : In p (primitives p κ K)) → (l : Label) → l.Out → x.Out
  | .mask .., .keyMask, v | .mask .., .spareMask, v | .half .., .padHalf, v | .tagKey .., .tagKey, v | .tag .., .tag, v =>
    bitsOf fun i => v ⟨i.val, by omega⟩
  | .kappa .., .keyName, v | .hash _, .digest, v | .hash _, .view, v => fun i => (v i : Fin 256)
  | .stream .., .points, v | .pad .., .pads, v | .give .., .give, v => v
  | .coin _, .challenge, v => fun k => v ⟨k.val, by omega⟩
  | x, _, _ => (In.law x).support_nonempty.some
end Gyre.Party.Many
