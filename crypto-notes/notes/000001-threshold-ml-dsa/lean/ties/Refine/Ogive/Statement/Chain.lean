import Refine.Ogive.Statement.Values
/-! # Two pairs after the message (section 11) -/
noncomputable section
namespace Refine.Ogive
open Classical Common
open Rust (le bytes)
open Fips204 (part)
open AllLive (shift)

/-- The string out with x written from place a on, and with bit e set to v. -/
def put (out : Bytes) (a : ℕ) (x : Bytes) : Bytes := out.take a ++ x ++ out.drop (a + x.length)
def putBit (out : Bytes) (e : ℕ) (v : Bool) : Bytes :=
  out.modify (e / 8) fun y => if y.val.testBit (e % 8) = v then y else .ofNat 256 (y.val ^^^ 2 ^ (e % 8))
/-- The string out with zeros in the unused bits of the byte in which its first s bits end. -/
def trimBits (out : Bytes) (s : ℕ) : Bytes := if s % 8 = 0 then out else out.modify (s / 8) fun y => .ofNat 256 (y.val % 2 ^ (s % 8))

section
variable (φ : Fns) (g : Group) (x : Pool) (link : Bytes) (l : Listing)
/-- flag_k and part_k, for the challenge c at place k. -/
def flagAt (k : ℕ) (c : Rime.Challenge) : Bool :=
  let e := (l.attempts[k]!).drawn[0]!
  Rime.accept (64 * g.τ.row.V) 1 g.τ.row.lnMZ c x.shares[0]! e.y e.coins
def responsePart (k : ℕ) (c : Rime.Challenge) : Bytes :=
  pack 20 (part (respond ((l.attempts[k]!).drawn[0]!).y (shift c x.shares[0]!) 1) (640 * (x.p % 2)) 640)
/-- start, on a link key. -/
def chainStart (key d : Bytes) : Bytes := φ.H g.τ.form "start" [key, d] 32
/-- (L4) and the first chain value, with mate(i) || start(i). The own group holds the parties a and b. -/
def openChain (coin : Bytes) : Step (Listing × Bytes) := do
  let G := x.links[0]!
  let own := 2 * (x.p / 2)
  let a := x.places[own]!
  let b := x.places[own + 1]!
  let far := [G.H φ "link" [le 2 x.places[2 - own]!] 32, G.H φ "link" [le 2 x.places[3 - own]!] 32]
  need (xor (xor (xor (half φ G l.d1 a) (half φ G l.d1 b)) (across φ g.τ.form far[0]! l.d1)) (across φ g.τ.form far[1]! l.d1) =
    part coin (16 * own) 32) .nobody
  let d := withCoin φ g l.d1 coin
  let mate (j : ℕ) := G.H φ "mate" [d, le 2 j] 32
  let ch := chainBegin φ g.τ.form d (single a ||| single b) (mate a ++ mate b ++ chainStart φ g far[0]! d ++ chainStart φ g far[1]! d)
  pure ({ l with coin := coin, opened := d, chain := ⟨ch, far, l.chain.places⟩ }, mate x.i ++ chainStart φ g link d)
/-- key(l, k, b) || key(m, k, b), for the parties of the other group. -/
def farKeys (k b : ℕ) : Bytes :=
  chainKey φ g.τ.form l.chain.far[0]! l.opened k b ++ chainKey φ g.τ.form l.chain.far[1]! l.opened k b
/-- What steps 4 to 7 carry from place to place. -/
structure Walk where (out : Bytes) (used : ℕ) (ch : Bytes) (places : List Body)
/-- Steps 4 to 7 for place k with its pick, which is number t among s places. -/
def walk (s : ℕ) (y : Walk) (z : (ℕ × Pick) × ℕ) : Walk :=
  let ((k, pick), t) := z
  let flag := flagAt g x l k pick.c
  let sent := decide (l.slots = 0 ∨ y.used < l.slots)
  let pad := bodyPad φ g.τ.form y.ch x.i x.taken
  let shown := showing φ g.τ.form y.ch (farKeys φ g l k 1)
  let out := if sent then put (putBit y.out t (flag ^^ bitAt pad 0)) ((s + 7) / 8 + 32 * t)
    (xor (pad.drop 1) (chainKey φ g.τ.form link l.opened k flag.toNat)) else y.out
  let fills := 0 < l.slots ∧ sent ∧ flag
  ⟨if fills then put out ((s + 7) / 8 + 32 * s + 1600 * y.used)
      (xor (slotPad φ g.τ.form y.ch shown x.i x.taken) (responsePart x l k pick.c)) else out,
    if fills then y.used + 1 else y.used,
    chainNext φ g.τ.form y.ch flag.toNat (if flag then farKeys φ g l k 0 else zeros 64), y.places ++ [⟨k, pick, shown, flag, sent⟩]⟩
/-- Steps 3 to 8 on the next n places. -/
def bodies [Shake] (n : ℕ) : Listing × Bytes :=
  let picks := (List.range' l.done n).filterMap fun k => (l.pick φ g k).map (k, ·)
  let s := picks.length
  let len := (s + 7) / 8 + 32 * s + 1600 * l.slots
  let fill := if l.slots = 0 then zeros len else x.links[0]!.H φ "fill" [l.opened, le 2 x.i, x.taken] len
  let y := picks.zipIdx.foldl (walk φ g x link l s) ⟨fill, 0, l.chain.ch, l.chain.places⟩
  ({ l with done := l.done + n, chain := ⟨y.ch, l.chain.far, y.places⟩ }, trimBits y.out s)
end

namespace Keeper
variable (φ : Fns) (K : Keeper) (b : Bytes)
/-- Flags, which is Answer in the form slots. -/
def flags [Shake] : Keeper × Step Bytes := K.onList b fun K l => do
  let x := K.pools[← K.pool l.pool]!
  let link ← must .refused x.link
  need (b.length = if l.last = .listed then 82 else 18) .malformed
  let n := num b 17 1
  need (num b 16 1 = l.done ∧ 1 ≤ n ∧ l.done + n ≤ l.attempts.length ∧ (0 < l.slots → n = l.attempts.length)) .refused
  let first ← if l.last = .listed then openChain φ K.s.g x link l (b.drop 18) else pure (l, [])
  let y := bodies φ K.s.g x link first.1 n
  pure ({ K with lists := K.lists ++ [{ y.1 with last := .tested }] }, first.2 ++ y.2)
/-- Call. -/
def call : Keeper × Step Bytes := K.onList b fun K l => do
  let x := K.pools[← K.pool l.pool]!
  need (b.length = 49) .malformed
  let k := num b 16 1
  let y ← must .refused (l.chain.places.find? (·.k = k))
  need (y.sent ∧ y.shown = b.drop 17 ∧ y.flag) .nobody
  pure ({ K with free := K.free ++ l.attempts.drop (k + 1) }, if l.slots = 0 then responsePart x l k y.pick.c else [])
end Keeper

open Aeneas Aeneas.Std ogive in
/-- The calls Flags and Call, on the states of a keeper that R relates. -/
structure ChainClaims [ogive.Ext] (φ : Fns) (R : keeper.Keeper → Keeper → Prop) : Prop where
  flags : ∀ x K (b : Slice U8), R x K → chain.Keeper.flags x b ⦃ r x' => Moves R Same (K.flags φ (bytes b.val)) r x' ⦄
  call : ∀ x K (b : Slice U8), R x K → chain.Keeper.call x b ⦃ r x' => Moves R Same (K.call (bytes b.val)) r x' ⦄
end Refine.Ogive
