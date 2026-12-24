import Refine.GyreHelped.Statement.HandOff
import Refine.GyreHelped.Statement.Hash
import Refine.GyreHelpedBatch.Statement.Image
import Rust.GyreHelpedStore.Funs
/-!
# The stored form of a key

The claims are on src/store.rs, for the keys of holders and of helpers, under any oracle in place of the MAC and of the hash, and under cSHAKE256 itself,
on 64-bit words and strings under 2^32 bytes. The calls holder_len and helper_len have no claim of their own, and the feature testing is off.
Writes says which bytes store gives, Loads which strings load takes, and Returns that a key comes back as it was stored. Refuses and Moved
say what the head and the MAC guard. A string loads only if it ends in the hash of the image of its ρ and t and then the value of the MAC on the guard and on all bytes before. No claim
prices a guess of this value, a collision or two images with one hash of 32 bytes, says that the guard is secret, or plays a load by another build.

The string holds all secrets of the key in clear. A writer with no guard who sees the verdicts of load on changed bytes reads them too, by
some thousand loads for a seed, so the host hides the string and these verdicts. A writer who holds a guard passes with the true secrets
beside false public data under the true kid (Rewrites), and with parts of its choice (Mixes). So the caller owes each load a string that
store made from a key of one key generation, and privacy in Rust does not replace this duty.

No game plays a store or a load, and no carried bound speaks of a loaded party. The game under one random oracle sets this MAC's oracle to zero,
so a join needs a new term. Returns fixes the loaded public value up to its setting
alone. A string loads as often as it is given, and the count of nonces lies outside it, so a signer that resumes at an old count can store
one name twice. Wiping is no step of the translation.
-/
noncomputable section
namespace Refine.GyreHelped.Store
open Aeneas Aeneas.Std Result Common Rust
open gyre_helped
open List (ofFn)

/-- Each value in three bytes, low byte first. -/
def triples (l : List U32) : Bytes := l.flatMap fun v => le 3 v.val
def elements (l : List (extension.Ext 11#usize)) : Bytes := l.flatMap fun a => triples a.val
def lists (l : List (alloc.vec.Vec (extension.Ext 11#usize))) : Bytes := l.flatMap fun v => elements v.val
def strings (l : List (Array U8 32#usize)) : Bytes := l.flatMap fun a => bytes a.val
/-- The version, the role, the number, kid, the six sizes, ρ and t. -/
def head (role : Fin 256) (me : Usize) (p : key.Public) : Bytes :=
  [1, role] ++ le 4 me.val ++ bytes p.kid.val ++ (pinOf p).shape.val.flatMap (le 4 ·.val) ++ bytes p.rho.val ++ triples p.t.val
abbrev Guard := Array U8 32#usize
/-- The hash of the image of the ρ and t that a public value holds. -/
def mark (O : Oracles) (p : key.Public) : Bytes :=
  ofFn (O.short (label "image") [GyreHelpedBatch.keyImage (Rust.fixed 32 p.rho.val) fun i => (p.t.val[i.val]!.val : Fq)])
def mac (O : Oracles) (g : Guard) (b : Bytes) : Bytes := ofFn (O.short (label "stored") [bytes g.val, b])

/-- One kind of key: its fields, the string before the hash of the image, the relation to a setting, and the two calls. -/
structure Kind (K : Type) where
  (me : K → Usize) (kid : K → Array U8 64#usize) (pin : K → key.Pin) (repin : K → key.Pin → K)
  body : key.Public → K → Bytes
  Holds : K → Setting → Prop
  store : K → key.Public → Guard → Result (Option (zeroize.Zeroizing (alloc.vec.Vec U8)))
  load : Guard → Array U8 64#usize → Usize → Slice U8 → Result (Option (key.Public × K))
def holder [Ext] : Kind key.HolderKey where
  me := (·.me); kid := (·.kid); pin := (·.pin); repin x z := { x with pin := z }
  body p x := head 1 x.me p ++ triples x.s1.val ++ lists x.sigma.val ++ elements x.k.val ++ strings x.holders.val ++ strings x.helpers.val
  Holds x P := ∃ y : HolderKey P, IsHolderKey x y
  store := store.HolderKey.store
  load := store.HolderKey.load
def helper [Ext] : Kind key.HelperKey where
  me := (·.me); kid := (·.kid); pin := (·.pin); repin x z := { x with pin := z }
  body p x := head 2 x.me p ++ lists x.k.val ++ strings x.holders.val ++ strings x.peers.val
  Holds x P := ∃ y : HelperKey P, IsHelperKey x y
  store := store.HelperKey.store
  load := store.HelperKey.load

namespace Kind
variable {K K' : Type} (F : Kind K) (G : Kind K') (O : Oracles)
/-- The public value and the key hold one setting. -/
def Held (p : key.Public) (x : K) : Prop := ∃ P, IsPublic p P ∧ F.Holds x P
/-- All that stands before the MAC. -/
def whole (p : key.Public) (x : K) : Bytes := F.body p x ++ mark O p
def stored (g : Guard) (p : key.Public) (x : K) : Bytes := F.whole O p x ++ mac O g (F.whole O p x)
/-- **Store** gives the stored form of a key under its public value, and nothing under a value that the key does not serve. -/
def Writes : Prop := ∀ g p x, (F.Held p x → F.store x p g ⦃ r => ∃ s ∈ r, bytes s.val.val = F.stored O g p x ⦄) ∧
  (¬ Pinned (F.kid x) (F.pin x) p → F.store x p g = ok none)
/-- **Load** returns on all strings under 2^32 bytes, and takes exactly the stored forms of keys with this kid and number. -/
def Loads : Prop := ∀ g kid me (b : Slice U8), Small b.val → F.load g kid me b ⦃ r => match r with
  | some (p, x) => F.Held p x ∧ p.kid = kid ∧ F.me x = me ∧ F.stored O g p x = bytes b.val
  | none => ∀ p x, F.Held p x → p.kid = kid → F.me x = me → F.stored O g p x ≠ bytes b.val ⦄
/-- **A key comes back as it was stored**, beside a public value that holds the same setting. -/
def Returns : Prop := ∀ g p x (b : Slice U8), F.Held p x → bytes b.val = F.stored O g p x →
  ∃ p', F.load g p.kid (F.me x) b = ok (some (p', x)) ∧ ∀ P, IsPublic p P → IsPublic p' P
/-- **Another kid, number or role** is refused, under each guard. -/
def Refuses : Prop := ∀ g g' p x (b : Slice U8) kid me, F.Held p x → bytes b.val = F.stored O g p x →
  (kid ≠ p.kid ∨ me ≠ F.me x → F.load g' kid me b = ok none) ∧ G.load g' kid me b = ok none
/-- **Changed bytes and another guard need equal values.** Take any string c before the MAC of a stored key, and any guard g' at the load.
If the whole loads, the oracle has one value on g' with c and on the stored guard and string, and an unchanged c gives the stored key.
If the two values differ, the whole is refused. -/
def Moved : Prop := ∀ g g' p x (b : Slice U8) c kid me, F.Held p x → Small b.val → bytes b.val = c ++ mac O g (F.whole O p x) →
  (∀ p' x', F.load g' kid me b = ok (some (p', x')) → mac O g' c = mac O g (F.whole O p x) ∧ (c = F.whole O p x → x' = x)) ∧
  (mac O g' c ≠ mac O g (F.whole O p x) → F.load g' kid me b = ok none)
def Claim : Prop := F.Writes O ∧ F.Loads O ∧ F.Returns O ∧ F.Refuses G O ∧ F.Moved O
/-- A writer who holds the guard keeps all secrets of a key beside any valid public value with the same kid, N and m. Such a
setting with another t exists. -/
def Rewrites : Prop := (∀ g p p' P P' x, IsPublic p P → IsPublic p' P' → F.Holds x P → P'.kid = P.kid → P'.N = P.N → P'.m = P.m →
    let x' := F.repin x (pinOf p'); ∃ (b : Slice U8) (p'' : key.Public), bytes b.val = F.stored O g p' x' ∧
      F.load g p.kid (F.me x) b = ok (some (p'', x')) ∧ IsPublic p'' P') ∧
  ∃ p p' P P' x, IsPublic p P ∧ IsPublic p' P' ∧ F.Holds x P ∧ P'.kid = P.kid ∧ P'.N = P.N ∧ P'.m = P.m ∧ P'.a = P.a ∧ P'.t ≠ P.t
/-- Other bytes before the MAC of this stored key, and each other guard, are refused. -/
def Stops (g : Guard) (p : key.Public) (x : K) : Prop := F.Held p x → ∀ g' c kid me (b : Slice U8), Small b.val →
  (g', c) ≠ (g, F.whole O p x) → bytes b.val = c ++ mac O g (F.whole O p x) → F.load g' kid me b = ok none
end Kind

/-- The first bytes of cSHAKE256, as hash.rs reads them. The third oracle plays no part here. -/
def shake : Oracles := ⟨fun l p i => stream l p i, fun l p i => stream l p i, fun _ _ _ => 0⟩
/-- The outside calls play the oracles, or they are the crate's own. -/
def Runs (X : Ext) (O : Oracles) : Prop := Plays X O ∨ X = real ∧ O = shake
def Claim : Prop := Wide → ∀ (X : Ext) O, Runs X O → holder.Claim helper O ∧ helper.Claim holder O
/-- Any share of s1 loads beside the other parts of a holder's key, and the points of one helper beside the pair keys of another. -/
def Mixes [Ext] (O : Oracles) : Prop := ∀ g p P, IsPublic p P →
  (∀ x (s : Vec 5 Fq), holder.Holds x P → ∃ (v : alloc.vec.Vec U32) (b : Slice U8) (p' : key.Public), Holds v.val (ofFn s) ∧
    bytes b.val = holder.stored O g p { x with s1 := v } ∧ holder.load g p.kid x.me b = ok (some (p', { x with s1 := v }))) ∧
  ∀ x x', helper.Holds x P → helper.Holds x' P → ∃ (b : Slice U8) (p' : key.Public),
    bytes b.val = helper.stored O g p { x with k := x'.k } ∧ helper.load g p.kid x.me b = ok (some (p', { x with k := x'.k }))
/-- **Witness and controls.** The MAC does not stop a writer who holds the guard. Under some oracle the kept MAC of a stored key passes on
no other bytes and under no other guard. -/
def Rewrites : Prop := Wide → (∀ (X : Ext) O, Runs X O → holder.Rewrites O ∧ helper.Rewrites O ∧ Mixes O) ∧ ∀ g p,
  (∀ x, ∃ (X : Ext) (O : Oracles), Plays X O ∧ holder.Stops O g p x) ∧ ∀ x, ∃ (X : Ext) (O : Oracles), Plays X O ∧ helper.Stops O g p x

end Refine.GyreHelped.Store
