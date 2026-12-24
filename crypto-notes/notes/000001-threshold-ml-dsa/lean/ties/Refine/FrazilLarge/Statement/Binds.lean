import Refine.FrazilLarge.Statement.Rules
/-! # Digests and labels fix what they name

In the model LargeTables the labels of pads, keys, MACs and streams hold views, and in the code they hold digests. Here a view is written out as the string of values
that sections 4 and 5 of specs/frazil-large.md hash. The digest that a list holds is the name of its view after each step, two views with one name are
equal unless two of the strings that they hash collide, and each label of a pad, key or MAC fixes its fields. No claim bounds the chance of a collision. -/
noncomputable section
namespace Refine.FrazilLarge
open Aeneas Aeneas.Std Rust frazil_large Refine.SeedEngine Refine.LargeEngine Classical
open frazil_large.list (Signer)
open Common (Bytes)
open Refine.Mldsa (read)
open Refine.Frazil (Ident nameBytes)

/-- All that a signer was told on a list: key, signers, μ, coin and for each position d_a and the kit, then the reported coin with the challenges, and
then each count of bodies with the values that came with it. -/
inductive View
  | list (kid S μ : Bytes) (coin : Ident) (items : List (Bytes × Ident))
  | number (v : View) (κ challenges : Bytes)
  | release (v : View) (c : ℕ) (told : Bytes)
/-- A label with an input of H'. -/
abbrev Hashed := String × Bytes
def Hashed.value (x : Hashed) : Bytes := digest x.1 x.2
namespace View
/-- The call of H' that names the view. -/
def input : View → Hashed
  | list kid S μ coin items =>
    ("frazil-large/list", kid ++ S ++ μ ++ nameBytes 64 coin ++ le 1 items.length ++ items.flatMap fun x => x.1 ++ nameBytes 64 x.2)
  | number v κ challenges => ("frazil-large/number", v.input.value ++ κ ++ challenges)
  | release v c told => ("frazil-large/release", v.input.value ++ le 1 c ++ told)
/-- The name of the view. -/
def tag (v : View) : Bytes := v.input.value
/-- The calls of H' along the view. -/
def inputs : View → List Hashed
  | v@(list ..) => [v.input]
  | v@(number u ..) | v@(release u ..) => v.input :: u.inputs
/-- A digest of 64 bytes and an index of two. -/
def Short (x : Ident) : Prop := x.1.length = 64 ∧ x.2 < 2 ^ 16
/-- The lengths of the fields, for sets of n bytes. -/
def Sized (n : ℕ) : View → Prop
  | list kid S μ coin items => kid.length = 64 ∧ S.length = n ∧ μ.length = 64 ∧ Short coin ∧ items.length < 256 ∧ ∀ x ∈ items, x.1.length = 64 ∧ Short x.2
  | number v κ _ => v.Sized n ∧ κ.length = 32
  | release v c _ => v.Sized n ∧ c < 256
end View
/-- The labels of a pad and of an own key, and the input of a MAC. -/
def padLabel (kid d : Bytes) (use i a b : ℕ) : Bytes := kid ++ d ++ le 1 use ++ le 1 i ++ le 1 a ++ le 1 b
def keyLabel (kid d : Bytes) (use i j : ℕ) : Bytes := kid ++ d ++ le 1 use ++ le 1 i ++ le 1 j
def macInput (kid d : Bytes) (a b : ℕ) (points : Bytes) : Bytes := kid ++ d ++ le 1 a ++ le 1 b ++ points

/-- **One name, one view,** or two of the strings hashed along the two views collide. The input of d_a fixes the attempt and its commitment. -/
def Binds : Prop := (∀ n (v v' : View), v.Sized n → v'.Sized n → v.tag = v'.tag →
    v = v' ∨ ∃ x ∈ v.inputs, ∃ y ∈ v'.inputs, x ≠ y ∧ x.value = y.value) ∧
  (∀ x w, attemptDigest x w = digest "frazil-large/attempt" (nameBytes 64 x ++ w)) ∧
  ∀ x y w w', View.Short x → View.Short y → nameBytes 64 x ++ w = nameBytes 64 y ++ w' → x = y ∧ w = w'

/-- **A list holds the name of its view.** List names the key, the signers and μ of the approval, the coin and the items. Number adds the reported coin and
the challenges. Release and Next add the count of bodies, and Release the values from which the numbers are read. -/
def Tracks : Prop := ∀ s : Signer, let p := s.share.group.profile; let n := setLength p
  (∀ (m : Holder.Memory) A b x, m.start s A b = .ok x → ∃ o, x.2.lists = m.lists ++ [o] ∧ setBytes p o.signers = bytes A.set.val ∧
    let v := View.list (bytes A.key.1.val) (bytes A.set.val) (bytes A.mu.val) o.label (o.positions.map fun y => (bytes y.attempt.d.val, kitName y))
    v.Sized n ∧ o.d = v.tag) ∧
  ∀ (o : Opened) (v : View) b y, v.Sized n → o.d = v.tag → let c := y.1.keys.length - o.keys.length
    ((o.number s b).run = some (.ok y) → let u := v.number b (y.1.picks.flatMap Taken.bytes); u.Sized n ∧ y.1.d = u.tag) ∧
    ((o.release s b).run = some (.ok y) → let rest := b.drop p.chain.toNat
      let values := if p.absent then rest.drop 32 else rest.take (8 * o.positions.length)
      (let u := v.release c values; u.Sized n ∧ y.1.d = u.tag) ∧ y.1.told =
      if p.absent then (List.range o.positions.length).flatMap fun i => le 8 (traceOf (pointNo values ((p.terms.f.val + 1) * i))) else values) ∧
    ((o.next s b).run = some (.ok y) → let u := v.release c []; u.Sized n ∧ y.1.d = u.tag)

/-- **Pads, own keys and MACs read these labels, and each label fixes its fields.** -/
def Labels : Prop := (∀ (s : Signer) (o : Opened), let kid := bytes s.share.group.kid.val; let j := s.share.me.val; let k := LargeEngine.layerKeys s.keys kid
    (∀ use i terms, o.padded s use i terms = terms.zipIdx.flatMap fun x => kBytes (x.1 + ((o.signers.filter (· ≠ j)).map fun l =>
      kOf (read (prf k[l]! "frazil-large/pad" (padLabel kid o.d use i (min j l) (max j l))) (32 * x.2) 32)).sum)) ∧
    (∀ use i, o.key s use i = short (bytes s.share.own.val) "frazil-large/key" (keyLabel kid o.d use i j)) ∧
    ∀ a b points, o.mac s a b points = short k[a + b - j]! "frazil-large/mac" (macInput kid o.d a b points)) ∧
  ∀ (kid kid' d d' x x' : Bytes) (u u' i i' a a' b b' : ℕ), (∀ y ∈ [kid, kid', d, d'], y.length = 64) → (∀ y ∈ [u, u', i, i', a, a', b, b'], y < 256) →
    (padLabel kid d u i a b = padLabel kid' d' u' i' a' b' → (kid, d, u, i, a, b) = (kid', d', u', i', a', b')) ∧
    (keyLabel kid d u i a = keyLabel kid' d' u' i' a' → (kid, d, u, i, a) = (kid', d', u', i', a')) ∧
    (macInput kid d a b x = macInput kid' d' a' b' x' → (kid, d, a, b, x) = (kid', d', a', b', x'))

/-- **Chains, wraps, locks and covers have labels of their own,** apart from those of the digests, pads, keys and MACs, and read digest, numbers and whole keys. -/
def Apart : Prop := ∃ a b c e f : String,
  [a, b, c, e, f].Nodup ∧ (∀ x ∈ [a, b, c, e, f], x ∉ ["attempt", "list", "number", "release", "pad", "key", "mac", "shift"].map ("frazil-large/" ++ ·)) ∧
  ∀ d i j key x, chainStart d j key = digest a (d ++ le 1 j ++ key) ∧ chainNext d key = digest b (d ++ key) ∧
    wrapped d j key x = Frazil.under (oracle c (d ++ le 1 j ++ key)) x ∧ locked d i j key x = Frazil.under (oracle e (d ++ le 1 i ++ le 1 j ++ key)) x ∧
    hidden d i j key x = Frazil.under (oracle f (d ++ le 1 i ++ le 1 j ++ key)) x ∧ (short key a d).length = 32

/-- Digests and labels. -/
def Named : Prop := Binds ∧ Tracks ∧ Labels ∧ Apart

end Refine.FrazilLarge
