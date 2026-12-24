import Refine.FrazilRobust.Statement.Safe
/-! # Digests and labels fix what they name

In the model RobustTables the labels of pads, tags and streams hold views, and in the code they hold digests. Here a view is written out as the string of values that
section 6 of specs/frazil-robust.md hashes. The digest that a list holds is the name of its view after each message, two views with one name are equal
unless two of the strings that they hash collide, and each label of a pad or tag fixes its fields. No claim bounds the chance of a collision. -/
noncomputable section
namespace Refine.FrazilRobust
open Aeneas Aeneas.Std Rust frazil_robust Refine.SeedEngine Refine.Frazil Classical
open Common (Bytes)
open Refine.Mldsa (read)

/-- All that a signer was told on a list: key, signers, μ, coin and for each position d_a and the kit, and then for each message the count of
new positions, their challenges and the reply. -/
inductive Sight
  | list (kid : Bytes) (S : ℕ) (μ : Bytes) (coin : Ident) (items : List (Bytes × Ident))
  | step (v : Sight) (c : ℕ) (challenges reply : Bytes)
/-- A label with an input of H'. -/
abbrev Hashed := String × Bytes
def Hashed.value (x : Hashed) : Bytes := digest x.1 x.2
namespace Sight
/-- The call of H' that names the view. -/
def input : Sight → Hashed
  | list kid S μ coin items =>
    ("frazil/list", kid ++ le 4 S ++ μ ++ nameBytes 64 coin ++ le 1 items.length ++ items.flatMap fun x => x.1 ++ nameBytes 64 x.2)
  | step v c challenges reply => ("frazil/step", v.input.value ++ le 1 c ++ challenges ++ reply)
/-- The name of the view. -/
def tag (v : Sight) : Bytes := v.input.value
/-- The calls of H' along the view. -/
def inputs : Sight → List Hashed
  | v@(list ..) => [v.input]
  | v@(step u ..) => v.input :: u.inputs
/-- A digest of 64 bytes and an index of two. -/
def Short (x : Ident) : Prop := x.1.length = 64 ∧ x.2 < 2 ^ 16
/-- The lengths of the fields. A challenge has 48 bytes and the number of its offset four. -/
def Sized : Sight → Prop
  | list kid S μ coin items => kid.length = 64 ∧ S < 2 ^ 32 ∧ μ.length = 64 ∧ Short coin ∧ items.length < 256 ∧ ∀ x ∈ items, x.1.length = 64 ∧ Short x.2
  | step v c challenges _ => v.Sized ∧ c < 256 ∧ challenges.length = 52 * c
end Sight
/-- The label of a pad and the input of a tag. -/
def padLabel (kid d : Bytes) (kind i a b : ℕ) : Bytes := kid ++ d ++ le 1 kind ++ le 1 i ++ le 1 a ++ le 1 b
def tagInput (d : Bytes) (i j kind : ℕ) (key : Bytes) : Bytes := d ++ le 1 i ++ le 1 j ++ le 1 kind ++ key

/-- **One name, one view,** or two of the strings hashed along the two views collide. -/
def Binds : Prop := ∀ v v' : Sight, v.Sized → v'.Sized → v.tag = v'.tag → v = v' ∨ ∃ x ∈ v.inputs, ∃ y ∈ v'.inputs, x ≠ y ∧ x.value = y.value

/-- **Pads and tags read these labels, and each label fixes its fields.** -/
def Labels : Prop := (∀ layer kid d kind i j l, padsOf layer kid d kind i j l = prf layer "frazil/pad" (padLabel kid d kind i (min j l) (max j l))) ∧
  (∀ h (o : Opened) kind i l, o.pads h kind i l = padsOf (Opened.layer h l) (bytes h.share.group.kid.val) o.tale.d kind i h.keys.me.val l) ∧
  (∀ d i j kind key, tagOf d i j kind key = read (oracle "frazil-robust/tag" (tagInput d i j kind key)) 0 16) ∧
  ∀ (kid kid' d d' x x' : Bytes) (u u' i i' a a' b b' : ℕ), (∀ y ∈ [kid, kid', d, d'], y.length = 64) → (∀ y ∈ [u, u', i, i', a, a', b, b'], y < 256) →
    (padLabel kid d u i a b = padLabel kid' d' u' i' a' b' → (kid, d, u, i, a, b) = (kid', d', u', i', a', b')) ∧
    (tagInput d i a u x = tagInput d' i' a' u' x' → (d, i, a, u, x) = (d', i', a', u', x'))

/-- **Chains, locks and covers have labels of their own,** apart from those of the digests, pads and tags, and read digest, numbers and whole keys. -/
def Separate : Prop := ∃ a b c e f : String,
  [a, b, c, e, f].Nodup ∧ (∀ x ∈ [a, b, c, e, f], x ∉ ["frazil/attempt", "frazil/list", "frazil/step", "frazil/pad", "frazil/shift", "frazil-robust/tag"]) ∧
  ∀ d i j key x, chainStart d j key = digest a (d ++ le 1 j ++ key) ∧ chainKept d key = digest b (d ++ key) ∧ chainRejected d key = digest c (d ++ key) ∧
    locked d i j key x = under (oracle e (d ++ le 1 i ++ le 1 j ++ key)) x ∧ wrapped d i key x = under (oracle f (d ++ le 1 i ++ key)) x

variable [X : Ext]
/-- **A list holds the name of its view.** List names the key and μ of the approval, the signers, the coin and the items, each attempt by the d_a that
the party holds. Each step adds its count, the new challenges and the reply. -/
def Tracked : Prop := ∀ aes, (∀ (M N : Memory) b x, Robust M.holder.share.group.profile → (begins aes b).run M = .ok (.ok x, N) →
    ∃ A ∈ M.word, ∃ o, N.lists = M.lists ++ [o] ∧
      let v := Sight.list (bytes A.key.1.val) o.tale.signers (bytes A.mu.val) o.coin
        (o.positions.map fun y => ((M.shelf.attempt y.1).elim [] (bytes ·.1.d.val), y.2))
      v.Sized ∧ o.tale.d = v.tag) ∧
  ∀ h m (o : Opened) (v : Sight) c reply y, o.positions.length ≤ 16 → v.Sized → o.tale.d = v.tag → o.step aes h m c reply = some (.ok y) →
    let u := v.step c ((y.2.1.picks.drop o.picks.length).flatMap fun t => t.ct ++ le 4 t.offset) reply
    u.Sized ∧ y.2.1.tale.d = u.tag

omit X in
/-- **The laws on the calls outside the crates can be met,** for each function in place of AES-256. The premises of Outside on streams are not met here. -/
def SoundMet : Prop := Words64 → ∀ aes, ∃ X : Ext, Sound aes ∧ Batch.Aligns X.toFrazil.toSeedEngine

omit X in
/-- Digests and labels. -/
def Named : Prop := Binds ∧ Labels ∧ Separate ∧ (∀ [Ext], Tracked) ∧ SoundMet

end Refine.FrazilRobust
