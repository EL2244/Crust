import Refine.RangeKeys.Statement.Claims
/-!
# The judge of a complaint, the key in the process, and lengths for a host

A reader that did not relay a complaint judges it on its own group, from fields of any source. Judges ties the call to the tests
of round 4 of the specification, and Agrees to the verdict of the party that complains. Bridge.Passes gives the verdict on an honest
dealing. That fields which pass both signatures are the dealer's own rests on the signature schemes and the hashes, and has no
claim here.
-/
noncomputable section
namespace Refine.RangeKeys
open Aeneas Aeneas.Std Result Common Rust range_keys Classical
open Refine.Nilas (label terms setNo)
variable (O : Spec.Oracles) (g : Spec.Group)

namespace Spec
structure Complaint where
  (shape : Shape) (terms : Terms) (lives : Bytes) (dealer sender : ℕ) (keys signature header sl parcel seed : Bytes)
namespace Complaint
variable (x : Complaint)
/-- The numbers are two places of the list, the shape is in range, and each field has its length. -/
def Sized : Prop := x.dealer ∈ g.parties ∧ x.sender ∈ g.parties ∧ x.dealer ≠ x.sender ∧ x.shape.Fits g ∧
  x.terms.free.length ≤ 255 ∧ x.lives.length = 64 * g.n ∧ x.keys.length = 64 * g.n ∧ x.signature.length = g.sigLen ∧
  x.header.length = g.headerLen ∧ x.sl.length = 7219 ∧ x.parcel.length = parcelLen g x.shape x.dealer x.sender
/-- The name of the session, which the judge forms on its own group. -/
def sid : Bytes := sessionId O g x.shape x.terms x.lives
/-- The key at the dealer's place signed a join for this session. -/
def Joined : Prop := g.Signed O x.dealer "range-keys/join" (joinDig O (x.sid O g) x.dealer x.keys) x.signature
/-- The life at this place sealed the header, the parcel gives the sender's leaf with the key of the seed, and the points fail. -/
def Fails : Prop := Sealed O (x.sid O g) x.dealer (cut x.lives (64 * (x.dealer - 1)) 64) x.header x.sl ∧
  cut x.header (128 + 64 * (x.sender - 1)) 64 = leaf O (keyDig O (O.kemKey x.seed)) x.parcel ∧
  ¬ (receive O g x.shape (x.sid O g) x.dealer x.sender x.header x.parcel (O.decaps x.seed (x.parcel.take 1568))).toBool
def Convicts : Prop := x.Sized g ∧ x.Joined O g ∧ x.Fails O g
end Complaint
end Spec
open Spec

def complaintOf (x : judge.Complaint) : Complaint := ⟨shapeOf x.shape, terms x.terms, bytes x.lives.val, x.dealer.val, x.sender.val,
  bytes x.keys.val, bytes x.signature.val, bytes x.header.val, bytes x.«seal».val, bytes x.parcel.val, bytes x.seed.val⟩

/-- **The judge** returns on all fields, and convicts exactly on these tests. -/
def Judges : Prop := ∀ O g [X : Ext] (grp : shape.Group), Under X O grp g → ∀ x,
  judge.Complaint.convicts x grp ⦃ b => b = true ↔ (complaintOf x).Convicts O g ⦄
/-- **The judge and the party.** Let the sender z stand in the session that the fields name, with this life of the dealer, this
seed and the digest of its key. On a signed join, and with digests cms that the header names, the judge convicts exactly if z
complains when it is shown header, seal, digests and parcel. -/
def Agrees : Prop := ∀ O g (x : Complaint) (z : Dealt) (cms : Bytes), g.Ok → x.Sized g → x.Joined O g →
  z.session.sid = x.sid O g → z.session.shape = x.shape → z.session.links.me = x.sender →
  z.once[x.dealer - 1]! = cut x.lives (64 * (x.dealer - 1)) 64 → z.seeds[x.dealer - 1]! = x.seed →
  cut z.keys (64 * (x.dealer - 1)) 64 = keyDig O (O.kemKey x.seed) → cms.length = 64 * x.shape.lots g →
  x.header.take 64 = dig O "range-keys/digests" cms →
  (x.Convicts O g ↔ z.verdict O g x.dealer (x.header ++ x.sl ++ cms ++ x.parcel) = .complaint)

/-- **The key in the process** is the key of its seed, and signs on request under no context of a join or a vouch. -/
def Guards : Prop := ∀ O [X : Ext], Runs X O →
  (∀ s (seed : A32), keygen.Identity.from_seed s seed ⦃ r =>
    r.map (fun k => ((identityOf k).pub, (identityOf k).sec)) = O.keygen (setNo s) (fixed 32 seed.val) ∧ ∀ k ∈ r, k.set = s ⦄) ∧
  ∀ k, keygen.Identity.public_key k ⦃ p => bytes p.val = (identityOf k).pub ⦄ ∧ ∀ (ctx M : Slice U8) (rnd : A32),
    keygen.Identity.sign k ctx M rnd ⦃ r => Replies id r
      (if bytes ctx.val ∈ ["range-keys/join", "range-keys/vouch", "nilas/vouch", "nilas-87/vouch"].map label ∨ 255 < ctx.val.length
      then .error .Identity else (O.sign (identityOf k).set (identityOf k).sec (Nilas.formatted (bytes ctx.val) (bytes M.val))
        (fixed 32 rnd.val)).elim (.error .Identity) .ok) ⦄

/-- **Lengths.** On a shape in range they are given for all numbers. Above N nobody reads a stream. -/
def AllNumbers : Prop := ∀ grp g, GroupIs grp g → ∀ sh (i l : Usize), (shapeOf sh).Fits g →
  let len := if i.val ≤ g.n ∧ l.val ≤ g.n then parcelLen g (shapeOf sh) i.val l.val else 1568 + packedLen ((shapeOf sh).values g)
  shape.Group.streams grp i l ⦃ b => b = true ↔ i.val ≤ g.n ∧ l.val ≤ g.n ∧ g.Streams i.val l.val ⦄ ∧
  deal.parcel_len grp sh i l ⦃ n => n.val = len ⦄ ∧
  keygen.shown_len grp sh i l ⦃ n => n.val = g.headerLen + 7219 + 64 * (shapeOf sh).lots g + len ⦄

end Refine.RangeKeys
