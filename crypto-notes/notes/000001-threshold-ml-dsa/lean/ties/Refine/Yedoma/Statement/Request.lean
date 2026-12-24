import Refine.Yedoma.Statement.Key
import Refine.Yedoma.Statement.Pool
import Rust.YedomaEngine.Funs.Party
/-! # The request of a run, and what all know of an attempt

Section 6 of specs/yedoma.md up to the name of a run. -/
noncomputable section
namespace Refine.Yedoma
open Aeneas Aeneas.Std Aeneas.Std.WP Rust yedoma Classical
open _root_.seed_engine (Abort)
open Refine.SeedEngine (Matches Words64 digest)
open Fips204 (real)
open Common (Bytes)

/-- The online parties, the approvers, μ, the digest of the formatted message, the name of an earlier run whose round of approval
serves, and the attempts and gates. -/
structure Request where (online approvers : U32) (mu message : Tag) (approved : Option Tag) (attempts gates : List Name)
/-- The 66 bytes that name an item in a hash. -/
def Name.full (x : Name) : Bytes := bytes x.batch.val ++ le 2 x.index
namespace Request
def of (r : sign.Request) : Request :=
  ⟨r.online, r.approvers, r.mu, r.message, r.approved, r.attempts.val.map .of, r.gates.val.map .of⟩
variable (r : Request)
/-- The bytes of its Start. -/
def start : Bytes := le 1 0 ++ le 4 r.online.val ++ le 4 r.approvers.val ++ le 1 r.approved.isSome.toNat ++ bytes r.mu.val ++
  bytes r.message.val ++ le 1 r.attempts.length ++ le 1 r.gates.length ++ (r.attempts ++ r.gates).flatMap Name.short
/-- g₀, the name of the run under a key and a set-up. -/
def runName (kid setup : Tag) : Bytes := digest "seed-engine/run" (bytes kid.val ++ bytes setup.val ++ le 4 r.online.val ++
  le 4 r.approvers.val ++ bytes r.mu.val ++ bytes r.message.val ++ le 1 r.approved.isSome.toNat ++ le 1 r.attempts.length ++
  le 1 r.gates.length ++ bytes (r.approved.getD (tagOf [])).val ++ (r.attempts ++ r.gates).flatMap Name.full)
end Request

/-- The part of a Start before its names: the request with no names, whether it names a kept approval, and the counts. -/
structure Head where (request : Request) (kept : Bool) (attempts gates : ℕ)
def Head.of (h : sign.Head) : Head := ⟨.of h.request, h.kept, h.counts.1.val, h.counts.2.val⟩
/-- It is refused on another length, and on a flag or counts out of range. -/
def Head.decode (b : Bytes) : Except Abort Head :=
  let count := b[138]!.val
  let gates := b[139]!.val
  if 0 < gates ∧ gates ≤ count ∧ count ≤ 16 ∧ b[9]!.val ≤ 1 ∧ b.length = 140 + 10 * (count + gates) then
    .ok ⟨⟨word32 (number ((b.drop 1).take 4)), word32 (number ((b.drop 5).take 4)), tagOf (b.drop 10), tagOf (b.drop 74), none, [], []⟩,
      b[9]!.val = 1, count, gates⟩
  else .error .Malformed

/-- The kinds of parts by their numbers: the low part, K and F. -/
def partKind : ℕ → profile.Kind | 0 => .Low | 1 => .Kept | _ => .Fresh
/-- What all know of an attempt: the name of its batch, the indexes of its parts, the slots of their bits, and the slots of the residues
of K and of F. -/
structure Facts where (rid : Tag) (index bits : List ℕ) (long : ℕ × ℕ)
namespace Facts
def of (x : sign.Facts) : Facts := ⟨x.rid, nats x.index.val, nats x.bits.val, (nats x.long.val)[0]!, (nats x.long.val)[1]!⟩
variable (x : Facts)
/-- The slots of the test of a part whose residues lie in slot s. -/
def heldIn (p : Profile) (part s : ℕ) : List ℕ := (List.range (shape (partKind part)).slots).filter fun j => p.shortSlot x.index[part]! j = s
/-- The slots in which Low and Release have parts, rising. -/
def slots : List ℕ := (List.range (max x.long.1 x.long.2 + 1)).filter fun s => s = 0 ∨ s = x.long.1 ∨ s = x.long.2
end Facts

/-- μ and the digest of the formatted message, for a context of at most 255 bytes. -/
def digests (G : Group) (ctx message : Bytes) : Option (Tag × Tag) :=
  let M := le 1 0 ++ le 1 ctx.length ++ ctx ++ message
  if ctx.length ≤ 255 then some (tagOf (real.h (G.tr ++ M) 64), tagOf (digest "yedoma/message" M)) else none
/-- The caller's approval of a message under one key. -/
structure Approval where (kid tr mu message : Tag)
def Approval.of (a : party.Approval) : Approval := ⟨a.kid, a.tr, a.mu, a.message⟩

/-- **The calls on requests.** The head of a Start is read on all bytes. -/
def OnRequests : Prop := Words64 →
  (∀ b : Slice U8, sign.Head.of b ⦃ r => Matches (Head.of · = ·) r (Head.decode (bytes b.val)) ⦄) ∧
  (∀ x : sign.Request, x.attempts.val.length < lanes → x.gates.val.length < lanes →
    sign.Request.start x ⦃ r => bytes r.val = (Request.of x).start ⦄ ∧
    ∀ kid setup, sign.Request.name x kid setup ⦃ r => bytes r.val = (Request.of x).runName kid setup ⦄) ∧
  (∀ total i count : Usize, total.val < lanes → i.val ≤ count.val → count.val < lanes →
    sign.cut total i count ⦃ r => r.val = cut total.val i.val count.val ⦄) ∧
  (∀ x : sign.Facts, sign.Facts.slots x ⦃ r => nats r.val = (Facts.of x).slots ⦄ ∧
    ∀ (c : profile.Profile) (part s : Usize), (Profile.of c).Valid → part.val < 3 → (Facts.of x).index[part.val]! < 2 ^ 32 →
      sign.Facts.held_in x c part s ⦃ r => nats r.val = (Facts.of x).heldIn (.of c) part.val s.val ⦄) ∧
  ∀ g G, IsGroup g G → ∀ ctx message : Slice U8,
    party.digests g ctx message ⦃ r => r = digests G (bytes ctx.val) (bytes message.val) ⦄ ∧
    party.Approval.new g ctx message ⦃ r =>
      r.map Approval.of = (digests G (bytes ctx.val) (bytes message.val)).map fun x => ⟨G.kid, tagOf G.tr, x.1, x.2⟩ ⦄

end Refine.Yedoma
