import Refine.Yedoma.Statement.Items
import Refine.Mldsa.Statement.Samplers
import Refine.SeedEngine.Statement.Sealed
/-! # The public part of a key, and a holder's share

Section 2 of specs/yedoma.md, with the stored forms, and the salts of section 10. -/
noncomputable section
namespace Refine.Yedoma
open Aeneas Aeneas.Std Aeneas.Std.WP Rust yedoma Classical
open _root_.seed_engine (keys.Keys keys.Origin keys.Report keys.Terms name.Salt Abort)
open Refine.SeedEngine (Matches Words64 orElse pack split unpackQ digest Either originBytes)
open Refine.SeedEngine.Seal (delta saltAt)
open Refine.Mldsa (used matrixOf IsMatrix)
open Fips204 (ml65 real Rq expandA pkEncode power2Round)
open Common (Bytes q)

/-- The first 64 bytes as a digest. -/
def tagOf (b : Bytes) : Tag := arr 64#usize (fix 64 b)
/-- The words of some polynomials, end to end, and n polynomials from such a list. -/
def flat (v : List Mldsa.Poly) : List ℕ := v.flatMap (nats ·.val)
def polys (n : ℕ) (l : List ℕ) : Vector Rq n := .ofFn fun i => .ofFn fun j => (l[256 * i.val + j.val]! : ℕ)

/-- The profile, the digest of the holders, the name of the key, ρ and all of t. -/
structure Group where (profile : Profile) (holders kid : Tag) (rho : Bytes) (t : List ℕ)
namespace Group
def of (g : key.Group) : Group := ⟨.of g.profile, g.holders, g.kid, (bytes g.pk.val).take 32, flat g.t.val⟩
variable (G : Group)
/-- The matrix, the encoded public key and its hash. -/
def A : Vector (Vector Rq 5) 6 := matrixOf ml65 real used G.rho
def pk : Bytes := pkEncode ml65 G.rho ((polys 6 G.t).map (·.map fun x => (power2Round x).1))
def tr : Bytes := real.h G.pk 64
/-- ExpandA ends within its bound. -/
def Expands : Prop := (expandA ml65 real used G.rho).isSome
def Formed : Prop := G.profile.Valid ∧ G.rho.length = 32 ∧ Residues q 1536 G.t ∧ G.Expands
def bytes : Bytes := G.profile.bytes ++ Rust.bytes G.holders.val ++ Rust.bytes G.kid.val ++ G.rho ++ pack 23 G.t
def decode (b : Bytes) : Except Abort Group :=
  if b.length ≠ 4584 then .error .Malformed else do
    let p ← Profile.decode (b.take 8)
    let t ← orElse .Malformed (unpackQ 1536 (b.drop 168))
    let G : Group := ⟨p, tagOf (b.drop 8), tagOf (b.drop 72), (b.drop 136).take 32, t⟩
    if G.Expands then pure G else .error .Malformed
end Group
/-- The value of the code holds the key, the hash and the matrix that ρ and t give, with zeros outside the matrix. -/
structure GroupSound (g : key.Group) : Prop where
  parts : (Group.of g).rho.length = 32 ∧ Residues q 1536 (Group.of g).t ∧ (Group.of g).Expands
  key : bytes g.pk.val = (Group.of g).pk ∧ bytes g.tr.val = (Group.of g).tr
  matrix : IsMatrix g.a (Group.of g).A ∧ ∀ r < (8 : ℕ), ∀ s < (7 : ℕ), 6 ≤ r ∨ 5 ≤ s → (g.a.rows.val[r]!).val[s]! = Array.repeat 256#usize 0#u32
def IsGroup (g : key.Group) (G : Group) : Prop := GroupSound g ∧ Group.of g = G

/-- The group, the holder's number, its points modulo q in slot 0 and modulo p in each slot, the origin of the shares, and the digest of all
these and of the keys that it admits. -/
structure Share where (group : Group) (me : ℕ) (long : List ℕ) (short : List (List ℕ)) (origin : keys.Origin) (setup : Tag)
/-- The one origin with these bytes. -/
def originOf (b : Bytes) : Except Abort keys.Origin := if h : ∃ o, originBytes o = b then .ok h.choose else .error .Malformed
namespace Share
def of (s : key.Share) : Share := ⟨.of s.group, s.me.val, nats s.long.val, s.short.val.map (nats ·.val), s.origin, s.setup⟩
variable (s : Share)
def Formed : Prop := s.group.Formed ∧ s.me < s.group.profile.n ∧ Residues q 2816 s.long ∧ s.short.length = s.group.profile.slots ∧
  ∀ l ∈ s.short, Residues 1021 2816 l
/-- The bytes of the vectors, the stored form before its digest, and the stored form. -/
def vectors : Bytes := pack 23 s.long ++ s.short.flatMap (pack 10)
def body : Bytes := s.group.bytes ++ le 1 s.me ++ s.vectors ++ originBytes s.origin
def bytes : Bytes := s.body ++ Rust.bytes s.setup.val
/-- The digest of the share and of the digest that ends the stored form of keys. -/
def bound (last : Bytes) : Bytes := digest "yedoma/keys" (s.body ++ last)
/-- The share with this origin, which admits the keys whose stored form ends with these bytes. -/
def bind (o : keys.Origin) (last : Bytes) : Share := { s with origin := o, setup := tagOf (bound { s with origin := o } last) }
/-- The share with these vectors, which has admitted no keys. -/
def ofVectors (G : Group) (me : ℕ) (b : Bytes) : Except Abort Share :=
  let long := split 23 2816 (number b)
  let short := (List.range G.profile.slots).map fun i => split 10 2816 (number (b.drop (352 * (23 + 10 * i))))
  if me < G.profile.n ∧ b.length = 352 * (23 + 10 * G.profile.slots) ∧ (∀ x ∈ long, x < q) ∧ ∀ l ∈ short, ∀ x ∈ l, x < 1021
  then .ok ⟨G, me, long, short, .Run, tagOf []⟩ else .error .Malformed
def decode (b : Bytes) : Except Abort Share :=
  if b.length < 4714 then .error .Malformed else do
    let s ← ofVectors (← Group.decode (b.take 4584)) b[4584]!.val ((b.drop 4585).take (b.length - 4714))
    let origin ← originOf ((b.drop (b.length - 129)).take 65)
    pure { s with origin, setup := tagOf (b.drop (b.length - 64)) }
/-- The keys have the holders, the degree, the slots and the own number of the share, and are sealed just if its profile is. -/
def Matches (k : keys.Keys) : Prop :=
  s.group.profile.Fits k.terms ∧ k.terms.holders = s.group.holders ∧ k.me.val = s.me ∧ s.group.profile.Kind k
/-- The digest is that of the share and of these keys. -/
def Fits (k : keys.Keys) : Prop := s.Matches k ∧ Rust.bytes s.setup.val = s.bound (delta k)
/-- A report names the key, its hash, the profile, the holders, the set-up and both origins. -/
def Reports (k : keys.Keys) (r : keys.Report) : Prop := r.kid = s.group.kid ∧ Rust.bytes r.tr.val = s.group.tr ∧
  Rust.bytes r.profile.val = s.group.profile.bytes ∧ r.holders = k.terms.holders ∧ r.setup = k.«name» ∧ r.keys = k.origin ∧ r.shares = s.origin
end Share
def IsShare (x : key.Share) (s : Share) : Prop := GroupSound x.group ∧ Share.of x = s ∧ s.Formed

/-- The terms hold the digest of these strings, one of 1,568 bytes for each holder, as the engine forms it. Nothing else of an ML-KEM key is tested. -/
def Serve (t : keys.Terms) (kems : List Bytes) : Prop :=
  kems.length = t.n.val ∧ (∀ x ∈ kems, x.length = 1568) ∧ bytes t.holders.val = digest "seed-engine/holders" kems.flatten
/-- The digest that names the holder of a public key as an origin. -/
def keyName (key : Bytes) : Tag := tagOf (digest "seed-engine/origin" key)
/-- The keys come from the dealer with this public key, or from a run if there is none, and serve the holders of these ML-KEM keys. -/
def Recorded (k : keys.Keys) (dealer : Option Bytes) (kems : List Bytes) : Prop :=
  k.origin = dealer.elim .Run (fun key => .Dealt (keyName key)) ∧ Serve k.terms kems
/-- The caller's list has under 2^31 strings, each of under 2^32 bytes. -/
def FewKeys (kems : Slice (alloc.vec.Vec U8)) : Prop := kems.val.length < 2 ^ 31 ∧ ∀ x ∈ kems.val, x.val.length < 2 ^ 32
/-- The bytes of a dealer's key, if there is one. -/
def keyBytes (dealer : Option (Slice U8)) : Option Bytes := dealer.map (bytes ·.val)

/-- The set-up that a salt on plain keys names. On fresh bytes that are all zero the first bit of the name is flipped, so no request fits. -/
def saltSetup (k : keys.Keys) (fresh : Bytes) : Tag :=
  if fresh = .replicate 64 0 then k.«name».set 0#usize (k.«name».val[0]! ^^^ 1#u8) else k.«name»
/-- The salt at the count of sealed keys, under the name of a key and a digest of its share, and the keys with the next count. Order on
plain keys and at the last count of a number. -/
def sealedSalt (k : keys.Keys) (kid share : Tag) (fresh : Bytes) : Except Abort (name.Salt × keys.Keys) :=
  match k.«seal».filter fun s => s.drawn.val % 2 ^ 32 ≠ 2 ^ 32 - 1 with
  | none => .error .Order
  | some s => .ok (⟨kid, k.«name», tagOf (saltAt k s (bytes kid.val) (bytes share.val) fresh), some ⟨s.print⟩⟩,
      { k with «seal» := some { s with drawn := ⟨.ofNat _ (s.drawn.val + 1)⟩ } })

/-- **The calls on groups.** decode returns on all bytes, and undoes encode. -/
def OnGroups : Prop := Words64 →
  (∀ c holders kid (rho : Array U8 32#usize) (t : Array Mldsa.Poly 6#usize), Residues q 1536 (flat t.val) →
    let G : Group := ⟨.of c, holders, kid, bytes rho.val, flat t.val⟩
    key.Group.new c holders kid rho t ⦃ r => Option.Rel IsGroup r (if G.Expands then some G else none) ⦄) ∧
  (∀ g, GroupSound g → key.Group.encode g ⦃ r => bytes r.val = (Group.of g).bytes ⦄) ∧
  (∀ b : Slice U8, key.Group.decode b ⦃ r => Matches (fun g G => IsGroup g G ∧ G.Formed) r (Group.decode (bytes b.val)) ⦄) ∧
  ∀ G : Group, G.Formed → Group.decode G.bytes = .ok G

/-- **The calls on shares.** decode returns on all bytes, and undoes encode. A report is formed on plain or sealed keys that fit, and on no others. -/
def OnShares : Prop := Words64 →
  (∀ b : Slice U8, key.Share.decode b ⦃ r => Matches IsShare r (Share.decode (bytes b.val)) ⦄) ∧
  (∀ s : Share, s.Formed → Share.decode s.bytes = .ok s) ∧
  ∀ x s, IsShare x s → key.Share.encode x ⦃ r => bytes r.val.val = s.bytes ⦄ ∧ key.Share.stored_bytes x ⦃ r => r.val = s.bytes.length ⦄ ∧
    key.Share.impl.group x ⦃ g => IsGroup g s.group ⦄ ∧ key.Share.impl.me x ⦃ j => j.val = s.me ⦄ ∧
    ∀ k, Either k → key.Share.fits x k ⦃ r => (r = true ↔ s.Fits k) ⦄ ∧
      key.Share.report x k ⦃ r => (r.isSome ↔ s.Fits k) ∧ ∀ y ∈ r, s.Reports k y ⦄

end Refine.Yedoma
