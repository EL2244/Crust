import Refine.NunatakCores.Statement.Profile
import Refine.Mldsa.Statement.Samplers
import Refine.SeedEngine.Statement.Sealed
import Rust.NunatakCores.Funs.Key
/-! # The group and the stored share

Section 2 of specs/nunatak-cores.md, with the own key of section 9. The specification reads the fields of a group and of a share as numbers, bytes and elements. -/
noncomputable section
namespace Refine.NunatakCores
open Aeneas Aeneas.Std Aeneas.Std.WP Rust nunatak_cores Refine.SeedEngine Classical
open nunatak_cores.key (Group Share)
open seed_engine (Abort)
open Common (Bytes)
open Fips204 (Rq ml65 real expandA pkEncode power2Round)
open Refine.Mldsa (vq AllRed IsMatrix used matrixOf read)

/-- ⟨a, b⟩_s, for transforms: the values of the eleven polynomials in slot s as coefficients. -/
def slotF (a : Vector Rq 5) (b : Vector Rq 6) (s : ℕ) : F := fOf ((a.toList ++ b.toList).map fun p => (p[s]!).val)
/-- ⟨8 a, -16 b⟩_s. -/
def scaledF (a : Vector Rq 5) (b : Vector Rq 6) (s : ℕ) : F := slotF (a.map (·.map (8 * ·))) (b.map (·.map (-16 * ·))) s

/-- Polynomials at 23 bits a coefficient, and elements of F and of K at 32 bytes each. -/
def polyBytes (v : List Mldsa.Poly) : Bytes := v.flatMap fun a => pack 23 (nats a.val)
def bytesF (v : List seed_engine.fq.F) : Bytes := (elsF v).flatMap fBytes
def bytesK (v : List seed_engine.k.K) : Bytes := (elsK v).flatMap kBytes

/-! ## The group -/
/-- ρ, t and A. -/
def rho (g : Group) : Bytes := (bytes g.pk.val).take 32
def tOf (g : Group) : Vector Rq 6 := vq g.t.val 6
def matrix (g : Group) : Vector (Vector Rq 5) 6 := matrixOf ml65 real used (rho g)
/-- The public key of ρ and t. -/
def publicKey (ρ : Bytes) (t : Vector Rq 6) : Bytes := pkEncode ml65 ρ (t.map (·.map fun x => (power2Round x).1))
/-- A group holds a row, t, the public key of ρ and t, its hash tr, and the matrix of ExpandA with zeros in its spare cells. -/
structure FitGroup (g : Group) : Prop where
  row : Row g.profile
  t : AllRed g.t.val 6
  pk : g.pk.val.length = 1952 ∧ bytes g.pk.val = publicKey (rho g) (tOf g)
  tr : bytes g.tr.val = real.h (bytes g.pk.val) 64
  matrix : expandA ml65 real used (rho g) = some (matrix g) ∧ IsMatrix g.a (matrix g)
  spare : ∀ r < (8 : ℕ), ∀ s < (7 : ℕ), 6 ≤ r ∨ 5 ≤ s → (g.a.rows.val[r]!).val[s]! = Array.repeat 256#usize 0#u32
/-- The profile, the holders, a name in the place of kid, ρ and t. -/
def groupWith (g : Group) (kid : Bytes) : Bytes := profileBytes g.profile ++ bytes g.holders.val ++ kid ++ rho g ++ polyBytes g.t.val
def groupBytes (g : Group) : Bytes := groupWith g (bytes g.kid.val)
/-- The first four bytes name a row. -/
def NamesRow (b : Bytes) : Prop := ∃ p, Row p ∧ profileBytes p = b.take 4

/-! ## The share -/
/-- The elements of a tag key over K. -/
def allWords (p : profile.Profile) : ℕ := words p p.slots.val
/-- The lengths and ranges of a share. -/
structure FitShare (sh : Share) : Prop where
  group : FitGroup sh.group
  me : sh.me.val < sh.group.profile.n.val
  s1 : sh.s1.val.length = 5 ∧ AllRed sh.s1.val 5
  s2 : sh.s2.val.length = 6 ∧ AllRed sh.s2.val 6
  tag : sh.tag.val.length = 256 ∧ RedF sh.tag.val
  bitTag : sh.bit_tag.val.length = allWords sh.group.profile
  tags : sh.tags.val.length = 256 * sh.group.profile.n.val ∧ RedF sh.tags.val
  bitTags : sh.bit_tags.val.length = sh.group.profile.n.val * allWords sh.group.profile
  sigmas : sh.sigmas.val.length = 256 * sh.group.profile.n.val ∧ RedF sh.sigmas.val
/-- The points of s₁ and s₂, the own tag keys, and the points of all K_v, K'_v and σ_v. -/
def vectors (sh : Share) : Bytes := polyBytes sh.s1.val ++ polyBytes sh.s2.val ++ bytesF sh.tag.val ++ bytesK sh.bit_tag.val ++
  bytesF sh.tags.val ++ bytesK sh.bit_tags.val ++ bytesF sh.sigmas.val
def vectorBytes (p : profile.Profile) : ℕ := 11 * 736 + 32 * (256 + allWords p) + 32 * p.n.val * (512 + allWords p)
/-- The stored form but for its last digest. -/
def front (sh : Share) : Bytes := groupBytes sh.group ++ le 1 sh.me.val ++ bytes sh.own.val ++ vectors sh ++ originBytes sh.origin
/-- The stored form ends with the digest that the share keeps. -/
def storedShare (sh : Share) : Bytes := front sh ++ bytes sh.setup.val
/-- The bytes hold this share. -/
def Holds (b : Bytes) (sh : Share) : Prop := FitShare sh ∧ b = storedShare sh
/-- k_j, from 32 fresh bytes. -/
def ownKey (fresh kid : Bytes) (j : ℕ) (vectors : Bytes) : Bytes := read (oracle "nunatak-cores/own" (fresh ++ kid ++ le 1 j ++ vectors)) 0 32
/-- k_j in the sealed form: the own key of the engine on the digest of group and vectors. Plain keys give none. -/
def sealedOwn (sh : Share) (k : seed_engine.keys.Keys) : Option Bytes := k.«seal».map fun s =>
  short (bytes s.key.val) "seed-engine/own" (Seal.who k ++ digest "nunatak-cores/share" (groupBytes sh.group ++ vectors sh))
/-- The digest of the rest of a stored share and of the digest d that ends the stored form of its keys. -/
def boundOf (sh : Share) (d : Bytes) : Bytes := digest "nunatak-cores/keys" (front sh ++ d)
/-- The keys have the holders, the degree, the slots and the own number of the share, and are sealed just if its profile is. -/
def Suits (sh : Share) (k : seed_engine.keys.Keys) : Prop :=
  Serves k.terms sh.group.profile ∧ k.terms.holders = sh.group.holders ∧ k.me = sh.me ∧ sh.group.profile.sealed = k.«seal».isSome
/-- The terms hold the digest of these ML-KEM keys, one for each holder. -/
def Lists (t : seed_engine.keys.Terms) (kems : Slice (alloc.vec.Vec U8)) : Prop :=
  kems.val.length = t.n.val ∧ (∀ x ∈ kems.val, x.val.length = 1568) ∧
    bytes t.holders.val = digest "seed-engine/holders" (kems.val.map (bytes ·.val)).flatten
/-- The keys name as origin the digest of this public key, or a run if there is none, and their terms hold the digest of these ML-KEM keys. -/
def OnRecord (k : seed_engine.keys.Keys) (dealer : Option (Slice U8)) (kems : Slice (alloc.vec.Vec U8)) : Prop :=
  (match dealer with
    | none => k.origin = .Run
    | some key => ∃ d, k.origin = .Dealt d ∧ bytes d.val = digest "seed-engine/origin" (bytes key.val)) ∧ Lists k.terms kems
/-- The caller's list has under 2^31 strings, each of under 2^32 bytes. -/
def FewKeys (kems : Slice (alloc.vec.Vec U8)) : Prop := kems.val.length < 2 ^ 31 ∧ ∀ x ∈ kems.val, x.val.length < 2 ^ 32
/-- The share has admitted these keys. -/
def HasAdmitted (sh : Share) (k : seed_engine.keys.Keys) : Prop := Suits sh k ∧ bytes sh.setup.val = boundOf sh (Seal.delta k)

/-! ## Claims -/
/-- **Slots of transforms.** -/
def OnSlots : Prop := ∀ a b : Slice Mldsa.Poly, AllRed a.val 5 → AllRed b.val 6 →
  (∀ s : Usize, s.val < 256 → key.slot a b s ⦃ r => IsF r (slotF (vq a.val 5) (vq b.val 6) s.val) ⦄) ∧
  key.scaled a b ⦃ r => RedF r.val ∧ elsF r.val = (List.range 256).map (scaledF (vq a.val 5) (vq b.val 6)) ⦄

/-- **Groups.** new gives the group of ρ and t unless ExpandA runs out of bytes. decode returns on all bytes. It gives the one group
that has these bytes, and else refuses, with Order if 4,580 bytes name no row. -/
def Groups : Prop := Words64 →
  (∀ p holders kid (ρ : Array U8 32#usize) (t : Array Mldsa.Poly 6#usize), Row p → AllRed t.val 6 → Group.new p holders kid ρ t ⦃ r => match r with
    | some g => FitGroup g ∧ g.profile = p ∧ g.holders = holders ∧ g.kid = kid ∧ rho g = bytes ρ.val ∧ g.t = t
    | none => expandA ml65 real used (bytes ρ.val) = none ⦄) ∧
  (∀ g, FitGroup g → Group.encode g ⦃ r => bytes r.val = groupBytes g ⦄ ∧ (groupBytes g).length = 4580) ∧
  (∀ g g', FitGroup g → FitGroup g' → groupBytes g = groupBytes g' → g = g') ∧
  ∀ b : Slice U8, Group.decode b ⦃ r => match r with
    | .Ok g => FitGroup g ∧ groupBytes g = bytes b.val
    | .Err e => e = (if b.val.length = 4580 ∧ ¬ NamesRow (bytes b.val) then .Order else .Malformed) ∧
        ¬ ∃ g, FitGroup g ∧ groupBytes g = bytes b.val ⦄

/-- **Stored shares.** encode gives the stored form. decode returns on all bytes. It gives the one share that
the bytes hold, and else refuses, with Order if 4,742 bytes or more name no row. -/
def Shares : Prop := Words64 →
  (∀ sh, FitShare sh → Share.encode sh ⦃ r => bytes r.val.val = storedShare sh ⦄ ∧
    Share.stored_bytes sh ⦃ r => r.val = (storedShare sh).length ⦄) ∧
  (∀ b sh sh', Holds b sh → Holds b sh' → sh = sh') ∧
  ∀ b : Slice U8, Share.decode b ⦃ r => match r with
    | .Ok sh => Holds (bytes b.val) sh
    | .Err e => e = (if 4742 ≤ b.val.length ∧ ¬ NamesRow (bytes b.val) then .Order else .Malformed) ∧
        ¬ ∃ sh, Holds (bytes b.val) sh ⦄

/-- **Admitted keys.** A share fits the keys that suit it and give the digest that it keeps. bind sets the origin and this digest, and
changes nothing else. derive_own sets the own key alone, and refuses plain keys. A report names the key, the holders, the set-up and both origins, and only keys that fit have one. That a share
admits keys once is not claimed. It rests on take and finish as the only callers of bind, on an authenticated store and on no collision. -/
def AdmitsKeys : Prop := Words64 → ∀ sh : Share, FitShare sh →
  (∀ o (d : Slice U8), Share.bind sh o d ⦃ sh' =>
    sh' = { sh with origin := o, setup := sh'.setup } ∧ bytes sh'.setup.val = boundOf sh' (bytes d.val) ⦄) ∧
  (∀ k, Share.derive_own sh k ⦃ r sh' => match sealedOwn sh k with
    | none => r = .Err .Order ∧ sh' = sh
    | some x => r = .Ok () ∧ sh' = { sh with own := sh'.own } ∧ bytes sh'.own.val = x ⦄) ∧
  ∀ k, Either k → Share.fits sh k ⦃ r => (r = true ↔ HasAdmitted sh k) ⦄ ∧
    Share.report sh k ⦃ r => match r with
      | some x => HasAdmitted sh k ∧ x.kid = sh.group.kid ∧ x.tr = sh.group.tr ∧ bytes x.profile.val = profileBytes sh.group.profile ∧
          x.holders = sh.group.holders ∧ x.setup = k.«name» ∧ x.keys = k.origin ∧ x.shares = sh.origin
      | none => ¬ HasAdmitted sh k ⦄

/-- **Records.** The two tests against the caller's record return with these verdicts. -/
def Records : Prop := Words64 → ∀ kems, FewKeys kems →
  (∀ t, key.lists t kems ⦃ r => (r = true ↔ Lists t kems) ⦄) ∧ ∀ k dealer, key.recorded k dealer kems ⦃ r => (r = true ↔ OnRecord k dealer kems) ⦄

end Refine.NunatakCores
