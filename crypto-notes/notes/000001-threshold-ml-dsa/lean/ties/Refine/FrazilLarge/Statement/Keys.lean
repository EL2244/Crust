import Refine.FrazilLarge.Statement.Profile
import Refine.LargeEngine.Statement.Setup
import Refine.Frazil.Statement.Keys
import Rust.FrazilLarge.Funs.Lib
/-! # The group, the vectors and the stored share

Sections 1 and 7 of specs/frazil-large.md. -/
noncomputable section
namespace Refine.FrazilLarge
open Aeneas Aeneas.Std Aeneas.Std.WP Rust frazil_large Refine.SeedEngine Refine.LargeEngine Classical
open frazil_large.profile (Profile)
open frazil_large.key (Group Share Vectors)
open large_engine.base (Ring Planes)
open large_engine.keys (Keys)
open seed_engine (Abort)
open Common (Bytes)
open Fips204 (Rq ml65 real expandA)
open Refine.Mldsa (vq AllRed IsMatrix used matrixOf read)
open Refine.Frazil (publicKey)

/-- Words have 64 bits, and the hash functions of moulin-core are the standard ones. -/
structure Real (X : frazil.Ext) : Prop where
  words : Words64
  hashes : X.toMoulinCore = Refine.MoulinCore.Keccak.standard

/-! ## Planes -/
/-- The values that planes hold, and planes of these sizes in shape. -/
def seen (ρ : Ring) {Self : Type} {ty : UScalarTy} (x : Planes Self (UScalar ty)) : Grid :=
  ⟨x.planes.val, x.count.val, fun c i => lane ρ ((x.data.val.drop (c * wordsFor ρ x.count.val)).take (wordsFor ρ x.count.val)) i⟩
def Shaped (ρ : Ring) {Self : Type} {ty : UScalarTy} (x : Planes Self (UScalar ty)) (planes count : ℕ) : Prop :=
  Holds ρ x (seen ρ x) ∧ x.planes.val = planes ∧ x.count.val = count

/-! ## The group -/
/-- ρ, the transform of A, and A. -/
def rho (g : Group) : Bytes := (bytes g.pk.val).take 32
def hat (g : Group) : Vector (Vector Rq 5) 6 := matrixOf ml65 real used (rho g)
def matrix (g : Group) : Common.Mat := Fips204.toMat (hat g)
/-- A group holds a row, t, the public key of ρ and t, its hash tr, and the matrix of ExpandA with zeros in its spare cells. -/
structure FitGroup (g : Group) : Prop where
  row : Listed g.profile
  t : AllRed g.t.val 6
  pk : g.pk.val.length = 1952 ∧ bytes g.pk.val = publicKey (rho g) (vq g.t.val 6)
  tr : bytes g.tr.val = real.h (bytes g.pk.val) 64
  matrix : expandA ml65 real used (rho g) = some (hat g) ∧ IsMatrix g.a (hat g)
  spare : ∀ r < (8 : ℕ), ∀ s < (7 : ℕ), 6 ≤ r ∨ 5 ≤ s → (g.a.rows.val[r]!).val[s]! = Array.repeat 256#usize 0#u32
/-- The profile, the set-up, kid, ρ and t, in 4,581 bytes. -/
def groupBytes (g : Group) : Bytes :=
  profileBytes g.profile ++ bytes g.setup.val ++ bytes g.kid.val ++ rho g ++ pack 23 (g.t.val.flatMap (nats ·.val))
/-- μ, for a context of at most 255 bytes. -/
def muOf (g : Group) (ctx M : Bytes) : Option Bytes :=
  if ctx.length ≤ 255 then some (real.h (bytes g.tr.val ++ (le 1 0 ++ le 1 ctx.length ++ ctx ++ M)) 64) else none

/-! ## The share -/
/-- The points of s modulo 2^17, of Γ, and of the turns or of s₁. -/
structure FitVectors (p : Profile) (v : Vectors) : Prop where
  ring : Shaped .Small v.ring 8 (if p.absent then 704 else 2816) ∧ ∀ x ∈ v.ring.data.val, x.val < 2 ^ 17
  gamma : Shaped .Wide v.gamma 8 128
  turns : Shaped .Q v.turns 1 1280
def vectorBytes (v : Vectors) : Bytes :=
  (seen .Small v.ring).bytes .Small 17 ++ (seen .Wide v.gamma).bytes .Wide 64 ++ (seen .Q v.turns).bytes .Q 23
structure FitShare (sh : Share) : Prop where
  group : FitGroup sh.group
  me : sh.me.val < sh.group.profile.terms.n.val
  vectors : FitVectors sh.group.profile sh.vectors
/-- The stored form. -/
def storedShare (sh : Share) : Bytes :=
  groupBytes sh.group ++ le 1 sh.me.val ++ bytes sh.own.val ++ bytes sh.keys.val ++ vectorBytes sh.vectors
/-- The keys have the terms and the form of the profile. -/
def Serves (k : Keys) (p : Profile) : Prop := k.terms = p.terms ∧ (k.groups.val ≠ [] ↔ p.groups)
/-- The digest of a share and of the keys on which it is made. -/
def keysDigest (sh : Share) (k : Keys) : Bytes :=
  digest "frazil-large/keys" (groupBytes sh.group ++ le 1 sh.me.val ++ bytes sh.own.val ++ vectorBytes sh.vectors ++ storedKeys k)
def MadeOn (sh : Share) (k : Keys) : Prop :=
  Serves k sh.group.profile ∧ k.«name» = sh.group.setup ∧ k.me = sh.me ∧ bytes sh.keys.val = keysDigest sh k
/-- The digest of the stored keys. -/
def keptOf (k : Keys) : Bytes := digest "frazil-large/stored" (storedKeys k)
/-- The digest of the holders in k is that of these ML-KEM keys, one for each holder, in this order. -/
def Recorded (k : Keys) (kems : List Bytes) : Prop := kems.length = k.terms.n.val ∧ holdersDigest kems = some (bytes k.holders.val)
/-- sh is the new share with this group and these vectors on the keys k. -/
def IsNew (g : Group) (k : Keys) (v : Vectors) (fresh : Bytes) (sh : Share) : Prop :=
  sh.group = g ∧ sh.me = k.me ∧ sh.vectors = v ∧ bytes sh.keys.val = keysDigest sh k ∧
    bytes sh.own.val = read (oracle "frazil-large/own" (fresh ++ bytes g.kid.val ++ le 1 k.me.val ++ vectorBytes v ++ keptOf k)) 0 32

/-! ## Claims -/
/-- **Groups.** new gives the one group with these fields, unless ExpandA runs out of bytes. decode returns on all bytes. -/
def Groups : Prop := Words64 →
  (∀ p (names : Array Digest 2#usize) (ρ : Array U8 32#usize) t, Listed p → AllRed t.val 6 → Group.new p names ρ t ⦃ r => match r with
    | some g => FitGroup g ∧ g.profile = p ∧ [g.setup, g.kid] = names.val ∧ rho g = bytes ρ.val ∧ g.t = t
    | none => expandA ml65 real used (bytes ρ.val) = none ⦄) ∧
  (∀ g : Group, Group.impl.profile g = .ok g.profile ∧ Group.impl.kid g = .ok g.kid ∧ Group.impl.tr g = .ok g.tr ∧
    Group.parts g = .ok (g.setup, g.a) ∧ Group.impl.pk g ⦃ r => r.val = g.pk.val ⦄ ∧ key.Group.Insts.CoreCloneClone.clone g = .ok g ∧
    (FitGroup g → Group.encode g ⦃ r => bytes r.val = groupBytes g ∧ r.val.length = 4581 ⦄)) ∧
  (∀ g g', FitGroup g → FitGroup g' → groupBytes g = groupBytes g' → g = g') ∧
  ∀ b : Slice U8, Group.decode b ⦃ r => match r with
    | .Ok g => FitGroup g ∧ groupBytes g = bytes b.val
    | .Err e => (¬ ∃ g, FitGroup g ∧ groupBytes g = bytes b.val) ∧
        e = if b.val.length = 4581 ∧ ¬ ∃ p, Listed p ∧ profileBytes p = (bytes b.val).take 5 then .Order else .Malformed ⦄

/-- **Vectors and shares.** The readers return on all bytes, and a stored form names one share. -/
def Shares : Prop := Words64 →
  (∀ ρ {Self ty} (x : Planes Self (UScalar ty)) g, Holds ρ x g → Shaped ρ x g.planes g.count) ∧
  (∀ p v (out : alloc.vec.Vec U8), FitVectors p v → out.val.length < 2 ^ 50 →
    Vectors.put v out ⦃ r => bytes r.val = bytes out.val ++ vectorBytes v ⦄) ∧
  (∀ p (b : Slice U8), Vectors.take p b ⦃ r => match r with
    | .Ok v => FitVectors p v ∧ vectorBytes v = bytes b.val
    | .Err e => e = .Malformed ∧ ¬ ∃ v, FitVectors p v ∧ vectorBytes v = bytes b.val ⦄) ∧
  (∀ p v v', FitVectors p v → FitVectors p v' → vectorBytes v = vectorBytes v' → v = v') ∧
  (∀ p k, Profile.fits p k ⦃ r => (r = true ↔ Serves k p) ⦄) ∧
  (∀ g k v (fresh : Array U8 32#usize), FitGroup g → LargeEngine.Fit k → FitVectors g.profile v → Share.new g k v fresh ⦃ IsNew g k v (bytes fresh.val) ⦄) ∧
  (∀ sh, Share.impl.group sh = .ok sh.group ∧ Share.parts sh = .ok (sh.me, sh.own, sh.vectors)) ∧
  (∀ sh, FitShare sh → Share.encode sh ⦃ r => bytes r.val.val = storedShare sh ⦄ ∧ Share.stored_bytes sh ⦃ r => r.val = (storedShare sh).length ⦄ ∧
    ∀ k, LargeEngine.Fit k → Share.fits sh k ⦃ r => (r = true ↔ MadeOn sh k) ⦄) ∧
  (∀ sh sh', FitShare sh → FitShare sh' → storedShare sh = storedShare sh' → sh = sh') ∧
  ∀ b : Slice U8, Share.decode b ⦃ r => match r with
    | .Ok sh => FitShare sh ∧ storedShare sh = bytes b.val
    | .Err e => (¬ ∃ sh, FitShare sh ∧ storedShare sh = bytes b.val) ∧
        e = if 4678 ≤ b.val.length ∧ ¬ ∃ p, Listed p ∧ profileBytes p = (bytes b.val).take 5 then .Order else .Malformed ⦄

end Refine.FrazilLarge
