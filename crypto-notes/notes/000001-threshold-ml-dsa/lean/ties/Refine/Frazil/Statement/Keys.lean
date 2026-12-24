import Refine.Frazil.Statement.Families
import Refine.SeedEngine.Statement.Sealed
import Refine.SeedEngine.Statement.Wide
import Refine.Mldsa.Statement.Samplers
import Refine.MoulinCore.Statement.Standard
import Fips204.Statement.Model
import Rust.Frazil.Funs.Key
/-! # The group, the stored share and the layer keys

Sections 2 and 11 of specs/frazil.md, with sections 2 and 3 of specs/moulin-on-coverings.md. -/
noncomputable section
namespace Refine.Frazil
open Aeneas Aeneas.Std Aeneas.Std.WP Rust frazil Refine.SeedEngine Classical
open frazil.profile (Profile)
open frazil.key (Group Share)
open seed_engine (Abort)
open Common (Bytes Mat)
open Fips204 (Rq ml65 real expandA pkEncode power2Round)
open Refine.Mldsa (vq AllRed IsMatrix used matrixOf read)
open Refine.SeedEngine.Large (P RedP)

/-- Words have 64 bits, the calls on AES compute the cipher aes, and the hash functions of moulin-core are the standard ones. -/
structure Real (X : Ext) (aes : Cipher) : Prop where
  words : Words64
  cipher : Aes X.toSeedEngine aes
  hashes : X.toMoulinCore = Refine.MoulinCore.Keccak.standard

/-! ## The group -/
/-- ρ, t, the transform of A, and A. -/
def rho (g : Group) : Bytes := (bytes g.pk.val).take 32
def tOf (g : Group) : Vector Rq 6 := vq g.t.val 6
def hat (g : Group) : Vector (Vector Rq 5) 6 := matrixOf ml65 real used (rho g)
def matrix (g : Group) : Mat := Fips204.toMat (hat g)
/-- The public key of ρ and t. -/
def publicKey (ρ : Bytes) (t : Vector Rq 6) : Bytes := pkEncode ml65 ρ (t.map (·.map fun x => (power2Round x).1))
/-- A group holds a row of the kind R, t, the public key of ρ and t, its hash tr, and the matrix of ExpandA with zeros in its spare
cells. -/
structure GroupOn (R : Profile → Prop) (g : Group) : Prop where
  row : R g.profile
  t : AllRed g.t.val 6
  pk : g.pk.val.length = 1952 ∧ bytes g.pk.val = publicKey (rho g) (tOf g)
  tr : bytes g.tr.val = real.h (bytes g.pk.val) 64
  matrix : expandA ml65 real used (rho g) = some (hat g) ∧ IsMatrix g.a (hat g)
  spare : ∀ r < (8 : ℕ), ∀ s < (7 : ℕ), 6 ≤ r ∨ 5 ≤ s → (g.a.rows.val[r]!).val[s]! = Array.repeat 256#usize 0#u32
abbrev FitGroup := GroupOn Listed
/-- A row of either text or of the robust form, with no signers, as readers give it. -/
def Read (p : Profile) : Prop := Tabled p ∧ p.signers.val = 0 ∧ namedSet p = 0
/-- The profile, the holders, the set-up, kid, ρ and t, in 4,645 bytes. -/
def groupBytes (g : Group) : Bytes := profileBytes g.profile ++ bytes g.holders.val ++ bytes g.setup.val ++ bytes g.kid.val ++ rho g ++
  pack 23 (g.t.val.flatMap (nats ·.val))

/-! ## The share -/
/-- The lengths and ranges of the vectors: points of s₁ in each lane (with fixed signers at 0), planes of the key in each slot, and points of g₀ Γ. -/
structure FitVectors (p : Profile) (lane : List (alloc.vec.Vec U32)) (ring : List (alloc.vec.Vec U64)) (gamma : List U64) : Prop where
  lane : lane.length = storedLanes p ∧ ∀ v ∈ lane, v.val.length = 1280 ∧ Red v.val
  ring : ring.length = p.slots.val ∧ ∀ v ∈ ring, v.val.length = deg p * 2816 ∧ Under (heldBits p) v.val
  gamma : gamma.length = 128 ∧ RedP gamma
structure ShareOn (R : Profile → Prop) (sh : Share) : Prop where
  group : GroupOn R sh.group
  me : sh.me.val < sh.group.profile.n.val
  vectors : FitVectors sh.group.profile sh.lanes.val sh.ring.val sh.gamma.val
abbrev FitShare := ShareOn Listed
def vectorBytes (sh : Share) : Bytes := (sh.lanes.val.flatMap fun v => pack 23 (nats v.val)) ++
  (sh.ring.val.flatMap fun v => pack (heldBits sh.group.profile) (nats v.val)) ++ pack 49 (nats sh.gamma.val)
/-- The stored form. -/
def storedShare (sh : Share) : Bytes :=
  groupBytes sh.group ++ le 1 sh.me.val ++ bytes sh.own.val ++ bytes sh.keys.val ++ vectorBytes sh
/-- Plain keys on all sets or on a family, or sealed keys on all sets. -/
def EitherBy (on : Option seed_engine.family.Family) (k : seed_engine.keys.Keys) : Prop := FitBy on k ∨ on = none ∧ Either k
/-- What stands for keys in a digest: their stored form, or δ if they are sealed. -/
def keptOf (k : seed_engine.keys.Keys) : Bytes := if k.«seal».isSome then Seal.delta k else stored k
def keysInput (sh : Share) (k : seed_engine.keys.Keys) : Bytes :=
  groupBytes sh.group ++ le 1 k.me.val ++ bytes sh.own.val ++ vectorBytes sh ++ keptOf k
/-- The digest of a share and of the keys on which it is made. -/
def keysDigest (sh : Share) (k : seed_engine.keys.Keys) : Bytes := digest "frazil/keys" (keysInput sh k)
/-- These are the keys on which the share was made, and the digest is that of the share. A sealed profile takes sealed keys, and zeros
stand for its own key. -/
def MadeOn (sh : Share) (k : seed_engine.keys.Keys) : Prop := Serves k.terms sh.group.profile ∧ k.terms.holders = sh.group.holders ∧
  k.«name» = sh.group.setup ∧ k.me = sh.me ∧ bytes sh.keys.val = keysDigest sh k ∧
  (Guarded sh.group.profile ↔ k.«seal».isSome) ∧ (k.«seal».isSome → bytes sh.own.val = List.replicate 32 0)
/-- σ, and on sealed keys σ with the own key k_j. -/
def shareDigest (sh : Share) : Bytes := digest "frazil/share" (groupBytes sh.group ++ le 1 sh.me.val ++ vectorBytes sh)
def ownOf (sh : Share) (k : seed_engine.keys.Keys) : Option (Bytes × Bytes) := k.«seal».map fun s =>
  (shareDigest sh, short (bytes s.key.val) "seed-engine/own" (Seal.who k ++ shareDigest sh))
def ownBytes (x : sealed.Own) : Bytes × Bytes := (bytes x.digest.val, bytes x.key.val)
/-- The own key that a new share stores. -/
def drawnOwn (sh : Share) (fresh : Bytes) : Bytes := if Guarded sh.group.profile then List.replicate 32 0
  else read (oracle "frazil/own" (fresh ++ bytes sh.group.kid.val ++ le 1 sh.me.val ++ vectorBytes sh)) 0 32
/-- The layer keys k'. The place of the holder itself has zeros. -/
def layerKeys (k : seed_engine.keys.Keys) (kid : Bytes) : List Bytes :=
  (List.range k.terms.n.val).map fun l => if l = k.me.val then List.replicate 32 0 else read (tape k l "frazil/layer" kid) 0 32

/-! ## Claims -/
variable [X : Ext]
/-- **Groups.** new gives the one group with these fields, unless ExpandA runs out of bytes. Four calls read the fields that callers cannot
write. decode returns on all bytes. -/
def Groups : Prop := Words64 →
  (∀ p (names : Array (Array U8 64#usize) 3#usize) (ρ : Array U8 32#usize) t, Tabled p → AllRed t.val 6 → Group.new p names ρ t ⦃ r =>
    match r with
    | some g => GroupOn Tabled g ∧ g.profile = p ∧ [g.holders, g.setup, g.kid] = names.val ∧ rho g = bytes ρ.val ∧ g.t = t
    | none => expandA ml65 real used (bytes ρ.val) = none ⦄) ∧
  (∀ g, GroupOn Tabled g → Group.encode g ⦃ r => bytes r.val = groupBytes g ∧ r.val.length = 4645 ⦄) ∧
  (∀ g g', GroupOn Read g → GroupOn Read g' → groupBytes g = groupBytes g' → g = g') ∧
  (∀ g : Group, Group.impl.pk g = .ok g.pk.deref ∧ Group.impl.t g = .ok g.t ∧ Group.matrix g = .ok g.a ∧ Group.impl.tr g = .ok g.tr) ∧
  ∀ b : Slice U8, Group.decode b ⦃ r => match r with
    | .Ok g => GroupOn Read g ∧ groupBytes g = bytes b.val
    | .Err e => (¬ ∃ g, GroupOn Read g ∧ groupBytes g = bytes b.val) ∧
        e = if b.val.length = 4645 ∧ ¬ ∃ p, Read p ∧ profileBytes p = (bytes b.val).take 5 then .Order else .Malformed ⦄

/-- **Shares.** decode returns on all bytes. It reads no fill bit, and lengths and ranges of the vectors leave none. Keys lie on all sets
or on a family, and fits tests the first 32 bytes of its digest against those that the crate stores. Among shares with no signers named, one digest serves one share
and one stored form of keys (one δ, if they are sealed), or its two inputs collide. -/
def Shares : Prop := Words64 →
  (∀ g on k lane ring gamma (fresh : Array U8 32#usize), GroupOn Tabled g → EitherBy on k → Serves k.terms g.profile →
    FitVectors g.profile lane.val ring.val gamma.val → Share.new g k (lane, ring, gamma) fresh ⦃ sh =>
      ShareOn Tabled sh ∧ sh.group = g ∧ sh.me = k.me ∧ sh.lanes = lane ∧ sh.ring = ring ∧ sh.gamma = gamma ∧ bytes sh.keys.val = keysDigest sh k ∧
      bytes sh.own.val = drawnOwn sh (bytes fresh.val) ⦄) ∧
  (∀ sh, ShareOn Tabled sh → Share.encode sh ⦃ r => bytes r.val.val = storedShare sh ⦄ ∧
    Share.stored_bytes sh ⦃ r => r.val = (storedShare sh).length ⦄ ∧
    (∀ on k, EitherBy on k → Share.fits sh k ⦃ r => (r = true ↔ OnFamily k sh.group.profile ∧ MadeOn sh k) ⦄) ∧
    Share.digest sh ⦃ r => bytes r.val.val = shareDigest sh ⦄ ∧ ∀ k, sealed.own sh k ⦃ r => r.map ownBytes = ownOf sh k ⦄) ∧
  (∀ p k, Either k → (OnFamily k p ↔ p.seeds = .All ∧ Serves k.terms p)) ∧
  (∀ sh sh', ShareOn Read sh → ShareOn Read sh' → storedShare sh = storedShare sh' → sh = sh') ∧
  (∀ sh, Share.impl.group sh = .ok sh.group ∧ Share.impl.me sh = .ok sh.me) ∧
  (∀ b : Slice U8, Share.decode b ⦃ r => match r with
    | .Ok sh => ShareOn Read sh ∧ storedShare sh = bytes b.val
    | .Err e => (¬ ∃ sh, ShareOn Read sh ∧ storedShare sh = bytes b.val) ∧
        e = if 4742 ≤ b.val.length ∧ ¬ ∃ p, Read p ∧ profileBytes p = (bytes b.val).take 5 then .Order else .Malformed ⦄) ∧
  (∀ on k (kid : Array U8 64#usize), EitherBy on k → key.layer k kid ⦃ r => keyList r.val = layerKeys k (bytes kid.val) ⦄) ∧
  ∀ sh sh' k k', ShareOn Read sh → ShareOn Read sh' → MadeOn sh k → MadeOn sh' k' → sh.keys = sh'.keys →
    sh = sh' ∧ keptOf k = keptOf k' ∨ keysInput sh k ≠ keysInput sh' k' ∧ keysDigest sh k = keysDigest sh' k'

/-- **Reports.** A holder reports on keys that fit its share alone, and names a run as the origin of the shares. -/
def Reports : Prop := Words64 → ∀ sh on k, ShareOn Tabled sh → EitherBy on k → Share.report sh k ⦃ r => match r with
  | some x => OnFamily k sh.group.profile ∧ MadeOn sh k ∧ x.kid = sh.group.kid ∧ x.tr = sh.group.tr ∧
      bytes x.profile.val = profileBytes sh.group.profile ∧ x.holders = sh.group.holders ∧ x.setup = sh.group.setup ∧ x.keys = k.origin ∧
      x.shares = .Run
  | none => ¬ (OnFamily k sh.group.profile ∧ MadeOn sh k) ⦄

end Refine.Frazil
