import Refine.Serac.Statement.Profile
import Refine.NunatakCores.Statement.Keys
import Refine.SeedEngine.Statement.Prime
import MoulinCores.Statement.Numbers
import Rust.Serac.Funs.Key
/-! # The group, the stored share and the key test

Section 2 of specs/serac.md, with the own key of section 10. The key test and Γ are those of the model MoulinCores. -/
noncomputable section
namespace Refine.Serac
open Aeneas Aeneas.Std Aeneas.Std.WP Rust serac Refine.SeedEngine Classical
open serac.key (Group Share)
open Refine.NunatakCores (polyBytes bytesF bytesK publicKey deg Serves)
open seed_engine (Abort)
open Common (Bytes)
open Common.Negacyclic (mul conj)
open Fips204 (Rq ml65 real expandA)
open Refine.Mldsa (vq AllRed IsMatrix used matrixOf read SignedPoly)
open _root_.MoulinCores (cross sideSquares KeyTest)

/-! ## The group -/
/-- ρ, t and A. -/
def rho (g : Group) : Bytes := (bytes g.pk.val).take 32
def tOf (g : Group) : Vector Rq 6 := vq g.t.val 6
def matrix (g : Group) : Vector (Vector Rq 5) 6 := matrixOf ml65 real used (rho g)
/-- A group holds a row, t, the public key of ρ and t, its hash tr, and the matrix of ExpandA with zeros in its spare cells. -/
structure FitGroup (g : Group) : Prop where
  row : Row g.profile
  t : AllRed g.t.val 6
  pk : g.pk.val.length = 1952 ∧ bytes g.pk.val = publicKey (rho g) (tOf g)
  tr : bytes g.tr.val = real.h (bytes g.pk.val) 64
  matrix : expandA ml65 real used (rho g) = some (matrix g) ∧ IsMatrix g.a (matrix g)
  spare : ∀ r < (8 : ℕ), ∀ s < (7 : ℕ), 6 ≤ r ∨ 5 ≤ s → (g.a.rows.val[r]!).val[s]! = Array.repeat 256#usize 0#u32
/-- The profile, the holders, the set-up, kid, ρ and t. -/
def groupBytes (g : Group) : Bytes :=
  profileBytes g.profile ++ bytes g.holders.val ++ bytes g.setup.val ++ bytes g.kid.val ++ rho g ++ polyBytes g.t.val
/-- The first five bytes name a row and the version. -/
def NamesRow (b : Bytes) : Prop := ∃ p, Row p ∧ profileBytes p = b.take 5

/-! ## The share -/
/-- The holders that have tag keys: all in the first kind, and none in the second. -/
def tagged (p : profile.Profile) : ℕ := if p.kind = .First then N p else 0
/-- The lengths and ranges of a share. -/
structure FitShare (sh : Share) : Prop where
  group : FitGroup sh.group
  me : sh.me.val < N sh.group.profile
  s1 : sh.s1.val.length = 5 ∧ AllRed sh.s1.val 5
  s2 : sh.s2.val.length = 6 ∧ AllRed sh.s2.val 6
  ring : sh.ring.val.length = slots sh.group.profile ∧
    ∀ v ∈ sh.ring.val, v.val.length = deg sh.group.profile.cores * 1280 ∧ Under 17 v.val
  gamma : sh.gamma.val.length = 128 ∧ RedP sh.gamma.val
  tag : sh.tag.1.val.length = min 1 (tagged sh.group.profile) * 256 ∧ RedF sh.tag.1.val ∧
    sh.tag.2.val.length = min 1 (tagged sh.group.profile) * 24
  tags : sh.tags.1.val.length = tagged sh.group.profile * 256 ∧ RedF sh.tags.1.val ∧ sh.tags.2.val.length = tagged sh.group.profile * 24
  sigmas : sh.sigmas.val.length = tagged sh.group.profile * 256 ∧ RedF sh.sigmas.val
/-- The points of s₁ and s₂, of s₁ modulo 2^17 slot by slot and of Γ, the own tag keys, and the points of all K_v, K'_v and σ_v. -/
def vectors (sh : Share) : Bytes := polyBytes sh.s1.val ++ polyBytes sh.s2.val ++ sh.ring.val.flatMap (fun v => pack 17 (nats v.val)) ++
  pack 49 (nats sh.gamma.val) ++ bytesF sh.tag.1.val ++ bytesK sh.tag.2.val ++ bytesF sh.tags.1.val ++ bytesK sh.tags.2.val ++
  bytesF sh.sigmas.val
def vectorBytes (p : profile.Profile) : ℕ :=
  11 * 736 + slots p * (deg p.cores * 2720) + 784 + 32 * (min 1 (tagged p) * 280 + tagged p * 536)
/-- The stored form without its digest, and with it. -/
def shareBody (sh : Share) : Bytes := groupBytes sh.group ++ le 1 sh.me.val ++ bytes sh.own.val ++ vectors sh ++ originBytes sh.origin
def storedShare (sh : Share) : Bytes := shareBody sh ++ bytes sh.keys.val
/-- k_j, from 32 fresh bytes. -/
def ownKey (fresh : Bytes) (sh : Share) : Bytes :=
  read (oracle "serac/own" (fresh ++ bytes sh.group.kid.val ++ le 1 sh.me.val ++ vectors sh)) 0 32
/-- k_j in the sealed form: the own key of the engine on the digest of group, number and vectors. Plain keys give none. -/
def sealedOwn (sh : Share) (k : seed_engine.keys.Keys) : Option Bytes := k.«seal».map fun s =>
  short (bytes s.key.val) "seed-engine/own" (Seal.who k ++ digest "serac/own-of" (groupBytes sh.group ++ le 1 sh.me.val ++ vectors sh))
/-- kid, where the sealed form puts it first in an input. -/
def sealedKid (g : Group) : Option Bytes := if g.profile.sealed then some (bytes g.kid.val) else none
/-- The digest of the rest of the stored share and of the digest that ends the stored keys. -/
def boundOf (sh : Share) (last : Bytes) : Bytes := digest "serac/keys" (shareBody sh ++ last)
/-- The keys have the terms, the name and the own number of the share, and are sealed just if its profile is. -/
def Suits (sh : Share) (k : seed_engine.keys.Keys) : Prop :=
  Serves k.terms sh.group.profile.cores ∧ k.terms.holders = sh.group.holders ∧ k.«name» = sh.group.setup ∧ k.me = sh.me ∧
    sh.group.profile.sealed = k.«seal».isSome
/-- The share has admitted these keys, and its digest is that of the share as it stands. -/
def HasAdmitted (sh : Share) (k : seed_engine.keys.Keys) : Prop := Suits sh k ∧ bytes sh.keys.val = boundOf sh (Seal.delta k)
/-- What the holder reports of its key. -/
def IsReport (sh : Share) (k : seed_engine.keys.Keys) (r : seed_engine.keys.Report) : Prop :=
  r.kid = sh.group.kid ∧ r.tr = sh.group.tr ∧ bytes r.profile.val = profileBytes sh.group.profile ∧ r.holders = k.terms.holders ∧
  r.setup = k.«name» ∧ r.keys = k.origin ∧ r.shares = sh.origin

/-! ## Γ -/
/-- The coefficients of one polynomial, and of five end to end. -/
def coeffs (a : SignedPoly) : Fin 256 → ℤ := fun i => (a.val[i.val]!).val
def flat (v : List SignedPoly) : Fin (5 * 256) → ℤ := fun i => ((v[i.val / 256]!).val[i.val % 256]!).val
/-- The words hold the coefficients 0 to 127 of a. -/
def IsHalf (r : Array I64 128#usize) (a : Fin 256 → ℤ) : Prop := ∀ i : Fin 256, i.val < 128 → (r.val[i.val]!).val = a i

/-! ## Claims -/
/-- **Groups.** new gives the group of ρ and t unless ExpandA runs out of bytes. decode returns on all bytes. It gives the one group
that has these bytes, and else refuses, with Order if 4,645 bytes name no row or another version. -/
def Groups : Prop := Words64 →
  (∀ p (names : Array (Array U8 64#usize) 3#usize) (ρ : Array U8 32#usize) (t : Array Mldsa.Poly 6#usize), Row p → AllRed t.val 6 →
    Group.new p names ρ t ⦃ r => match r with
    | some g => FitGroup g ∧ g.profile = p ∧ [g.holders, g.setup, g.kid] = names.val ∧ rho g = bytes ρ.val ∧ g.t = t
    | none => expandA ml65 real used (bytes ρ.val) = none ⦄) ∧
  (∀ g, FitGroup g → Group.encode g ⦃ r => bytes r.val = groupBytes g ⦄ ∧ (groupBytes g).length = 4645) ∧
  (∀ g g', FitGroup g → FitGroup g' → groupBytes g = groupBytes g' → g = g') ∧
  ∀ b : Slice U8, Group.decode b ⦃ r => match r with
    | .Ok g => FitGroup g ∧ groupBytes g = bytes b.val
    | .Err e => e = (if b.val.length = 4645 ∧ ¬ NamesRow (bytes b.val) then .Order else .Malformed) ∧
        ¬ ∃ g, FitGroup g ∧ groupBytes g = bytes b.val ⦄

/-- **Vectors.** of_vectors returns on all bytes, with the share that has them as its vectors, the origin of a run, and zeros for own key and digest, or with
Malformed if no share that fits has them under the given group and number.
draw_own and derive_own change the own key alone, and derive_own changes nothing on plain keys. -/
def Vectors : Prop := Words64 →
  (∀ p, Row p → key.tagged p ⦃ r => r.val = tagged p ⦄ ∧ key.vector_bytes p ⦃ r => r.val = vectorBytes p ⦄) ∧
  (∀ sh, FitShare sh → (vectors sh).length = vectorBytes sh.group.profile ∧
    (∀ out : alloc.vec.Vec U8, out.val.length < 2 ^ 59 → Share.put_vectors sh out ⦃ r => bytes r.val = bytes out.val ++ vectors sh ⦄) ∧
    (∀ k, sealed.Share.derive_own sh k ⦃ r => r = { sh with own := r.own } ∧ bytes r.own.val = (sealedOwn sh k).getD (bytes sh.own.val) ⦄) ∧
    ∀ fresh, Share.draw_own sh fresh ⦃ r => r = { sh with own := r.own } ∧ bytes r.own.val = ownKey (bytes fresh.val) sh ⦄) ∧
  ∀ g (j : Usize) (b : Slice U8), FitGroup g → Share.of_vectors g j b ⦃ r => match r with
    | .Ok sh => FitShare sh ∧ sh.group = g ∧ sh.me = j ∧ vectors sh = bytes b.val ∧ bytes sh.own.val = List.replicate 32 0 ∧
        sh.origin = .Run ∧ bytes sh.keys.val = List.replicate 64 0
    | .Err e => e = .Malformed ∧ ¬ ∃ sh, FitShare sh ∧ sh.group = g ∧ sh.me = j ∧ vectors sh = bytes b.val ⦄

/-- **Stored shares.** encode gives the stored form. decode returns on all bytes. It gives the one share that has them as its stored
form, and else refuses, with Order if the length passes and the first bytes name no row or another version. -/
def Shares : Prop := Words64 →
  (∀ sh, FitShare sh → Share.encode sh ⦃ r => bytes r.val.val = storedShare sh ⦄ ∧
    Share.stored_bytes sh ⦃ r => r.val = (storedShare sh).length ⦄) ∧
  (∀ sh sh', FitShare sh → FitShare sh' → storedShare sh = storedShare sh' → sh = sh') ∧
  ∀ b : Slice U8, Share.decode b ⦃ r => match r with
    | .Ok sh => FitShare sh ∧ storedShare sh = bytes b.val
    | .Err e => e = (if 4807 ≤ b.val.length ∧ ¬ NamesRow (bytes b.val) then .Order else .Malformed) ∧
        ¬ ∃ sh, FitShare sh ∧ storedShare sh = bytes b.val ⦄

/-- **Admitted keys.** bind sets the origin and the digest alone. A share fits the keys that suit it and whose digest it keeps, and it forms
a report on these alone. As it stands it fits one set of plain keys, and two shares with one digest on the same keys are equal, unless a hash collides.
The digest has no key, so only the caller's store and list of names keep a share from being bound again. -/
def AdmitsKeys : Prop := Words64 → ∀ sh : Share, FitShare sh →
  (∀ o (last : Slice U8), Share.bind sh o last ⦃ r => r = { sh with origin := o, keys := r.keys } ∧ bytes r.keys.val = boundOf r (bytes last.val) ⦄) ∧
  ∀ k, Either k → Share.fits sh k ⦃ r => (r = true ↔ HasAdmitted sh k) ⦄ ∧
    Share.report sh k ⦃ r => (r.isSome ↔ HasAdmitted sh k) ∧ ∀ x ∈ r, IsReport sh k x ⦄ ∧
    (∀ k', Fit k → Fit k' → HasAdmitted sh k → HasAdmitted sh k' → k = k' ∨ sealOf k ≠ sealOf k' ∧ boundOf sh (sealOf k) = boundOf sh (sealOf k') ∨
      storedBody k ≠ storedBody k' ∧ sealOf k = sealOf k') ∧
    ∀ sh', FitShare sh' → HasAdmitted sh k → HasAdmitted sh' k → sh.keys = sh'.keys →
      sh = sh' ∨ shareBody sh ≠ shareBody sh' ∧ boundOf sh (Seal.delta k) = boundOf sh' (Seal.delta k)

/-- **Γ and the key test are the model's,** for coefficients of size at most 4. -/
def Tests : Prop :=
  (∀ v : Slice SignedPoly, (∀ a ∈ v.val, ∀ i, |coeffs a i| ≤ 4) →
    (∀ a, v.val = [a] → key.correlation v ⦃ r => IsHalf r (mul (coeffs a) (conj (coeffs a))) ⦄) ∧
    (v.val.length = 5 → key.correlation v ⦃ r => IsHalf r (cross (flat v.val) (flat v.val)) ⦄)) ∧
  (∀ r a, IsHalf r a → (∀ i, |a i| ≤ 2 ^ 20) → key.spread r ⦃ x => x.val = sideSquares a ⦄) ∧
  ∀ r s, (∀ i, |s i| ≤ 4) → IsHalf r (cross s s) → key.meets r ⦃ x => (x = true ↔ KeyTest s) ⦄

end Refine.Serac
