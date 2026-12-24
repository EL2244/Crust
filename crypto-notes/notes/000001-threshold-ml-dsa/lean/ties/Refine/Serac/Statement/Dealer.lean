import Refine.Serac.Statement.Keys
import Refine.NunatakCores.Statement.Import
import Refine.NunatakCores.Statement.View
import Rust.Serac.Funs.Dealer
import Rust.Serac.Funs.DealerHanded
import Rust.Serac.Funs.DealerHolds
/-! # A dealer's key

The last part of section 2 of specs/serac.md. A draw gives none if the stream holds too few strings that it takes. -/
noncomputable section
namespace Refine.Serac
open Aeneas Aeneas.Std Aeneas.Std.WP Rust serac Refine.SeedEngine Classical
open serac.key (Group Share)
open serac.profile (Profile)
open Refine.NunatakCores (deg byPlace slotF coefficients elementsF valueAt drawnK bodyOf Untorn Lists OnRecord FewKeys)
open Common (Bytes)
open Fips204 (Rq ml65 real expandA matrixVectorNTT ntt intt)
open Refine.Mldsa (used matrixOf read)
open _root_.MoulinCores (cross KeyTest)

/-! ## The dealer -/
/-- 4 less the low four bits of the next byte in which they lie under 9, and the place after this byte. -/
def small (t : Tape) (i : ℕ) : Option (ℤ × ℕ) :=
  if h : ∃ k, (t (i + k)).val % 16 < 9 then some (4 - ((t (i + Nat.find h)).val % 16 : ℕ), i + Nat.find h + 1) else none
def smalls (t : Tape) : ℕ → ℕ → Option (List ℤ × ℕ)
  | 0, i => some ([], i)
  | n + 1, i => (small t i).bind fun a => (smalls t n a.2).map fun b => (a.1 :: b.1, b.2)
/-- s₁ over the integers, s₁ and s₂ modulo q, and t = A s₁ + s₂, from the 2,816 coefficients s. -/
def firstPart (s : List ℤ) : Fin (5 * 256) → ℤ := fun i => s[i.val]!
def keyS1 (s : List ℤ) : Vector Rq 5 := byPlace 5 fun l => (s[l]! : Fq)
def keyS2 (s : List ℤ) : Vector Rq 6 := byPlace 6 fun l => (s[1280 + l]! : Fq)
def keyT (ρ : Bytes) (s : List ℤ) : Vector Rq 6 :=
  Fips204.add ((matrixVectorNTT (matrixOf ml65 real used ρ) ((keyS1 s).map ntt)).map intt) (keyS2 s)
/-- The values at 0 modulo q: the transforms of s₁ and s₂, all K_v and all σ_v. -/
def atZero (s : List ℤ) (tags : List ℕ) : List ℕ :=
  coefficients ((keyS1 s).map ntt) ++ coefficients ((keyS2 s).map ntt) ++ tags ++
    ((elementsF tags).mapIdx fun i K => fCoeffs (K * (slotF (byPlace 5 0) ((keyS2 s).map ntt) (i % 256) * inF (-16)))).flatten

/-- What follows ρ and the salt: all K_v up to place a, all K'_v, the coefficients modulo q up to place b, those over K, those modulo P up to
place c, and those modulo 2^17. -/
structure Coins where
  tags : List ℕ
  a : ℕ
  above : List ℕ
  b : ℕ
  high : List ℕ
  c : ℕ
def draws (p : Profile) (t : Tape) (i : ℕ) : Option Coins := do
  let x ← manyBelowQ t (2816 * tagged p) i
  let y ← manyBelowQ t (f p * (2816 * (1 + 2 * tagged p))) (x.2 + 32 * (24 * tagged p))
  let z ← manyBelowWide t (f p * 128) (y.2 + 32 * (f p * (24 * tagged p)))
  pure ⟨x.1, x.2, y.1, y.2, z.1, z.2⟩
/-- Value i of the vector number v from place c on, with m planes of 1,280 coordinates in three bytes each. -/
def drawnRing (m : ℕ) (t : Tape) (c v i : ℕ) : GR m 17 :=
  along (genG m 17) m fun e => number (read t (c + 3 * ((v * m + e) * 1280 + i)) 3) % 2 ^ 17
/-- Slot a in the Galois ring. -/
def slotRing (p : Profile) (a : ℕ) : GR (deg p.cores) 17 := if a = 0 then 0 else inG _ 17 (N p + a)
/-- The residues of a share in the order of the values at 0. -/
def residuesOf (sh : Share) : List ℕ := (sh.s1.val ++ sh.s2.val).flatMap (nats ·.val) ++ (sh.tags.1.val ++ sh.sigmas.val).flatMap (nats ·.val)
/-- The vectors of holder j. -/
structure DealtShare (s : List ℤ) (t : Tape) (D : Coins) (j : ℕ) (sh : Share) : Prop where
  fit : FitShare sh
  me : sh.me.val = j
  tag : elsF sh.tag.1.val = ((elementsF D.tags).drop (256 * j)).take 256 ∧
    elsK sh.tag.2.val = (List.range (min 1 (tagged sh.group.profile) * 24)).map fun i => drawnK t D.a (24 * j + i)
  residues : let z := atZero s D.tags
    residuesOf sh = z.mapIdx fun i (a : ℕ) => (valueAt (f sh.group.profile) (a : Fq) (fun d => D.above[d * z.length + i]!) (pointQ j)).val
  bits : let p := sh.group.profile; let w := 24 * tagged p
    elsK sh.tags.2.val = (List.range w).map fun i =>
      valueAt (f p) (drawnK t D.a i) (fun d => drawnK t D.b (d * w + i)) (pointE (deg p.cores) j)
  gamma : ∀ i : Fin 256, i.val < 128 → resP sh.gamma.val[i.val]! =
    valueAt (f sh.group.profile) (cross (firstPart s) (firstPart s) i : Fp) (fun d => D.high[d * 128 + i.val]!) (pointP j)
  ring : let p := sh.group.profile; let m := deg p.cores
    ∀ a < slots p, ∀ i < 1280, laneG m 17 1280 (sh.ring.val[a]!).val i =
      valueAt (f p) (s[i]! : GR m 17) (fun d => drawnRing m t D.c (a * f p + d) i) (pointG m 17 j - slotRing p a)
/-- What a holder gets: the group, its number and its vectors. The string that is sent ends with the digest of this body, which has no key. -/
def dealtString (g : Group) (sh : Share) : Bytes := groupBytes g ++ le 1 sh.me.val ++ vectors sh
def sentString (g : Group) (sh : Share) : Bytes := ended "serac/string" (dealtString g sh)

/-- **Dealing.** On a list with FewKeys it refuses a profile that is sealed or no row and given terms that do not serve it or do not list the given ML-KEM keys (Order), then
bytes that are all zero (Malformed), and ends the run (Test) if the key test fails or ExpandA runs out of bytes. Else each holder gets its string,
with the salt in the place of kid. The stream reads the digest d of the dealer. -/
def Deals : Prop := Words64 → ∀ (p : Profile) terms kems (setup d fresh : Array U8 64#usize), FewKeys kems →
  let Ready := Row p ∧ p.sealed = false ∧ NunatakCores.Serves terms p.cores ∧ Lists terms kems
  let Blank := fresh.val = List.replicate 64 0#u8
  (¬ Ready → dealer.deal p terms kems (setup, d) fresh ⦃ r => r = .Err .Order ⦄) ∧
  (Ready → Blank → dealer.deal p terms kems (setup, d) fresh ⦃ r => r = .Err .Malformed ⦄) ∧
  let t := oracle "serac/deal" (bytes fresh.val ++ profileBytes p ++ bytes terms.holders.val ++ bytes setup.val ++ bytes d.val)
  ∀ s i, Ready → ¬ Blank → smalls t 2816 0 = some (s, i) →
    (¬ KeyTest (firstPart s) ∨ expandA ml65 real used (read t i 32) = none → dealer.deal p terms kems (setup, d) fresh ⦃ r => r = .Err .Test ⦄) ∧
    ∀ D, KeyTest (firstPart s) → expandA ml65 real used (read t i 32) ≠ none → draws p t (i + 96) = some D →
      dealer.deal p terms kems (setup, d) fresh ⦃ r => ∃ all g, r = .Ok all ∧ all.val.length = N p ∧
        g.profile = p ∧ g.holders = terms.holders ∧ g.setup = setup ∧ bytes g.kid.val = read t (i + 32) 64 ∧ rho g = read t i 32 ∧
        tOf g = keyT (rho g) s ∧ ∀ j (h : j < all.val.length), ∃ sh : Share, sh.group = g ∧ DealtShare s t D j sh ∧
          bytes all.val[j].val.val = sentString g sh ⦄

/-! ## The holder -/
/-- The kid that the holder forms. -/
def dealtKid (k : dealer.Known) (b : Bytes) : Bytes := digest "serac/dealt" (bytes k.dealer.val ++ b.take 4645)
/-- The caller's profile is plain, and the keys have the origin and the holders of its record. -/
def Meets (k : dealer.Known) (keys : seed_engine.keys.Keys) : Prop :=
  k.profile.sealed = false ∧ OnRecord keys (k.setup.map (·.deref)) k.kems.deref
/-- The body begins with the group g. It names the caller's profile and the holders and the number of the keys, which meet the caller's record. -/
def Begins (b : Bytes) (g : Group) : Prop := 4645 < b.length ∧ FitGroup g ∧ groupBytes g = b.take 4645
def NamesCaller (k : dealer.Known) (keys : seed_engine.keys.Keys) (b : Bytes) (g : Group) : Prop :=
  g.profile = k.profile ∧ Meets k keys ∧ g.holders = keys.terms.holders ∧ (b[4645]!).val = keys.me.val
/-- The body b gives this share, but for its own key, origin and digest. -/
def Brings (k : dealer.Known) (keys : seed_engine.keys.Keys) (b : Bytes) (sh : Share) : Prop := FitShare sh ∧ bytes sh.group.kid.val = dealtKid k b ∧
  ∃ salt, NamesCaller k keys b { sh.group with kid := salt } ∧ b = dealtString { sh.group with kid := salt } sh

/-- **Taking a string.** kid hashes the dealer and the group. On plain and sealed keys on all sets and on keys that name a family, take returns on all bytes, with FewKeys. It
first refuses a string that does not end with its digest (Malformed). It gives the share that the body brings, with k_j, the dealer as its
origin and the keys admitted, unless its kid is stored or the keys do not suit it or name a family. It refuses a body of at most 4,645 bytes with Malformed, and
a longer one with Order if the first bytes
name no row or if the body begins with a group and this names others, the profile is sealed or the keys do not meet the caller's record, then with Used, then with Malformed, and last with
Order if the keys do not suit the share or name a family. -/
def TakesString : Prop := Words64 →
  (∀ d (g : Slice U8), dealer.kid d g ⦃ r => bytes r.val = digest "serac/dealt" (bytes d.val ++ bytes g.val) ⦄) ∧ ∀ (k : dealer.Known) (kids : Slice (Array U8 64#usize)) keys (dealt : Slice U8) (fresh : Array U8 32#usize),
  let b := bodyOf (bytes dealt.val)
  let Old := dealtKid k b ∈ kids.val.map (bytes ·.val)
  Either keys ∨ keys.tag.digest.val ≠ [] → FewKeys k.kems.deref → dealer.take k kids keys dealt fresh ⦃ r =>
    if ¬ Untorn "serac/string" (bytes dealt.val) then r = .Err .Malformed else match r with
    | .Ok sh => Brings k keys b sh ∧ ¬ Old ∧ keys.tag.digest.val = [] ∧ HasAdmitted sh keys ∧ sh.origin = .Dealt k.dealer ∧
        bytes sh.own.val = ownKey (bytes fresh.val) sh
    | .Err e => e = (if 4645 < b.length ∧ ¬ NamesRow b ∨ ∃ g, Begins b g ∧ ¬ NamesCaller k keys b g then .Order
          else if Old ∧ ∃ g, Begins b g then .Used else if ∃ sh, Brings k keys b sh then .Order else .Malformed) ∧
        (Old ∨ ¬ ∃ sh, Brings k keys b sh ∧ Suits sh keys ∧ keys.tag.digest.val = []) ⦄

/-- The body b gives the kid of this share under the dealer d, and holds its number and vectors after the group. -/
def Repeats (d : Array U8 64#usize) (b : Bytes) (sh : Share) : Prop :=
  bytes sh.group.kid.val = digest "serac/dealt" (bytes d.val ++ b.take 4645) ∧ b.drop 4645 = le 1 sh.me.val ++ vectors sh
/-- **A string that comes again.** On a share that fits and on plain and sealed keys on all sets, holds returns on all bytes. It passes just if the string ends with
its digest, the share has admitted the keys, and the body repeats the share under the dealer that the caller names. It reads the group in the body only through kid,
and does not compare the origin of the share with the dealer. It fails on keys that name a family. A body that brings a share repeats it, so the string on which take gave a share passes on this
share, these keys and this dealer. Two bodies that repeat one share are equal, under one dealer, unless their inputs of kid collide. -/
def HoldsString : Prop := Words64 →
  (∀ d (sh : Share) keys (dealt : Slice U8), FitShare sh →
    (Either keys → dealer.holds.holds d sh keys dealt ⦃ r =>
      (r = true ↔ Untorn "serac/string" (bytes dealt.val) ∧ HasAdmitted sh keys ∧ Repeats d (bodyOf (bytes dealt.val)) sh) ⦄) ∧
    (keys.tag.digest.val ≠ [] → dealer.holds.holds d sh keys dealt ⦃ r => r = false ⦄)) ∧
  (∀ k keys b sh, Brings k keys b sh → Repeats k.dealer b sh) ∧
  ∀ d d' b b' sh, Repeats d b sh → Repeats d' b' sh → d' = d ∧ b' = b ∨ bytes d'.val ++ b'.take 4645 ≠ bytes d.val ++ b.take 4645 ∧
    digest "serac/dealt" (bytes d'.val ++ b'.take 4645) = digest "serac/dealt" (bytes d.val ++ b.take 4645)

/-- The digest beside a report. -/
def handedOf (sh : Share) : Bytes := digest "serac/handed" (bytes sh.group.kid.val ++ le 1 sh.me.val ++ vectors sh)
/-- The body b has the number j after a group, and h is the digest of its kid under the dealer d, this number and the rest. -/
def Matched (d : Array U8 64#usize) (b : Bytes) (j : ℕ) (h : Bytes) : Prop := 4645 < b.length ∧ (b[4645]!).val = j ∧
  h = digest "serac/handed" (digest "serac/dealt" (bytes d.val ++ b.take 4645) ++ b.drop 4645)
/-- **The digest beside a report.** handed gives it for a share that fits. matched returns on all bytes, and passes just if the string ends with its digest and
its body matches. A body that repeats a share matches the digest of this share at its number, and off a collision no other body does. -/
def HandsDigest : Prop := Words64 →
  (∀ sh, FitShare sh → dealer.handed.handed sh ⦃ r => bytes r.val.val = handedOf sh ⦄) ∧
  (∀ d (dealt : Slice U8) (j : Usize) (h : Slice U8), dealer.handed.matched d dealt j h ⦃ r =>
    (r = true ↔ Untorn "serac/string" (bytes dealt.val) ∧ Matched d (bodyOf (bytes dealt.val)) j.val (bytes h.val)) ⦄) ∧
  (∀ d b sh, FitShare sh → Repeats d b sh → Matched d b sh.me.val (handedOf sh)) ∧
  ∀ d b j sh, FitShare sh → Matched d b j (handedOf sh) → Repeats d b sh ∧ j = sh.me.val ∨
    let x := digest "serac/dealt" (bytes d.val ++ b.take 4645) ++ b.drop 4645
    let y := bytes sh.group.kid.val ++ le 1 sh.me.val ++ vectors sh
    x ≠ y ∧ digest "serac/handed" x = digest "serac/handed" y

end Refine.Serac
