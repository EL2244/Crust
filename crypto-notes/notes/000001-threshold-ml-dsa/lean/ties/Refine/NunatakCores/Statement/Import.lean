import Refine.NunatakCores.Statement.Keys
import Rust.NunatakCores.Funs.Import
/-! # The import of a key

Algorithm 5 of specs/nunatak-cores.md, with the own key of section 9 and the test of terms from section 7 of specs/seed-engine.md. -/
noncomputable section
namespace Refine.NunatakCores
open Aeneas Aeneas.Std Aeneas.Std.WP Rust nunatak_cores Refine.SeedEngine Classical
open nunatak_cores.key (Group Share)
open nunatak_cores.profile (Profile)
open seed_engine (Abort)
open Common (Bytes)
open Fips204 (Rq ml65 real expandA skDecode power2Round modq matrixVectorNTT ntt intt)
open Refine.Mldsa (vq used matrixOf read)

/-- The group with zeros for kid, and the kid of a split with this owner, set-up and name. -/
def groupZero (g : Group) : Bytes := groupWith g (List.replicate 64 0)
def importKid (owner setup id : Bytes) (g : Group) : Bytes := digest "nunatak-cores/import" (owner ++ setup ++ id ++ groupZero g)
/-- What a holder gets: the group, its number, the name and its vectors. The string that is sent ends with the digest of this body, which has no key. -/
def dealtString (sh : Share) (id : Bytes) : Bytes := groupBytes sh.group ++ le 1 sh.me.val ++ id ++ vectors sh
def sentString (sh : Share) (id : Bytes) : Bytes := ended "nunatak-cores/string" (dealtString sh id)
/-- All but the last 64 bytes, and the strings that end with the digest of this part. -/
def bodyOf (s : Bytes) : Bytes := s.take (s.length - 64)
def Untorn (label : String) (s : Bytes) : Prop := s = ended label (bodyOf s)

/-! ## The owner -/
section
variable (sk : Bytes)
/-- s₁, s₂ and t = A s₁ + s₂ of a secret key. -/
def keyS1 : Vector Rq 5 := modq (skDecode ml65 sk).s1
def keyS2 : Vector Rq 6 := modq (skDecode ml65 sk).s2
def keyT : Vector Rq 6 :=
  Fips204.add ((matrixVectorNTT (matrixOf ml65 real used (skDecode ml65 sk).rho) ((keyS1 sk).map ntt)).map intt) (keyS2 sk)
/-- Step 1: the length, the range of the coefficients, and t₀ and tr. ExpandA must not run out of bytes. -/
def Importable : Prop := sk.length = 4032 ∧ Fips204.norm (Fips204.centre (keyS1 sk)) ≤ 4 ∧ Fips204.norm (Fips204.centre (keyS2 sk)) ≤ 4 ∧
  (expandA ml65 real used (skDecode ml65 sk).rho).isSome ∧
  modq (skDecode ml65 sk).t0 = modq ((keyT sk).map (·.map fun x => (power2Round x).2)) ∧
  (skDecode ml65 sk).tr = real.h (publicKey (skDecode ml65 sk).rho (keyT sk)) 64
/-- g is the group of the key under a profile and holders, whatever its kid. -/
def GroupOf (p : Profile) (holders : Array U8 64#usize) (g : Group) : Prop :=
  FitGroup g ∧ g.profile = p ∧ g.holders = holders ∧ rho g = (skDecode ml65 sk).rho ∧ tOf g = keyT sk
end

/-- The coefficients of polynomials end to end, and the elements of F whose coefficients stand end to end. -/
def coefficients {n : ℕ} (v : Vector Rq n) : List ℕ := v.toList.flatMap fun a => a.toList.map ZMod.val
def elementsF (l : List ℕ) : List F := (List.range (l.length / 11)).map fun i => fOf ((l.drop (11 * i)).take 11)
/-- The values at 0 of the first vector: the transforms of s₁ and s₂, all K_v and all σ_v. -/
def atZero (sk : Bytes) (tags : List ℕ) : List ℕ :=
  let s₁ := (keyS1 sk).map ntt
  let s₂ := (keyS2 sk).map ntt
  coefficients s₁ ++ coefficients s₂ ++ tags ++ ((elementsF tags).mapIdx fun i K => fCoeffs (K * scaledF s₁ s₂ (i % 256))).flatten
/-- The value at x of the polynomial of degree f with the value a at 0 and the other coefficients c 0, c 1, ..., the highest first. -/
def valueAt {R : Type} [CommRing R] (f : ℕ) (a : R) (c : ℕ → R) (x : R) : R := a + ∑ d ∈ Finset.range f, c d * x ^ (f - d)
/-- Element number i of K from place a of a stream on. -/
def drawnK (t : Tape) (a i : ℕ) : K := kOf (read t (a + 32 * i) 32)

/-- What step 2 draws by BelowQ: all K_v from place 64 to place a, and the coefficients modulo q up to place b. All K'_v lie between. -/
structure Draws where
  tags : List ℕ
  a : ℕ
  above : List ℕ
  b : ℕ
def draws (p : Profile) (t : Tape) : Option Draws :=
  (manyBelowQ t (2816 * p.n.val) 64).bind fun x =>
    (manyBelowQ t (p.f.val * (2816 * (1 + 2 * p.n.val))) (x.2 + 32 * (p.n.val * allWords p))).map fun y => ⟨x.1, x.2, y.1, y.2⟩
/-- The residues of a share in the order of the first vector. -/
def residuesOf (sh : Share) : List ℕ := (sh.s1.val ++ sh.s2.val).flatMap (nats ·.val) ++ (sh.tags.val ++ sh.sigmas.val).flatMap (nats ·.val)
/-- The share that the string of holder j holds. An element of K'_v in slot s has its polynomial in powers of X - a_s. -/
structure DealtShare (owner setup sk : Bytes) (t : Tape) (D : Draws) (j : ℕ) (sh : Share) : Prop where
  fit : FitShare sh
  me : sh.me.val = j
  kid : bytes sh.group.kid.val = importKid owner setup (read t 0 64) sh.group
  tag : elsF sh.tag.val = ((elementsF D.tags).drop (256 * j)).take 256
  bitTag : elsK sh.bit_tag.val = (List.range (allWords sh.group.profile)).map fun i => drawnK t D.a (j * allWords sh.group.profile + i)
  residues : let z := atZero sk D.tags
    residuesOf sh = z.mapIdx fun i (a : ℕ) => (valueAt sh.group.profile.f.val (a : Fq) (fun d => D.above[d * z.length + i]!) (pointQ j)).val
  bits : let p := sh.group.profile; let w := allWords p
    ∀ v < p.n.val, ∀ s < p.slots.val, ∀ e, words p s ≤ e → e < words p (s + 1) → (elsK sh.bit_tags.val)[v * w + e]? =
      some (valueAt p.f.val (drawnK t D.a (v * w + e)) (fun d => drawnK t D.b (d * (p.n.val * w) + (v * w + e))) (pointE (deg p) j - slotE p s))

/-- The stored form of the owner's secret key ends with its digest, and the key passes step 1. -/
def KeptKey (s : Bytes) : Prop := Untorn "nunatak-cores/owner-key" s ∧ Importable (bodyOf s)

/-- **The split.** It refuses a profile that is no row and given terms that do not serve it or the holders of these ML-KEM keys (Order), and a
stored key that has another end or fails step 1 (Malformed). Else the key has a group g, and if the stream holds enough strings under q,
each holder gets the string of its share. -/
def Splits : Prop := Words64 → ∀ (p : Profile) terms kems (owner setup fresh : Array U8 64#usize) (kept : Slice U8), FewKeys kems →
  let Ready := Row p ∧ Serves terms p ∧ Lists terms kems
  let sk := bodyOf (bytes kept.val)
  (¬ Ready → nunatak_cores.import.split p terms (kems, owner, setup) kept fresh ⦃ r => r = .Err .Order ⦄) ∧
  (Ready → ¬ KeptKey (bytes kept.val) → nunatak_cores.import.split p terms (kems, owner, setup) kept fresh ⦃ r => r = .Err .Malformed ⦄) ∧
  (Ready → KeptKey (bytes kept.val) → ∃ g, GroupOf sk p terms.holders g ∧
    let t := oracle "nunatak-cores/split" (bytes fresh.val ++ bytes owner.val ++ bytes setup.val ++ groupZero g ++ sk)
    ∀ D, draws p t = some D → nunatak_cores.import.split p terms (kems, owner, setup) kept fresh ⦃ r => ∃ all, r = .Ok all ∧ all.val.length = p.n.val ∧
      ∀ j (h : j < all.val.length), ∃ sh : Share, sh.group = { g with kid := sh.group.kid } ∧ DealtShare (bytes owner.val) (bytes setup.val) sk t D j sh ∧
        bytes all.val[j].val.val = sentString sh (read t 0 64) ⦄)

/-! ## The holder -/
/-- The body names the caller's profile, public key and number, and its kid fits the owner and the set-up. -/
def NamesCaller (p : Profile) (owner setup : Bytes) (j : ℕ) (pk b : Bytes) (g : Group) : Prop :=
  g.profile = p ∧ bytes g.pk.val = pk ∧ (b[4580]!).val = j ∧ bytes g.kid.val = importKid owner setup ((b.drop 4581).take 64) g
/-- The body b gives this share, but for its own key, its origin and its digest. -/
def Brings (p : Profile) (owner setup : Bytes) (j : ℕ) (pk b : Bytes) (sh : Share) : Prop :=
  FitShare sh ∧ sh.me.val = j ∧ NamesCaller p owner setup j pk b sh.group ∧ 4645 ≤ b.length ∧ b = dealtString sh ((b.drop 4581).take 64)

/-- The body is long enough for a group, a number and a name, and starts with this group. -/
def Heads (b : Bytes) (g : Group) : Prop := 4645 ≤ b.length ∧ FitGroup g ∧ groupBytes g = b.take 4580

/-- **Taking a string.** On plain and sealed keys on all sets and on keys that name a family, take returns on all bytes. It first refuses a string that does
not end with its digest (Malformed). It gives the share that the body brings, with k_j and the owner as its origin, and this share has
admitted the keys. It refuses with Order if 4,645 bytes or more name no row or the group names others, then with Malformed if the body
brings no share, then with Order if the keys do not suit it, name a family or have another dealer or other holders than the caller names,
and else with Used, for a kid on the list. -/
def TakesString : Prop := Words64 → ∀ (p : Profile) (owner : Array U8 64#usize) (held : Slice _) k o h (pk dealt : Slice U8)
    (fresh : Array U8 32#usize), Either k ∨ k.tag.digest.val ≠ [] → FewKeys h →
  let b := bodyOf (bytes dealt.val)
  let brings := Brings p (bytes owner.val) (bytes k.«name».val) k.me.val (bytes pk.val) b
  nunatak_cores.import.take p (owner, held) (k, o, h) pk dealt fresh ⦃ r =>
    if ¬ Untorn "nunatak-cores/string" (bytes dealt.val) then r = .Err .Malformed else match r with
    | .Ok sh => brings sh ∧ sh.group.kid ∉ held.val ∧ k.tag.digest.val = [] ∧ OnRecord k o h ∧ sh.origin = .Dealt owner ∧ HasAdmitted sh k ∧
        if p.sealed then sealedOwn sh k = some (bytes sh.own.val)
        else bytes sh.own.val = ownKey (bytes fresh.val) (bytes sh.group.kid.val) k.me.val (vectors sh)
    | .Err e => e = (if 4645 ≤ b.length ∧ ¬ NamesRow b ∨
            ∃ g, Heads b g ∧ ¬ NamesCaller p (bytes owner.val) (bytes k.«name».val) k.me.val (bytes pk.val) b g then .Order
          else if ∃ sh, brings sh ∧ Suits sh k ∧ k.tag.digest.val = [] ∧ OnRecord k o h then .Used
          else if ∃ sh, brings sh then .Order else .Malformed) ∧
        ¬ ∃ sh, brings sh ∧ sh.group.kid ∉ held.val ∧ Suits sh k ∧ k.tag.digest.val = [] ∧ OnRecord k o h ⦄

/-- **What the strings are good for.** The points of any f + 1 holders give the values at 0, or at the slot, under the weights with
which signers add. And the string of a split ends with its digest, and brings its share to a holder that knows the profile, the
owner, the set-up and the public key. -/
def Rebuilds : Prop :=
  (∀ p, Row p → ∀ S < 2 ^ p.n.val, p.f.val < (members S).card →
    (∀ (a : Fq) c, ∑ j ∈ members S, weight pointQ 0 S j * valueAt p.f.val a c (pointQ j) = a) ∧
    ∀ s (a : K) c, ∑ j ∈ members S,
      weight (pointE (deg p)) (slotE p s) S j * valueAt p.f.val a c (pointE (deg p) j - slotE p s) = a) ∧
  ∀ owner setup sk t D j sh, DealtShare owner setup sk t D j sh → Untorn "nunatak-cores/string" (sentString sh (read t 0 64)) ∧
    Brings sh.group.profile owner setup j (bytes sh.group.pk.val) (bodyOf (sentString sh (read t 0 64))) sh

end Refine.NunatakCores
