import Refine.FrazilLarge.Statement.View
import Refine.Frazil.Statement.Commit
import Rust.FrazilLarge.Funs.Commit
/-! # What a batch gives, and Commit

Sections 3, 4 and 7 of specs/frazil-large.md. Part 0 has the 1,280 places of y, and part 1 the 1,536 places of w. Holders go by rank among
the preparers, and labels keep their numbers. A value is none if a stream of pads holds too few strings under q. -/
noncomputable section
namespace Refine.FrazilLarge
open Aeneas Aeneas.Std Aeneas.Std.WP Rust frazil_large Refine.SeedEngine Refine.LargeEngine Classical
open frazil_large.profile (Profile)
open frazil_large.key (Group Share)
open frazil_large.items (Order Nonces Kits Made)
open seed_engine (Abort)
open Common (Bytes Vec)
open _root_.Moulin (Digits phase)
open _root_.Moulin.Sampler (weights)
open Refine.Frazil (chainTo rounding Heads IsDigits)

/-! ## Shapes -/
structure FitNonces (p : Profile) (o : Order) (y : Nonces) : Prop where
  fold : y.fold.val = foldOf p o
  x : Shaped .Small y.x 8 (setsOf p o * 2816 / foldOf p o)
  u : Shaped .Small y.u 8 (64 * if foldOf p o = 1 then setsOf p o * valuesOf p else o.count.val)
  mu : Shaped .Q y.mu 1 (o.count.val * bundles p)
  whole : Shaped .Bit y.whole 8 (o.count.val * (p.t.val + 1) * 32)
structure FitKits (p : Profile) (o : Order) (x : Kits) : Prop where
  rho : Shaped .Wide x.rho 8 (p.terms.slots.val * setsOf p o)
  cover : Shaped .Wide x.cover 8 o.count.val
  bits : Shaped .Bit x.bits 8 (128 * setsOf p o * valuesOf p)
/-- What a preparer holds at the pass of a batch under the key k. -/
structure FitMade (k : Profile) (m : Made) : Prop where
  order : Bounded m.order
  seat : Part k m.seat.profile
  items : match m.items with
    | .Nonces x => Attempts m.order ∧ FitNonces m.seat.profile m.order x
    | .Kits x => m.order.kits ∧ FitKits m.seat.profile m.order x
    | .Load ring turns => Loads m.order ∧ Shaped .Small ring 8 2816 ∧ Shaped .Q turns 1 1280

/-! ## Noise -/
def scaleOf (a : ℕ) : ℕ := if a = 0 then 516 else 43
/-- W of part a, and the chain for h honest members. -/
def spreadOf (a : ℕ) : ℕ := if a = 0 then 260 * (516 * q) ^ 2 + 3200 * 1183 ^ 2 * 4 ^ 17 else 170 * (86 * q) ^ 2 + 100 * 1200 ^ 2 * 4 ^ 17
def noiseChain (a h : ℕ) : ℕ × ℕ := chainTo (upTo (spreadOf a) (17424 * h))
/-- Value i of the noise of part a, which reads stream i mod 4 of the part. -/
def noiseAt (p : Profile) (seed : Bytes) (a i : ℕ) : ℤ :=
  let c := noiseChain a (panelSize p a - p.terms.f.val)
  Refine.Moulin.Draw.gaOf (fun l => oracle "moulin-core/seed" ([seed, [], le 8 (4 * a + l)].flatMap Fips204.Keccak.encodeString)) (weights c.1 c.2) i

/-! ## Places -/
/-- The places of piece k, the pieces whose panel holds j, and their places. -/
def placesOf (p : Profile) (a k : ℕ) : List ℕ := List.range' (cut p a k) (cut p a (k + 1) - cut p a k)
def sentPieces (p : Profile) (a attempt j : ℕ) : List ℕ := (List.range p.terms.n.val).filter fun k => j ∈ panel p a (attempt + k)
def sentPlaces (p : Profile) (a attempt j : ℕ) : List ℕ := (sentPieces p a attempt j).flatMap (placesOf p a)
def wideBytes (p : Profile) (attempt j : ℕ) : ℕ := ((sentPlaces p 0 attempt j).length * 23 + 7) / 8
def commitBytes (p : Profile) (attempt j : ℕ) : ℕ := wideBytes p attempt j + ((sentPlaces p 1 attempt j).length * p.digits.val + 7) / 8

/-! ## Terms -/
/-- out_b(L k y) modulo 2^17. -/
def centre (L : Pt .Small) (b k : ℕ) (y : Pt .Small) : ℕ := low .Small 17 (outAt .Small b (L * k * y))
/-- Place i of X^s v, for polynomials of 256 places and s under 256. -/
def turned (v : ℕ → Fq) (s i : ℕ) : Fq := if s ≤ i % 256 then v (i - s) else -v (i + 256 - s)
/-- The top r digits of a residue. -/
def top (r d : ℕ) : ℕ := 2 ^ r * d / q
/-- The pads toward the other members of P, in rising order, on the terms x of rank j. -/
def covered (n : ℕ) (t : ℕ → Tape) (j : ℕ) (P x : List ℕ) (h : Heads) : Option (List ℕ × Heads) :=
  ((List.range n).filter fun l => l ≠ j ∧ l ∈ P).foldlM (init := (x, h)) fun s l =>
    (manyBelowQ (t l) x.length (s.2 l)).map fun d => (moved q (j < l) s.1 d.1, Function.update s.2 l d.2)

section
variable (g : Group) (p : Profile) (j : ℕ) (t : ℕ → Tape) (x : Nonces) (attempt : ℕ) (seed : Bytes)
/-- The point of bundle b of the attempt, and the places of A m. -/
def bundle (b : ℕ) : Fq := (seen .Q x.mu).val 0 (bundles p * attempt + b)
def image (i : ℕ) : Fq := (List.ofFn ((matrix g).app fun k : Fin (5 * 256) =>
  if k.val % turnsOf p = 0 then bundle p x attempt (k.val / turnsOf p) else 0)).getD i 0
/-- The centre at place i of part a, over the panel P. -/
def centreAt (a : ℕ) (P : List ℕ) (i : ℕ) : ℕ :=
  let run := 256 / x.fold.val
  let v := attempt % valuesOf p * x.fold.val + i % 256 / run
  centre (weightOver .Small p.terms P j (v / 4)) (v % 4) (scaleOf a)
    ((seen .Small x.x).point .Small 0 ((2816 * (attempt / valuesOf p) + 1280 * a) / x.fold.val + i / 256 * run + i % run))
/-- The term in μ. -/
def maskAt (a : ℕ) (P : List ℕ) (i : ℕ) : Fq :=
  let L (s : ℕ) : Fq := coord .Q (weightOver .Q p.terms P j s) 0
  if a = 0 then -(L (i % turnsOf p) * bundle p x attempt (i / turnsOf p))
  else ∑ s ∈ Finset.range (turnsOf p), L s * turned (image g p x attempt) s i
/-- The padded terms of part a, piece by piece. The noise of a term has the number of the term. -/
def partTerms (a : ℕ) (h : Heads) : Option (List ℕ × Heads) :=
  (sentPieces p a attempt j).foldlM (init := ([], h)) fun s k =>
    let P := panel p a (attempt + k)
    (covered p.terms.n.val t j P ((placesOf p a k).mapIdx fun c i => ((rounding 17 (centreAt p j x attempt a P i)
      (noiseAt p seed a (s.1.length + c)) : Fq) + maskAt g p j x attempt a P i).val) s.2).map fun r => (s.1 ++ r.1, r.2)
/-- Both parts of an attempt. -/
def attemptMessage (h : Heads) : Option (Bytes × Heads) :=
  (partTerms g p j t x attempt seed 0 h).bind fun u => (partTerms g p j t x attempt seed 1 u.2).map fun v =>
    (pack 23 u.1 ++ pack p.digits.val (v.1.map (top p.digits.val)), v.2)
end
/-- The stream of pads toward rank l, and the seed of the noise, for the batch with the last digest γ. -/
def commitTape (sh : Share) (p : Profile) (layer : List Bytes) (γ : Bytes) (l : ℕ) : Tape :=
  let n := numberAt p.terms l
  prf layer[n]! "frazil-large/commit" (bytes sh.group.kid.val ++ γ ++ le 1 (min sh.me.val n) ++ le 1 (max sh.me.val n))
def noiseSeed (sh : Share) (fresh γ : Bytes) (a : ℕ) : Bytes :=
  digest "frazil-large/noise" (fresh ++ bytes sh.own.val ++ le 1 sh.me.val ++ γ ++ le 2 a)
/-- Both parts of count attempts, in order. A holder that does not prepare sends nothing. -/
def commitMessage (sh : Share) (p : Profile) (layer : List Bytes) (γ fresh : Bytes) (x : Nonces) (count : ℕ) : Option Bytes :=
  (rankOf p sh.me.val).elim (some []) fun j => ((List.range count).foldlM (init := (([] : Bytes), (fun _ => 0 : Heads))) fun s a =>
    (attemptMessage sh.group p j (commitTape sh p layer γ) x a (noiseSeed sh fresh γ a) s.2).map fun r => (s.1 ++ r.1, r.2)).map (·.1)

/-! ## The coordinator's sums -/
/-- The values of both parts that rank j sends, unless the bytes are malformed. -/
def readParts (p : Profile) (attempt j : ℕ) (b : Bytes) : Option (List ℕ × List ℕ) :=
  if b.length = commitBytes p attempt j then (unpackQ (sentPlaces p 0 attempt j).length (b.take (wideBytes p attempt j))).bind fun u =>
    (unpack p.digits.val (sentPlaces p 1 attempt j).length (b.drop (wideBytes p attempt j))).map (u, ·) else none
def sentAt (p : Profile) (a attempt j : ℕ) (v : List ℕ) (i : ℕ) : ℕ := (((sentPlaces p a attempt j).zip v).lookup i).getD 0
/-- The middle ⌊q (2J + T) / 2^(r + 1)⌉ of the range that a sum J of T terms of r digits names. -/
def middle (r T J : ℕ) : ℕ := (q * (2 * (J % 2 ^ r) + T) + 2 ^ r) / 2 ^ (r + 1)
/-- e and w*. -/
def addParts (g : Group) (p : Profile) (attempt : ℕ) (parts : List Bytes) : Except Abort (Vec 5 Common.Fq × Digits) :=
  orElse .Malformed <| ((List.range p.terms.n.val).mapM fun j => readParts p attempt j parts[j]!).map fun v =>
    let sum (a i : ℕ) := ∑ j ∈ Finset.range p.terms.n.val, sentAt p a attempt j (if a = 0 then v[j]!.1 else v[j]!.2) i
    let e : Vec 5 Common.Fq := fun i => (sum 0 i.val : ℕ)
    (e, phase fun i => (middle p.digits.val (panelSize p 1) (sum 1 i.val) : ℕ) + (matrix g).app e i)

/-! ## Claims -/
/-- **Chains, rows and digits.** A row of reader gives the centre on the coordinates of any point. -/
def Noise : Prop := Words64 →
  (∀ a h : Usize, a.val < 2 → 1 ≤ h.val → h.val ≤ 100 → commit.noise a h ⦃ r => (r.draws.val, r.extra.val) = noiseChain a.val h.val ∧ r.draws.val ≤ 11 ⦄) ∧
  (∀ w L (b : Usize) (k : U64), IsElem .Small w L → b.val < 4 → commit.reader w b k ⦃ r => ∀ f : ℕ → ℤ,
    low .Small 17 (∑ d ∈ Finset.range 8, ((nats r.val).getD d 0 : ℤ) * f d) = centre L b.val k.val (elem .Small f) ⦄) ∧
  commit.OVER ⦃ c => c.val < 2 ^ 42 ∧ ∀ r ≤ 13, ∀ d < q, d * 2 ^ r * c.val / 2 ^ 64 = top r d ⦄

variable [X : frazil.Ext]
/-- **A preparer's Commit** and its length. -/
def Commits : Prop := Real X →
  (∀ p (a j : Usize), Seated p → a.val < 2 ^ 32 → j.val < p.terms.n.val → commit.sent_bytes p a j ⦃ r => r.val = commitBytes p a.val j.val ⦄) ∧
  ∀ sh p o (layer : Slice (Array U8 32#usize)) (γ : Digest) x (fresh : Array U8 48#usize) (out : alloc.vec.Vec U8) b,
    FitShare sh → Part sh.group.profile p → Bounded o → Attempts o → FitNonces p o x → layer.val.length = sh.group.profile.terms.n.val →
    out.val.length < 2 ^ 50 → commitMessage sh p (layer.val.map (bytes ·.val)) (bytes γ.val) (bytes fresh.val) x o.count.val = some b →
    commit.send (sh, p) layer (γ, x, o.count) fresh out ⦃ r => bytes r.val = bytes out.val ++ b ∧
      ∀ j ∈ rankOf p sh.me.val, b.length = ∑ a ∈ Finset.range o.count.val, commitBytes p a j ⦄

/-- **The coordinator's sums** return on all bytes, with one string for each preparer. -/
def Sums : Prop := Real X → ∀ g p (a : Usize) (parts : Slice (alloc.vec.Vec U8)), FitGroup g → Part g.profile p → a.val < 2 ^ 32 →
  parts.val.length = p.terms.n.val → commit.add (g, p) a parts ⦃ r =>
    Matches (fun x y => Below Common.q x.1.val y.1 ∧ IsDigits x.2.val y.2) r (addParts g p a.val (owned parts.val)) ⦄

end Refine.FrazilLarge
