import Refine.RimeEarned.Statement.Session
import Refine.RimeCappedAny.Statement.Shares
/-! # Keys on replicated pieces (section 6, on sections 4 to 6 of specs/rime-capped-any.md)

A set of parties is its rising list. Parties and rounds are numbered from 1, and lists from 0. A vector has its first part at the
places below 256 l, and its second part after them. -/
noncomputable section
namespace Refine.RimeEarned
open Classical Finset Rust Fips204 RimeCapped
open RimeCappedAny (Parties subsets bitset holding whole)
open Rime (ascii xorBytes)
open Rime.Lemmas.Sampler (blk)

/-! ## Sets, weights and draws -/
namespace Row
variable (ρ : Row)
/-- The size of a holder set. -/
def g : ℕ := ρ.N - ρ.T + 1
def sets (k : ℕ) : List Parties := subsets k (List.range' 1 ρ.N)
def holders : List Parties := ρ.sets ρ.g
def groups : List Parties := ρ.sizes.flatMap (ρ.sets ·.k)
/-- The places of the pieces that party i holds, of its groups, and of the pieces that i deals to l. -/
def held (i : ℕ) : List ℕ := holding ρ.holders [i]
def own (i : ℕ) : List ℕ := holding ρ.groups [i]
def dealt (i l : ℕ) : List ℕ := (ρ.held l).filter fun m => l ≠ i ∧ ρ.holders[m]!.head? = some i
/-- vk and w(k, k'). -/
def v (k : ℕ) : ℕ := (ρ.sizes.find? (·.k = k)).elim 0 (·.v)
def w (k k' : ℕ) : ℕ := (ρ.sizes.find? (·.k = k)).elim 0 (·.w[k' - 1]!)
/-- The weight in a rest of a piece whose holder set has u signers, and of the noise of a group of size k with u signers. -/
def pieceWeight (u : ℕ) : ℤ := (ρ.den / u : ℕ) - ρ.odd *
  ((ρ.sizes.map fun s => ∑ j ∈ Icc 1 s.k, ρ.w s.k j * ((u - 1).choose (j - 1) * (ρ.g - u).choose (s.k - j))).sum : ℕ)
def noiseWeight (k u : ℕ) : ℤ := -ρ.odd * ρ.w k u
/-- Sample at the variances v X1 / 2^8 and v X2 / 2^8, on 64 strings of (l + k) / 2 blocks of the stream x. The rule on 4 (l + k)
lanes is that of Refine.Gauss. -/
def gaussian (v : ℕ) (x : ℕ → Fin 256) : Option (ℕ → ℤ) :=
  let per := (ρ.l + ρ.k) / 2; let B₁ := blk (v * ρ.P1) 256; let B₂ := blk (v * ρ.P2) 256
  let X (i p : ℕ) : Bool := decide (i < 64 ∧ p < 1088 * per) && (x (136 * per * i + p / 8)).val.testBit (p % 8)
  if Gauss.fails ρ.l ρ.k X B₁ B₂ then none else some fun p =>
    if p < 256 * ρ.l then Gauss.first ρ.l ρ.k X B₁ (p / 256) (p % 256) else Gauss.second ρ.l ρ.k X B₁ B₂ (p / 256 - ρ.l) (p % 256)
def rounded (x : ℕ → ℤ) (p : ℕ) : ℤ := (x p + ρ.den / 2) / ρ.den
/-- Line 2 of the key check, for one rest. -/
def Good (x : ℕ → ℤ) : Prop := let n := 256 * ρ.l
  (∀ p < n, -2 ^ ρ.nb1 ≤ ρ.rounded x p ∧ ρ.rounded x p < 2 ^ ρ.nb1) ∧
  (∀ p < ρ.nP, -2 ^ ρ.nb2 ≤ ρ.rounded x (n + p) ∧ ρ.rounded x (n + p) < 2 ^ ρ.nb2) ∧
  ρ.a1 * (ρ.X2 - 1) * ∑ p ∈ range n, x p ^ 2 + ρ.a2 * (ρ.X1 - 1) * ∑ p ∈ range ρ.nP, x (n + p) ^ 2 ≤
    ρ.nr * (ρ.X1 - 1) * (ρ.X2 - 1) * ρ.den ^ 2
end Row

namespace Pieces
variable (φ : Fns)
section
variable (ρ : Row)
def piece (seed salt : Bytes) (m : ℕ) : Option (ℕ → ℤ) := ρ.gaussian ρ.gam (φ.flow "piece" [seed, salt, le 8 m])
/-- Common(G), where seed gives the seed at each place. -/
def common (seed : ℕ → Bytes) (G : Parties) : Bytes := (holding ρ.holders G).flatMap seed
def groupKey (seed : ℕ → Bytes) (G : Parties) : Bytes := φ.HW "group-key" [le 8 (bitset G), common ρ seed G] 32
def noise (seed : ℕ → Bytes) (salt : Bytes) (n : ℕ) : Option (ℕ → ℤ) := let G := ρ.groups[n]!
  ρ.gaussian (ρ.v G.length) (φ.flow "noise" [groupKey φ ρ seed G, salt, le 8 n])

/-! ## Shares -/
/-- What party i derives from its seeds: pieces and noises by their places, kappa_i, and kappa_il by l. -/
structure Shares where (piece noise : ℕ → ℕ → ℤ) (own : Bytes) (pair : ℕ → Bytes)
/-- All draws, from Common({i}). A place that i does not hold gets zero. A failed draw is a fault. The crate also derives lists and
keys a second time and compares, which passes on unchanged memory. -/
def shares (gid salt : Bytes) (i : ℕ) (seeds : Bytes) : Except Why Shares := do
  let seed (m : ℕ) := part seeds (32 * (ρ.held i).idxOf m) 32
  let x ← must .fault (every ρ.holders.length fun m => if m ∈ ρ.held i then piece φ ρ (seed m) salt m else some 0)
  let y ← must .fault (every ρ.groups.length fun n => if n ∈ ρ.own i then noise φ ρ seed salt n else some 0)
  pure ⟨x, y, φ.H "own" [gid, le 2 i, seeds] 32,
    fun l => φ.H "pair" [gid, le 2 (min i l), le 2 (max i l), common ρ seed [i, l]] 32⟩
namespace Shares
variable (s : Shares) (i : ℕ) (S : Parties)
/-- Each vector enters the rest once, with its weight. -/
def rest (p : ℕ) : ℤ :=
  ((ρ.held i).map fun m => ρ.pieceWeight (ρ.holders[m]! ∩ S).length * s.piece m p).sum +
    ((ρ.own i).map fun n => ρ.noiseWeight ρ.groups[n]!.length (ρ.groups[n]! ∩ S).length * s.noise n p).sum
def answer (p : ℕ) : ℤ := (((ρ.held i).filter fun m => (ρ.holders[m]! ∩ S).head? = some i).map fun m => whole (s.piece m) p).sum
def drawn (seed gid : Bytes) : Bytes := φ.H "drawn" [seed, le 2 i, gid, ((ρ.held i).map s.piece ++ (ρ.own i).map s.noise).flatMap
  fun x => φ.H "vector" [(List.range (256 * (ρ.l + ρ.k))).flatMap fun p => le 4 (x p % 2 ^ 32).toNat] 32]
/-- Formed, on the memory that Load left. There held comes out as at Load, and a vector that is drawn again comes out as before. -/
def formed : Option Formed := let X := s.rest ρ i S
  if ρ.nc = 0 ∧ ¬ ρ.InRange X then none else some ⟨X, s.answer ρ i S⟩
end Shares
def checkLabel (gid : Bytes) (i : ℕ) : Bytes := φ.H "check" [gid, le 2 i]
/-- KeyCheck(i), on the whole sample. -/
def KeyCheck (gid : Bytes) (i : ℕ) (s : Shares) : Prop := ∀ S ∈ ρ.sets ρ.T, i ∈ S → let x := s.rest ρ i S
  ρ.Good x ∧ ∀ z < ρ.counts.length, hits φ ρ (ρ.rounded x) s.own (checkLabel φ gid i) 0 ρ.nc z ≤ ρ.counts[z]!
def matrix (rho : Bytes) : Except Why (Matrix ρ.P) := must .nobody (expandA ρ.P real Mldsa.used rho)
end

/-! ## Enrolments and descriptions -/
def identitySeed (seed : Bytes) : Bytes := φ.HW "sub-seed" [seed, ascii "identity"] 32
def kemSeed (seed : Bytes) : Bytes := φ.HW "sub-seed-64" [seed, ascii "kem"]
/-- A seed of zeros has no enrolment. -/
def enrol (seed : Bytes) : Except Why Bytes := do
  need (seed ≠ List.replicate 64 0) .refused
  let e := φ.identity (identitySeed φ seed) ++ φ.ek (kemSeed φ seed); need (e.length = 4160) .nobody; pure e
/-- A refusal that counts as a fault. -/
def fault {α : Type} (x : Except Why α) : Except Why α := x.mapError fun _ => .fault
/-- The bytes that describe writes where the lengths fit. -/
def written (ρ : Row) (enrolments : List Bytes) : Bytes :=
  [5, ρ.T, ρ.N, ρ.number].flatMap (le 1) ++ ρ.digest φ ++ enrolments.flatten
/-- enrolment j is that of party j. -/
structure Description where (bytes : Bytes) (ρ : Row) (enrolment : ℕ → Bytes)
/-- (V1) but for the own enrolment. -/
def describe (b : Bytes) : Except Why Description := do
  need (68 ≤ b.length) .malformed
  let ρ ← must .malformed (Row.find (num b 3 1))
  need (num b 0 1 = 5 ∧ ρ.kind = .pieces ∧ num b 1 1 = ρ.T ∧ num b 2 1 = ρ.N) .malformed
  need (part b 4 64 = ρ.digest φ) .refused
  need (b.length = 68 + 4160 * ρ.N) .malformed
  let e (j : ℕ) := part b (68 + 4160 * (j - 1)) 4160; let all := (List.range' 1 ρ.N).map e
  blame ρ.N fun j => φ.valid ((e j).drop 2592)
  need ((all.map (·.take 2592)).Nodup ∧ (all.map (·.drop 2592)).Nodup) .nobody
  pure ⟨b, ρ, e⟩
namespace Description
variable (d : Description)
def did : Bytes := φ.HW "description" [d.bytes]
def parties : List ℕ := List.range' 1 d.ρ.N
/-- A seed with no place is a fault. -/
def partyOf (seed : Bytes) : Except Why ℕ := do let e ← fault (enrol φ seed); must .fault (d.parties.find? (d.enrolment · = e))
/-- Signed(r, j, body), under the view before round r or kid. -/
def signed (under : Bytes) (r j : ℕ) (body : Bytes) : Bytes := φ.HW "entry" [d.did φ, under, le 1 r, le 2 j, body]
def Verifies (under : Bytes) (r j : ℕ) (body sig : Bytes) : Prop :=
  φ.verify ((d.enrolment j).take 2592) (ascii "rime-wider/keygen") (d.signed φ under r j body) sig

/-! ## Records, groups and Load -/
/-- The places of t0 and of the salt in a record, and its length. -/
def lowAt : ℕ := 68 + d.ρ.P.pkLen
def saltAt : ℕ := d.lowAt + 416 * d.ρ.k
def recordLen : ℕ := d.saltAt + 64 + 64 + 64 * d.ρ.N
def kid (view₁ record : Bytes) : Bytes := φ.HW "key-identifier" [d.did φ, view₁, part record 68 32, φ.HW "group" [record]]
/-- The group of a record. ExpandA (cut at the bound of the crate mldsa) and tr are those of FIPS 204 on SHAKE128 and SHAKE256, whatever φ is. -/
def group (record : Bytes) : Except Why Group := do
  let pk := part record 68 d.ρ.P.pkLen
  pure ⟨d.ρ, d.did φ, φ.HW "group" [record], ← matrix d.ρ (pk.take 32), pk, real.h pk 64,
    fun p => 4096 - unpacked 13 (part record d.lowAt (416 * d.ρ.k)) p, []⟩
/-- CheckRecord, on a description that passed its tests. -/
def check (record view₁ signatures : Bytes) : Except Why Group := do
  need (record.length = d.recordLen ∧ signatures.length = 4627 * d.ρ.N) .malformed
  need (record.take 68 = d.bytes.take 68 ∧ part record (d.saltAt + 64) 64 = d.did φ) .refused
  need (∀ j ∈ d.parties, d.Verifies φ (d.kid φ view₁ record) 8 j [] (part signatures (4627 * (j - 1)) 4627)) .nobody
  d.group φ record
end Description
def mac (seed : Bytes) (i : ℕ) (g : Group) (view₁ seeds : Bytes) : Bytes := φ.H "mac" [seed, le 2 i, g.did, g.gid, view₁, seeds]
def closeBox (seed : Bytes) (i : ℕ) (g : Group) (view₁ seeds : Bytes) : Bytes := let m := mac φ seed i g view₁ seeds
  xorBytes (φ.H "box" [seed, m] seeds.length) seeds ++ m
/-- The signer of a group and the shares of party i. -/
def signer (g : Group) (i : ℕ) (s : Shares) : Signer := ⟨g, i, s.own, s.pair, fun set => s.formed g.ρ i (g.ρ.members set)⟩
/-- Load. Each failed test on a secret is a fault. The crate also tests the digest of the row in memory once more, which passes on
unchanged memory. -/
def load (seed description store signatures : Bytes) : Except Why Signer := do
  let d ← describe φ description; let i ← d.partyOf φ seed
  let n := d.recordLen; let len := 32 * (d.ρ.held i).length
  need (store.length = n + 64 + len + 64 + 64) .malformed
  let view₁ := part store n 64; let g ← d.check φ (store.take n) view₁ signatures
  let m := part store (n + 64 + len) 64; let seeds := xorBytes (φ.H "box" [seed, m] len) (part store (n + 64) len)
  need (mac φ seed i g view₁ seeds = m) .fault
  let s ← shares φ g.ρ g.gid (part store d.saltAt 64) i seeds
  need (s.drawn φ g.ρ i seed g.gid = store.drop (n + 64 + len + 64)) .fault
  pure (signer g i s)

/-! ## The public side of a run -/
/-- The views from view_0 on and the bodies of the closed rounds. -/
structure Board where (d : Description) (views : List Bytes) (bodies : List (List Bytes))
namespace Board
variable (t : Board)
def start (d : Description) : Board := ⟨d, [d.did φ], []⟩
/-- The open round, from 1 to 8. -/
def round : ℕ := t.views.length
def view (r : ℕ) : Bytes := t.views[r]!
def body (r j : ℕ) : Bytes := (t.bodies[r - 1]!)[j - 1]!
/-- The salt, then rho. -/
def toss : Bytes := φ.HW "salt" [t.d.did φ, t.view 1, t.bodies[3]!.flatten] 96
def salt : Bytes := (t.toss φ).take 64
def rho : Bytes := (t.toss φ).drop 64
def record : Bytes := let k := t.d.ρ.k
  let sum : Vector Rq k := modq (polys k fun p => (t.bodies[6]!.map (unpacked 23 · p)).sum)
  t.d.bytes.take 68 ++ pkEncode t.d.ρ.P (t.rho φ) (sum.map (·.map fun r => (power2Round r).1)) ++
    packed 13 k (fun p => 4096 - (power2Round (sum[p / 256]!)[p % 256]!).2) ++ t.salt φ ++ t.d.did φ ++
    t.bodies[6]!.flatMap (φ.HW "opening" [·])
def under : Bytes := if t.round = 8 then t.d.kid φ (t.view 1) (t.record φ) else t.view (t.round - 1)
/-- The number of seeds that j sends to the parties below l. -/
def sent (j l : ℕ) : ℕ := ((List.range' 1 (l - 1)).map fun l' => (t.d.ρ.dealt j l').length).sum
def bodyLen (j : ℕ) : ℕ := let ρ := t.d.ρ
  match t.round with
  | 1 => 64 + 1568 * (ρ.N - 1) | 2 => 32 * t.sent j (ρ.N + 1) | 3 => 64 * (ρ.held j).length | 4 => 32 | 5 => 64 | 7 => 736 * ρ.k + 32
  | _ => 0
/-- The entries of the open round, each as its body and its signature, in bytes of their exact length. -/
def entries (b : Bytes) : Except Why (ℕ → Bytes × Bytes) := do
  let l ← must .malformed (split (t.d.parties.map (t.bodyLen · + 4627)) b)
  pure fun j => l[j - 1]!.splitAt (t.bodyLen j)
/-- (V2) on the signatures. -/
def Signed (e : ℕ → Bytes × Bytes) : Prop := ∀ j ∈ t.d.parties, t.d.Verifies φ (t.under φ) t.round j (e j).1 (e j).2
/-- The body b of party j passes (V4) in round 4 and (V5) in round 7. -/
def Passes (j : ℕ) (b : Bytes) : Prop := let did := t.d.did φ
  (t.round = 4 → φ.HW "coin-commitment" [did, le 2 j, (t.body 1 j).drop 64, b] = (t.body 1 j).take 64) ∧
  (t.round = 7 → φ.HW "contribution" [did, t.view 4, le 2 j, b] = t.body 5 j ∧ ∀ p < t.d.ρ.nP, unpacked 23 b p < q)
/-- (V4) and (V5), and the close of the round. -/
def close (b : Bytes) (e : ℕ → Bytes × Bytes) : Except Why Board := do
  blame t.d.ρ.N fun j => t.Passes φ j (e j).1
  pure ⟨t.d, t.views ++ [φ.HW "view" [t.view (t.round - 1), le 1 t.round, b]], t.bodies ++ [t.d.parties.map (e · |>.1)]⟩
/-- b has the length and the signature of an entry of party j in the open round. In round 1 an entry of another run on this
description passes too. -/
def Takes (j : ℕ) (b : Bytes) : Prop := j ∈ t.d.parties ∧ b.length = t.bodyLen j + 4627 ∧
  t.d.Verifies φ (t.under φ) t.round j (b.take (t.bodyLen j)) (b.drop (t.bodyLen j))
/-- The coordinator joins the entries of the open round. A false length or signature names nobody. -/
def join (v : List Bytes) : Except Why Bytes := do
  need (v.length = t.d.ρ.N) .refused; need (∀ j ∈ t.d.parties, t.Takes φ j v[j - 1]!) .nobody; pure v.flatten
def relay (v : List Bytes) : Except Why (Bytes × Board) := do
  need (t.round ≤ 7) .refused; let b ← t.join φ v; pure (b, ← t.close φ b (← t.entries b))
/-- The record, view_1 and the signatures of round 8. -/
def finish (v : List Bytes) : Except Why (Bytes × Bytes × Bytes) := do
  need (t.round = 8) .refused; pure (t.record φ, t.view 1, ← t.join φ v)
end Board

/-! ## A party's run -/
/-- pair holds the own shared keys by party, and the pair keys from round 2 on. seeds holds the seeds by place, mine is the last
body, and pledge the first 64 bytes of the body of round 1. -/
structure Run where (t : Board) (seed : Bytes) (i : ℕ) (run : Bytes) (pair seeds : ℕ → Bytes) (opening mine pledge : Bytes)
/-- A run that waits for the sample of its key check. -/
structure Search where (u : Run) (g : Group) (s : Shares)
structure Certified where (gid mark store message : Bytes)
inductive Next | round (u : Run) (message : Bytes) | check (s : Search) | certified (z : Certified) | back (u : Run) (w : Why)
/-- The hits of a search among the samples from start on and below stop. -/
structure Tally where (s : Search) (start stop : ℕ)
namespace Run
variable (u : Run)
def draw (title : String) (x : ℕ) : Bytes := φ.HW "draw" [u.run, ascii title, le 8 x] 32
def others : List ℕ := u.t.d.parties.erase u.i
def held : List ℕ := u.t.d.ρ.held u.i
def Deals (m : ℕ) : Prop := u.t.d.ρ.holders[m]!.head? = some u.i
/-- The digest of (S8) for the open round. -/
def mark : Bytes := φ.H "mark" [u.pledge, le 1 u.t.round]
def entry (body : Bytes) : Except Why (Run × Bytes) := do
  let sig ← must .nobody (φ.sign (identitySeed φ u.seed) (ascii "rime-wider/keygen")
    (u.t.d.signed φ (u.t.under φ) u.t.round u.i body) (u.draw φ "sig" u.t.round))
  pure ({ u with mine := body }, body ++ sig)
def start (seed description fresh : Bytes) : Except Why (Run × Bytes) := do
  let d ← describe φ description; let i ← d.partyOf φ seed
  need (fresh ≠ List.replicate 32 0) .refused
  let u : Run := ⟨.start φ d, seed, i, φ.HW "run" [seed, d.did φ, fresh], default, default, [], [], []⟩
  let sent (j : ℕ) := φ.enc ((d.enrolment j).drop 2592) (u.draw φ "kem-coins" j)
  let cts := u.others.flatMap (sent · |>.1); let pledge := φ.HW "coin-commitment" [d.did φ, le 2 i, cts, u.draw φ "coin" 0]
  entry φ { u with pair := (sent · |>.2), seeds := u.draw φ "seed", pledge := pledge } (pledge ++ cts)
def sealed (l m : ℕ) (x : Bytes) : Bytes := xorBytes (φ.HW "seal" [u.pair l, le 8 m] 32) x
def second : Run × Bytes :=
  let key (j : ℕ) := let ours := u.pair j
    let theirs := φ.dec (kemSeed φ u.seed) (part (u.t.body 1 j) (64 + 1568 * (u.t.d.parties.erase j).idxOf u.i) 1568)
    φ.HW "pair" ([u.t.d.did φ, u.t.view 1, le 2 (min u.i j), le 2 (max u.i j)] ++ if u.i < j then [ours, theirs] else [theirs, ours]) 32
  let u := { u with pair := key }
  (u, u.others.flatMap fun l => (u.t.d.ρ.dealt u.i l).flatMap fun m => u.sealed φ l m (u.seeds m))
def third : Run × Bytes :=
  let seed (m : ℕ) := let j := u.t.d.ρ.holders[m]!.head!
    if j = u.i then u.seeds m else
    u.sealed φ j m (part (u.t.body 2 j) (32 * (u.t.sent j u.i + (u.t.d.ρ.dealt j u.i).idxOf m)) 32)
  ({ u with seeds := seed }, u.held.flatMap fun m => φ.HW "seed-digest" [u.t.d.did φ, u.t.view 1, le 8 m, seed m])
/-- (V3) -/
def Agrees : Prop := let listed (l m : ℕ) := part (u.t.body 3 l) (64 * (u.t.d.ρ.held l).idxOf m) 64
  ∀ m ∈ u.held, ∀ l ∈ u.t.d.ρ.holders[m]!, listed l m = listed u.i m
/-- A failed draw is a fault. -/
def fifth : Except Why (Run × Bytes) := do
  let ρ := u.t.d.ρ; let dealt := u.held.filter u.Deals
  let x ← must .fault (dealt.mapM fun m => piece φ ρ (u.seeds m) (u.t.salt φ) m)
  let σ (p : ℕ) := (x.map (whole · p)).sum; let As := entries ((← matrix ρ (u.t.rho φ)).times σ)
  let mk (j p : ℕ) : ℤ := num (φ.HW "keygen-mask" [u.pair j, u.t.salt φ] (2560 * ρ.k)) (10 * p) 10
  let img (p : ℕ) := (As p + σ (256 * ρ.l + p) + (u.others.map fun j => (if u.i < j then 1 else -1) * mk j p).sum) % q
  let opening := packed 23 ρ.k img ++ u.draw φ "commit-fresh" 0
  pure ({ u with opening := opening }, φ.HW "contribution" [u.t.d.did φ, u.t.view 4, le 2 u.i, opening])
/-- Common({i}). -/
def common : Bytes := u.held.flatMap u.seeds
/-- Step 23. -/
def certify (g : Group) (s : Shares) : Except Why Certified := do
  let store := u.t.record φ ++ u.t.view 1 ++ closeBox φ u.seed u.i g (u.t.view 1) u.common ++ s.drawn φ g.ρ u.i u.seed g.gid
  pure ⟨g.gid, u.mark φ, store, (← u.entry φ []).2⟩
/-- Step 22 up to the key check, which a row with nc = 0 does not have. -/
def eighth : Except Why Next := do
  let g ← u.t.d.group φ (u.t.record φ); let s ← shares φ g.ρ g.gid (u.t.salt φ) u.i u.common
  if g.ρ.nc = 0 then .certified <$> u.certify φ g s else pure (.check ⟨u, g, s⟩)
/-- (V2) -/
def heard (b : Bytes) : Except Why (ℕ → Bytes × Bytes) := do
  let e ← u.t.entries b; need ((e u.i).1 = u.mine ∧ u.t.Signed φ e) .nobody; pure e
/-- (V4) and (V5) on the own body. A failure is a fault. -/
def sound : Except Why Unit := need (u.t.Passes φ u.i u.mine) .fault
/-- The entry of one of the rounds 2 to 7, whose body is tested before it leaves. -/
def send (body : Bytes) : Except Why Next := do let y ← u.entry φ body; y.1.sound φ; pure (.round y.1 y.2)
/-- The step on entries that passed (V2). -/
def step (b : Bytes) (e : ℕ → Bytes × Bytes) : Except Why Next := do
  let t ← u.t.close φ b e
  let u := { u with t := t }
  if t.round = 8 then u.eighth φ else
  let (u, body) ← match t.round with
    | 2 => pure (u.second φ)
    | 3 => pure (u.third φ)
    | 4 => do need u.Agrees .nobody; pure (u, u.draw φ "coin" 0)
    | 5 => u.fifth φ
    | 6 => pure (u, [])
    | _ => pure (u, u.opening)
  u.send φ body
/-- The kept own body is tested before the reply is read. After a failed (V2) the run comes back as it was. The crate tests its
guard first, here and at the end of the check, which passes on unchanged memory (PiecesCalls). -/
def reply (b : Bytes) : Except Why Next := u.sound φ >>= fun _ => match u.heard φ b with
  | .ok e => u.step φ b e
  | .error w => pure (.back u w)
end Run
namespace Search
variable (s : Search)
def label : Bytes := checkLabel φ s.g.gid s.u.i
def part (start stop : ℕ) : Tally := let stop := min stop s.g.ρ.nc; ⟨s, min start stop, stop⟩
/-- The tallies bear the label and, in their order, cover the samples from a on and below nc once each. -/
def Tiles : ℕ → List Tally → Prop
  | a, [] => a = s.g.ρ.nc
  | a, x :: l => x.s.label φ = s.label φ ∧ x.start = a ∧ a ≤ x.stop ∧ Tiles x.stop l
/-- (V7) and step 23. -/
def finish (l : List Tally) : Except Why Certified := do
  need (s.Tiles φ 0 l) .refused; need (KeyCheck φ s.g.ρ s.g.gid s.u.i s.s) .check; s.u.certify φ s.g s.s
end Search
end Pieces
end Refine.RimeEarned
