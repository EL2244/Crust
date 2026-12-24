import Refine.Frazil.Statement.Items
import Refine.Frazil.Statement.View
import Refine.MoulinCore.Statement.Readings.Streams
import MoulinTables.Statement.Sampled
import Rust.Frazil.Funs.Commit
/-! # Commit

Section 5 of specs/frazil.md with Commit in its sections 11 and 12, and Commit in section 3 of specs/moulin-on-coverings.md. Part 0 has the 1,280 places of y, and part 1 the 1,536 places of w. A value is none if a stream
of pads holds too few strings under q. -/
noncomputable section
namespace Refine.Frazil
open Aeneas Aeneas.Std Aeneas.Std.WP Rust frazil Refine.SeedEngine Classical
open frazil.profile (Profile)
open frazil.key (Group Share)
open seed_engine (Abort)
open Common (Bytes Vec)
open _root_.Moulin (Digits phase)
open _root_.Moulin.Sampler (weights)

/-! ## Noise -/
/-- The squares of the first i weights of the chain, in total. -/
def squares (i : ℕ) : ℕ := ((weights i 0).map (· ^ 2)).sum
/-- The longest chain whose squares total less than n, with the least further weight that reaches n. -/
def chainTo (n : ℕ) : ℕ × ℕ :=
  let i := Nat.findGreatest (squares · < n) 19
  (i, sInf {w | n ≤ squares i + w ^ 2})
/-- W of part a. -/
def spreadOf (p : Profile) (a : ℕ) : ℕ :=
  if a = 0 then (if p.row = .Small then 310 else 260) * (2 ^ half p * scaleOf p 0 * q) ^ 2 + 3200 * 1183 ^ 2 * 4 ^ ringBits p 0
  else (if p.row = .Small then 172 else 170) * (2 ^ half p * scaleOf p 1 * q) ^ 2 + 100 * 1200 ^ 2 * 4 ^ ringBits p 1
def noiseChain (p : Profile) (a : ℕ) : ℕ × ℕ := chainTo (ceilDiv (spreadOf p a) (17424 * (panelSize p a - p.cheaters.val)))
/-- A seed from fresh bytes, the holder's own secret and the item that it serves. -/
def freshSeed (sh : Share) (label : String) (fresh g : Bytes) (index : ℕ) : Bytes :=
  digest label (fresh ++ bytes sh.own.val ++ le 1 sh.me.val ++ g ++ le 2 index)
/-- The private seed s_a of a sealed key, from the own key and the name of the batch. -/
def sealedSeed (sh : Share) (own rid : Bytes) (a : ℕ) : Bytes :=
  Refine.Mldsa.read (prf own "frazil/seed" (bytes sh.group.kid.val ++ le 1 sh.me.val ++ rid ++ le 2 a)) 0 64
/-- Value i of the noise of part a, which reads stream i mod 4 of the part. The streams of a sealed key name kid. -/
def noiseAt (p : Profile) (seed : Bytes) (a i : ℕ) (kid : Bytes := []) : ℤ :=
  Refine.Moulin.Draw.gaOf (fun l => oracle "moulin-core/seed" ([seed, kid, le 8 (4 * a + l)].flatMap Fips204.Keccak.encodeString))
    (weights (noiseChain p a).1 (noiseChain p a).2) i

/-! ## Places -/
/-- The places of piece k, the pieces whose panel holds j, and their places. -/
def placesOf (p : Profile) (a k : ℕ) : List ℕ := List.range' (cut p (places a) k) (cut p (places a) (k + 1) - cut p (places a) k)
def sentPieces (p : Profile) (a attempt j : ℕ) : List ℕ := (List.range p.n.val).filter fun k => (panel p a attempt k).testBit j
def sentPlaces (p : Profile) (a attempt j : ℕ) : List ℕ := (sentPieces p a attempt j).flatMap (placesOf p a)
/-- The bytes of the first part, one for each term under (Y), and of both parts. -/
def wideBytes (p : Profile) (attempt j : ℕ) : ℕ :=
  if Pulls p 3 then (sentPlaces p 0 attempt j).length else ((sentPlaces p 0 attempt j).length * 23 + 7) / 8
def commitBytes (p : Profile) (attempt j : ℕ) : ℕ := wideBytes p attempt j + ((sentPlaces p 1 attempt j).length * p.digits.val + 7) / 8

/-! ## Terms -/
/-- ⌊(q a + e + 2^(n - 1)) / 2^n⌋. -/
def rounding (n a : ℕ) (e : ℤ) : ℤ := (q * a + e + 2 ^ (n - 1)) / 2 ^ n
/-- How far the stream toward each holder is read. -/
abbrev Heads := ℕ → ℕ
/-- The pads toward the other members of U, in rising order, on the terms x of holder j. -/
def covered (t : ℕ → Tape) (j U : ℕ) (x : List ℕ) (h : Heads) : Option (List ℕ × Heads) :=
  ((rising U).erase j).foldlM (init := (x, h)) fun s l =>
    (manyBelowQ (t l) x.length (s.2 l)).map fun d => (moved q (j < l) s.1 d.1, Function.update s.2 l d.2)

section
variable (sh : Share) (t : ℕ → Tape) (x : items.Nonce) (attempt : ℕ) (seed : Bytes)
/-- pr(L_j k x(j)) at place i, for the panel U. -/
def ringShare (a U i : ℕ) : ℕ :=
  let p := sh.group.profile
  let m := deg p
  let n := ringBits p a
  prG m n (weight (pointG m n) (inG m n (slotAt p x.slot.val)) U sh.me.val * (scaleOf p a : GR m n) * laneG m n (places a) (x.x.val[a]!).val i)
/-- The weight on μ in the panel U. With fixed signers it runs among the signers of U, and a helper has none. -/
def muWeight (p : Profile) (U j : ℕ) : Fq :=
  if Fixed p then (if p.signers.val.testBit j then weight pointQ 0 (U &&& p.signers.val) j else 0) else weight pointQ 0 U j
/-- y - L_j v(j) in part 0 and y + L_j v(j) in part 1, for the noise e and the points v. -/
def term (a U : ℕ) (v : List ℕ) (i : ℕ) (e : ℤ) : Fq :=
  rounding (ringBits sh.group.profile a) (ringShare sh x a U i) e + (if a = 0 then -1 else 1) * muWeight sh.group.profile U sh.me.val * v[i]!
/-- The padded terms of part a, piece by piece. The noise of a term has the number of the term. -/
def partTerms (a : ℕ) (v : List ℕ) (h : Heads) : Option (List ℕ × Heads) :=
  let p := sh.group.profile
  (sentPieces p a attempt sh.me.val).foldlM (init := ([], h)) fun s k =>
    let U := panel p a attempt k
    (covered t sh.me.val U ((placesOf p a k).mapIdx fun c i => (term sh x a U v i
      (noiseAt p seed a (s.1.length + c) (if Guarded p then bytes sh.group.kid.val else []))).val) s.2).map
      fun r => (s.1 ++ r.1, r.2)
/-- The points of A μ. -/
def image : List ℕ := List.ofFn fun i => ((matrix sh.group).app (fun k => ((nats x.mask.val)[k.val]! : Common.Fq)) i).val
/-- Both parts of an attempt: the first in 23 bits, or its top eight digits under (Y), and the top digits of the second. -/
def attemptMessage (h : Heads) : Option (Bytes × Heads) :=
  let r := sh.group.profile.digits.val
  (partTerms sh t x attempt seed 0 (nats x.mask.val) h).bind fun u =>
    (partTerms sh t x attempt seed 1 (image sh x) u.2).map fun v =>
      ((if Pulls sh.group.profile 3 then pack 8 (u.1.map fun d => 2 ^ 8 * d / q) else pack 23 u.1) ++ pack r (v.1.map fun d => 2 ^ r * d / q), v.2)
end
/-- The stream of pads toward l, for the batch with the last digest g. -/
def commitTape (sh : Share) (layer : List Bytes) (g : Bytes) (l : ℕ) : Tape :=
  prf layer[l]! "frazil/commit" (bytes sh.group.kid.val ++ g ++ le 1 (min sh.me.val l) ++ le 1 (max sh.me.val l))
/-- Both parts of all attempts, in order. An attempt that has a private seed reads no fresh bytes. -/
def commitMessage (sh : Share) (layer : List Bytes) (g fresh : Bytes) (nonces : List items.Nonce) : Option Bytes :=
  (nonces.zipIdx.foldlM (init := (([] : Bytes), (fun _ => 0 : Heads))) fun s x =>
    (attemptMessage sh (commitTape sh layer g) x.1 x.2 (x.1.seed.elim (freshSeed sh "frazil/noise" fresh g x.2) (bytes ·.val)) s.2).map
      fun r => (s.1 ++ r.1, r.2)).map (·.1)
/-- The items of a batch with the private seeds that the own key gives. -/
def seeded (sh : Share) (own : Bytes) (m : items.Made) : items.Made :=
  let seed a := arr 64#usize (fix _ (sealedSeed sh own (bytes m.rid.val) a))
  { m with nonces := .from (m.nonces.val.mapIdx fun a x => { x with seed := some (seed a) }) (by simp) }

/-! ## The coordinator's sums -/
/-- The values of both parts that holder j sends, unless the bytes are malformed. -/
def readParts (p : Profile) (attempt j : ℕ) (b : Bytes) : Option (List ℕ × List ℕ) :=
  if b.length = commitBytes p attempt j then
    ((if Pulls p 3 then unpack 8 else unpackQ) (sentPlaces p 0 attempt j).length (b.take (wideBytes p attempt j))).bind fun u =>
      (unpack p.digits.val (sentPlaces p 1 attempt j).length (b.drop (wideBytes p attempt j))).map (u, ·)
  else none
/-- The value that holder j sends for place i, or 0. -/
def sentAt (p : Profile) (a attempt j : ℕ) (v : List ℕ) (i : ℕ) : ℕ := (((sentPlaces p a attempt j).zip v).lookup i).getD 0
/-- e, which under (Y) is ⌊q (2J_y + T₁) / 2^9⌉, and w* = rd(⌊q (2J + T₂) / 2^(r + 1)⌉ + A e). -/
def addParts (g : Group) (attempt : ℕ) (parts : List Bytes) : Except Abort (Vec 5 Common.Fq × Digits) :=
  let p := g.profile
  let r := p.digits.val
  orElse .Malformed <| ((List.range p.n.val).mapM fun j => readParts p attempt j parts[j]!).map fun v =>
    let sum (i : ℕ) := ∑ j ∈ Finset.range p.n.val, sentAt p 0 attempt j v[j]!.1 i
    let e : Vec 5 Common.Fq := fun i => (if Pulls p 3 then (q * (2 * (sum i.val % 2 ^ 8) + panelSize p 0) + 2 ^ 8) / 2 ^ 9 else sum i.val : ℕ)
    let J (i : ℕ) := (∑ j ∈ Finset.range p.n.val, sentAt p 1 attempt j v[j]!.2 i) % 2 ^ r
    (e, phase fun i => ((q * (2 * J i.val + panelSize p 1) + 2 ^ r) / 2 ^ (r + 1) : ℕ) + (matrix g).app e i)

/-! ## Claims -/
variable [X : Ext]
/-- **A holder's Commit,** its length and its seeds, for at most 2^16 attempts. -/
def Commits : Prop := ∀ aes, Real X aes →
  (∀ p (a j : Usize), Served p → a.val < 2 ^ 32 → j.val < 32 → commit.sent_bytes p a j ⦃ r => r.val = commitBytes p a.val j.val ⦄) ∧
  (∀ sh s (fresh : Array U8 48#usize) (g : Digest) (i : Usize), Label s →
    commit.seed sh (toStr s) fresh g i ⦃ r => bytes r.val = freshSeed sh s (bytes fresh.val) (bytes g.val) i.val ⦄) ∧
  (∀ (sh : Share) own m, sealed.seeds sh own m ⦃ r => r = seeded sh (bytes own.key.val) m ⦄) ∧
  ∀ sh (layer : Slice (Array U8 32#usize)) (g : Digest) (nonces : Slice items.Nonce) (fresh : Array U8 48#usize) (out : alloc.vec.Vec U8) τ b,
    ShareOn Served sh → layer.val.length = sh.group.profile.n.val → nonces.val.length ≤ 2 ^ 16 → out.val.length < 2 ^ 50 →
    (∀ a (h : a < nonces.val.length), FitNonce sh.group.profile sh.me.val τ a nonces.val[a]) →
    commitMessage sh (layer.val.map (bytes ·.val)) (bytes g.val) (bytes fresh.val) nonces.val = some b →
    commit.send sh layer (g, nonces) fresh out ⦃ r => bytes r.val = bytes out.val ++ b ∧
      b.length = ∑ a ∈ Finset.range nonces.val.length, commitBytes sh.group.profile a sh.me.val ⦄

/-- **The coordinator's sums** return on all bytes, with one string for each holder. -/
def Sums : Prop := ∀ aes, Real X aes → ∀ g (a : Usize) (parts : Slice (alloc.vec.Vec U8)), GroupOn Served g → a.val < 2 ^ 32 →
  parts.val.length = g.profile.n.val → commit.add g a parts ⦃ r =>
    Matches (fun x y => Below Common.q x.1.val y.1 ∧ IsDigits x.2.val y.2) r (addParts g a.val (owned parts.val)) ⦄

/-- **These are the chains and the rounding of the model.** On each row both chains follow its rule at the least widths and fit.
The model has neither half integers nor the robust form. -/
def ChainsJoined : Prop :=
  (∀ n d a, MoulinTables.rounded n d a = rounding n a <$> _root_.Moulin.Sampler.wide d) ∧ ∀ p, Tabled p → p.firm = false → ¬ Pulls p 1 →
  let r := rowOf p
  MoulinTables.ChainsFit ⟨noiseChain p 0, noiseChain p 1⟩ ∧
  MoulinCores.Picked (2 ^ r.n * √((r.smooth₁ + 32 * 1183 ^ 2) / (panelSize p 0 - p.cheaters.val : ℕ))) (noiseChain p 0) ∧
  MoulinCores.Picked (2 ^ (r.n - 1) * √((r.smooth₂ + 1200 ^ 2) / (panelSize p 1 - p.cheaters.val : ℕ))) (noiseChain p 1)

end Refine.Frazil
