import Refine.Frazil.Statement.Small
import Refine.Frazil.Statement.View
import Refine.Frazil.Statement.Forms
import Refine.Frazil.Statement.Items
import Rust.Frazil.Funs.Garble
/-! # Two rounds: tables, bundles, rows, the terms of a body and the walk

Section 7 of specs/frazil.md, with section 3 of specs/moulin-on-coverings.md. The maps ι_p, a_p and d', and the seeds σ^b = σ + b δ, follow section 2 of
proofs/frazil.md (Tables, rows and bundles). A function that draws by BelowM gives none if a stream holds too few good
strings. -/
noncomputable section
namespace Refine.Frazil
open Aeneas Aeneas.Std Aeneas.Std.WP Rust frazil Refine.SeedEngine Classical
open frazil.profile (Profile)
open frazil.key (Group Share)
open seed_engine (Abort)
open Common (Bytes)
open Refine.Mldsa (Gives read)

/-! ## The public maps -/
section
variable (p : Profile)
/-- A row in two rounds, with its signers if they are fixed. -/
def InTwo : Prop := Served p ∧ ¬ Three p
/-- Prime number t, p', and the values of a vector for p'. -/
def primeAt (t : ℕ) : ℕ := (primes p)[t]!
def lastPrime : ℕ := p.last.val
def lastCount : ℕ := countFor (lastPrime p)
/-- ι_p and a_p(x) for prime number t. -/
def iota (t : ℕ) : ℕ := (Ring.inverse (M₀ p / primeAt p t : ℕ) : ZMod (primeAt p t)).val
def shareOf (t x : ℕ) : ℕ := (2 * lastPrime p * (x * iota p t % primeAt p t) + primeAt p t) / (2 * primeAt p t) % lastPrime p
/-- d'(v) and arc(d). -/
def endOf (v : ℕ) : ℕ := (∑ t ∈ Finset.range 5, shareOf p t (v % primeAt p t)) % lastPrime p
def arcOf (d : ℕ) : ℕ :=
  ceilDiv (cells p * (2 ^ 40 * (2 * d + 5) + 2 * lastPrime p * p.level.val)) (2 ^ 41 * lastPrime p) % cells p
/-- The least d of arc i, and the other rows of the last table, which are sent. -/
def firstOf (i : ℕ) : ℕ := (List.range (lastPrime p)).findIdx (arcOf p · = i)
def laterRows : List ℕ := (List.range (lastPrime p)).filter fun d => firstOf p (arcOf p d) ≠ d
/-- The bytes of the first tables, of all tables, of tables and bundles, and of the rows. -/
def firstBytes : ℕ := 33 * ((primes p).sum - 5)
def tableBytes : ℕ := firstBytes p + 32 * (lastPrime p - cells p)
def garbledBytes : ℕ := tableBytes p + 64 * (p.n.val - 1)
def rowBytes : ℕ := 32 * cells p * (late p + 1)
/-- The bytes that holder j sends for attempt a under the turn τ. -/
def garbleBytes (τ a j : ℕ) : ℕ :=
  (if (garblers p τ a).testBit j then garbledBytes p else 0) + if (rowPanel p τ a).testBit j then rowBytes p else 0
end
/-- The value holds the moduli and the maps of the profile. -/
structure IsWalk (w : garble.Walk) (p : Profile) : Prop where
  whole : IsSmallModulus w.whole (M₀ p)
  primes : w.primes.val.length = 5 ∧ ∀ t (h : t < w.primes.val.length), IsSmallModulus w.primes.val[t].1 (primeAt p t) ∧
    w.primes.val[t].2.1.val = countFor (primeAt p t) ∧ w.primes.val[t].2.2.val = iota p t
  last : IsSmallModulus w.last.1 (lastPrime p) ∧ w.last.2.val = lastCount p
  arcs : nats w.arcs.val = (List.range (lastPrime p)).map (arcOf p)
  rows : w.rows.val.map (·.map (·.val)) = (List.range (lastPrime p)).map (laterRows p).idxOf?
  cells : w.cells.val = cells p

/-! ## Names and hashes -/
/-- nm, and H_a(label; i, j, k; x). -/
def attemptName (kid : Bytes) (x : Ident) : Bytes := kid ++ x.1 ++ le 1 x.2
def nameOf (n : garble.Name) : Bytes := attemptName (bytes n.kid.val) (bytes n.batch.val, n.index.val)
def hashOn (nm : Bytes) (label : String) (i j k : ℕ) (x : Bytes) : Tape := oracle label (nm ++ le 1 i ++ le 1 j ++ le 1 k ++ x)
/-- Part number i of n bytes, entry i of a vector modulo m, and the n residues f 0, f 1 and on. -/
def chunk (n : ℕ) (b : Bytes) (i : ℕ) : Bytes := (b.drop (n * i)).take n
def nth (m : ℕ) (l : List ℕ) (i : ℕ) : ZMod m := (l[i]! : ℕ)
def vecMod (m n : ℕ) (f : ℕ → ZMod m) : List ℕ := (List.range n).map fun i => (f i).val
section
variable (p : Profile) (nm : Bytes) (g : ℕ)
/-- The covers c_{t,x} and c_d of garbler g under a label. -/
def firstCover (t x : ℕ) (label : List ℕ) : Option (List ℕ) :=
  (manyBelowM (lastPrime p) (hashOn nm "frazil/first" g t x (packed (primeAt p t) label)) (lastCount p) 0).map (·.1)
def lastCover (d : ℕ) (label : List ℕ) : Bytes := read (hashOn nm "frazil/last" g d 0 (packed (lastPrime p) label)) 0 32
/-- ρ^b of garbler g for holder l, k^b of holder l, a bundle under its seed, and row i under a key. -/
def partOf (l b : ℕ) (key : Bytes) : Bytes := short key "frazil/part" (nm ++ le 1 g ++ le 1 l ++ le 1 b)
def keyOf (l b : ℕ) (parts : Bytes) : Bytes := read (hashOn nm "frazil/key" l b 0 parts) 0 64
def bundled (b : ℕ) (seed x : Bytes) : Bytes := under (hashOn nm "frazil/bundle" g b 0 seed) x
def coverRow (i : ℕ) (key x : Bytes) : Bytes := under (hashOn nm "frazil/cover" g i 0 key) x

/-! ## Tables -/
variable (K Δ : List ℕ)
/-- K_{g,p} + x Δ_{g,p}. -/
def primeLabel (t x : ℕ) : List ℕ := vecMod (primeAt p t) (countFor (primeAt p t)) fun i =>
  nth _ K i + (x : ZMod (primeAt p t)) * nth _ Δ i
/-- c_{t,0}, and the rows from 1 on of the table for prime number t. -/
def firstTable (Δ' : List ℕ) (t : ℕ) : Option (List ℕ × Bytes) := do
  let u ← (List.range (primeAt p t)).mapM fun x => firstCover p nm g t x (primeLabel p K Δ t x)
  pure (u[0]!, (List.range' 1 (primeAt p t - 1)).flatMap fun x =>
    packed (lastPrime p) (vecMod (lastPrime p) (lastCount p) fun i => nth _ u[x]! i - nth _ u[0]! i +
      (shareOf p t x : ZMod (lastPrime p)) * nth _ Δ' i))
/-- The tables that are sent, and the key of each arc. -/
def tables (seed : Tape) : Option (Bytes × List Bytes) := do
  let Δ' ← (manyBelowM (lastPrime p) seed (lastCount p) 0).map (·.1)
  let T ← (List.range 5).mapM (firstTable p nm g K Δ Δ')
  let cover (d : ℕ) := lastCover p nm g d (vecMod (lastPrime p) (lastCount p) fun i =>
    (d : ZMod (lastPrime p)) * nth _ Δ' i - ∑ t ∈ Finset.range 5, nth _ T[t]!.1 i)
  let key (i : ℕ) := cover (firstOf p i)
  pure (T.flatMap (·.2) ++ (laterRows p).flatMap fun d => xorBytes (cover d) (key (arcOf p d)), (List.range (cells p)).map key)
end

/-! ## What a holder appends to Commit -/
/-- A holder at the pass of a batch: its share, its layer keys, the streams of the batch, what it has made and the fresh bytes. -/
structure Garbling where
  share : Share
  layer : List Bytes
  source : Source
  made : items.Made
  fresh : Bytes
namespace Garbling
variable (x : Garbling) (a : ℕ)
abbrev p : Profile := x.share.group.profile
def me : ℕ := x.share.me.val
def nm : Bytes := attemptName (bytes x.share.group.kid.val) (bytes x.made.digest.val, a)
def garblers : ℕ := Frazil.garblers x.p x.made.order.turn.val a
def panel : ℕ := rowPanel x.p x.made.order.turn.val a
/-- The own seed σ^b = σ + b δ of a garbler. -/
def seed (b : ℕ) : Bytes :=
  kBytes (x.source.ownK (seedAt a x.me) (2 ^ x.me) + b * x.source.ownK (seedAt a x.me + 2) (2 ^ x.me))
/-- k^b, from the parts of all garblers. -/
def key (b : ℕ) : Bytes :=
  keyOf (x.nm a) x.me b ((rising (x.garblers a)).flatMap fun g => if g = x.me then x.seed a b else partOf (x.nm a) g x.me b x.layer[g]!)
def bundle (b : ℕ) : Bytes :=
  bundled (x.nm a) x.me b (x.seed a b) (((List.range x.p.n.val).erase x.me).flatMap fun l => partOf (x.nm a) x.me l b x.layer[l]!)
/-- The terms L_j (σ_g + b_i δ_g)(j), by i and then by g, in the slot of the kit. -/
def terms : Bytes :=
  let s := a % x.p.slots.val
  ((x.made.kits.val[a]?.map (nats ·.bits.val)).getD []).flatMap fun bit => (rising (x.garblers a)).flatMap fun g =>
    kBytes (weight (pointE (deg x.p)) (slotK x.p s) (x.panel a) x.me *
      (x.source.pointK (seedAt a g) s (2 ^ g) + inE (deg x.p) bit * x.source.pointK (seedAt a g + 2) s (2 ^ g)))
/-- The same under the pads with the other members of the row panel. -/
def rows : Bytes := ((rising (x.panel a)).erase x.me).foldl (init := x.terms a) fun r l =>
  under (prf x.layer[l]! "frazil/rows" (x.nm a ++ le 1 (min x.me l) ++ le 1 (max x.me l))) r
/-- The tables of a garbler, from its value of K, its value of Δ and fresh bytes, or the private seed of a sealed key. -/
def ownTables : Option (Bytes × List Bytes) :=
  tables x.p (x.nm a) x.me ((x.made.nonces.val[a]?.map (nats ·.own.val)).getD []) (nats x.made.own_step.val)
    ((x.made.nonces.val[a]?.bind (·.seed)).elim
      (oracle "frazil/garble" (x.fresh ++ bytes x.share.own.val ++ le 1 x.me ++ bytes x.made.digest.val ++ le 2 a))
      fun s => oracle "frazil/tables" (bytes x.share.group.kid.val ++ bytes s.val))
/-- Tables, bundles and covered rows at a garbler, rows at the other members of the row panel, and else nothing. -/
def sent : Option Bytes :=
  if (x.garblers a).testBit x.me then (x.ownTables a).map fun T => T.1 ++ x.bundle a 0 ++ x.bundle a 1 ++
    T.2.zipIdx.flatMap fun k => coverRow (x.nm a) x.me k.2 k.1 (chunk (32 * (late x.p + 1)) (x.rows a) k.2)
  else some (if (x.panel a).testBit x.me then x.rows a else [])
/-- The same for all attempts in order, and the keys k⁰ and k¹ of each. -/
def message : Option Bytes := ((List.range x.made.order.attempts.val).mapM x.sent).map List.flatten
def keys : List (List Bytes) := (List.range x.made.order.attempts.val).map fun a => [x.key a 0, x.key a 1]
end Garbling

/-! ## The terms of a body -/
/-- The terms of signer j among S for the garblers G, from its points of v, of each K_g and of all Δ. Each stream of pads comes with
whether it is added. -/
def bodyTerms (p : Profile) (j S G v : ℕ) (labels steps : List ℕ) (pads : List (Tape × Bool)) : Option Bytes := do
  let all := rising G
  let r ← pads.mapM fun t => (manyBelowM (M₀ p) t.1 (1 + 52 * all.length) 0).map fun y => (y.1, t.2)
  let pad (i : ℕ) : ZMod (M₀ p) := (r.map fun y => if y.2 then nth _ y.1 i else -nth _ y.1 i).sum
  let w := weight (pointM (M₀ p)) 0 S j
  let label (g i : ℕ) := w * (nth _ labels (52 * g + i) + (v : ZMod (M₀ p)) * nth _ steps (52 * all[g]! + i)) + pad (1 + (52 * g + i))
  pure (le 4 (w * v + pad 0).val ++ (List.range all.length).flatMap fun g =>
    (primes p).flatMap fun π => packed π ((List.range (countFor π)).map fun i => (label g i).val % π))

/-! ## The coordinator -/
/-- What it keeps of an attempt: the garblers, the tables and bundles of each, and the sum of the rows. -/
structure Garbled where (garblers : ℕ) (garbled : List Bytes) (rows : Bytes)
def tablesOf (l : garble.Left) : Garbled := ⟨l.garblers.val, l.garbled.val.map (bytes ·.val), bytes l.rows.val⟩
def FitTables (p : Profile) (L : Garbled) : Prop := L.garblers < 2 ^ p.n.val ∧ (rising L.garblers).length = late p + 1 ∧
  L.garbled.length = late p + 1 ∧ (∀ b ∈ L.garbled, b.length = garbledBytes p) ∧ L.rows.length = rowBytes p
section
variable (p : Profile)
/-- From the parts of all holders, if each has its length. -/
def keepParts (τ a : ℕ) (parts : List Bytes) : Except Abort Garbled :=
  let G := garblers p τ a
  if parts.length = p.n.val ∧ ∀ j < p.n.val, parts[j]!.length = garbleBytes p τ a j then
    .ok ⟨G, (rising G).map (parts[·]!.take (garbledBytes p)), (rising (rowPanel p τ a)).foldl (init := List.replicate (rowBytes p) 0)
      fun r j => xorBytes r (parts[j]!.drop (if G.testBit j then garbledBytes p else 0))⟩
  else .error .Malformed
/-- The terms of one signer, unless one is out of range. -/
def readTerms (b : Bytes) : Option (ℕ × List (List ℕ)) :=
  if b.length = termsBytes p ∧ number (b.take 4) < M₀ p then
    ((List.range (5 * (late p + 1))).mapM fun i =>
      unpacked (primeAt p (i % 5)) (countFor (primeAt p (i % 5))) (chunk 33 (b.drop 4) i)).map (number (b.take 4), ·)
  else none
/-- Their sums: v, and the label for each garbler and prime. -/
def sumTerms (terms : List Bytes) : Option (ℕ × List (List ℕ)) := (terms.mapM (readTerms p)).map fun l =>
  ((l.map (·.1)).sum % M₀ p, (List.range (5 * (late p + 1))).map fun i =>
    vecMod (primeAt p (i % 5)) (countFor (primeAt p (i % 5))) fun k => (l.map fun y => nth _ y.2[i]! k).sum)
/-- Row x of the table for prime number t. -/
def rowAt (table : Bytes) (t x : ℕ) : Option (List ℕ) :=
  if x = 0 then some (List.replicate (lastCount p) 0)
  else unpacked (lastPrime p) (lastCount p) (chunk 33 table (((primes p).take t).sum - t + (x - 1)))
variable (nm : Bytes)
/-- The key of garbler g for the arc of v, or none inside if a row is out of range. -/
def walkTo (g : ℕ) (table : Bytes) (v : ℕ) (labels : List (List ℕ)) : Option (Option Bytes) := do
  let u ← (List.range 5).mapM fun t => firstCover p nm g t (v % primeAt p t) labels[t]!
  pure do
    let r ← (List.range 5).mapM fun t => rowAt p table t (v % primeAt p t)
    let k := lastCover p nm g (endOf p v) (vecMod (lastPrime p) (lastCount p) fun i => ∑ t ∈ Finset.range 5, (nth _ r[t]! i - nth _ u[t]! i))
    pure (((laterRows p).idxOf? (endOf p v)).elim k fun row => xorBytes k (chunk 32 (table.drop (firstBytes p)) row))
variable (L : Garbled)
/-- The keys of all holders, if these are the seeds of the garblers for b. -/
def keysOf (seeds : Bytes) (b : ℕ) : List Bytes := (List.range p.n.val).map fun l =>
  keyOf nm l b ((rising L.garblers).zipIdx.flatMap fun g => if l = g.1 then chunk 32 seeds g.2 else
    chunk 32 (bundled nm g.1 b (chunk 32 seeds g.2) (chunk (32 * (p.n.val - 1)) (L.garbled[g.2]!.drop (tableBytes p)) b))
      (if g.1 < l then l - 1 else l))
end
/-- Row i with the covers under these keys taken off. -/
def uncovered (nm : Bytes) (L : Garbled) (i : ℕ) (keys : List Bytes) : Bytes :=
  ((rising L.garblers).zip keys).foldl (init := chunk (32 * (rising L.garblers).length) L.rows i) fun r y => coverRow nm y.1 i y.2 r
/-- The walk: the keys of all holders for b = 0 and for b = 1, or none inside if a term or a row is out of range. -/
def openKeys (g : Group) (x : Ident) (L : Garbled) (terms : List Bytes) : Option (Option (List Bytes × List Bytes)) :=
  let p := g.profile
  let nm := attemptName (bytes g.kid.val) x
  (sumTerms p terms).elim (some none) fun s => do
    let keys ← (rising L.garblers).zipIdx.mapM fun y => walkTo p nm y.1 L.garbled[y.2]! s.1 ((s.2.drop (5 * y.2)).take 5)
    pure ((keys.mapM id).map fun keys =>
      let seeds := uncovered nm L (arcOf p (endOf p s.1)) keys
      (keysOf p nm L seeds 0, keysOf p nm L seeds 1))

/-! ## Claims -/
variable [X : Ext]
abbrev asBytes (v : List (alloc.vec.Vec U8)) : List Bytes := v.map (bytes ·.val)
abbrev asKeys {n : Usize} (v : List (Array U8 n)) : List Bytes := v.map (bytes ·.val)

/-- **The public maps and the sizes.** -/
def Walks : Prop := Words64 → ∀ p, InTwo p → garble.Walk.new p ⦃ w => IsWalk w p ⦄ ∧
  (∀ w, IsWalk w p → ∀ v : U64, garble.Walk.end w v ⦃ r => r.val = endOf p v.val ⦄ ∧
    ∀ t : Usize, t.val < 5 → v.val < primeAt p t.val → garble.Walk.share w t v ⦃ r => r.val = shareOf p t.val v.val ⦄) ∧
  garble.term_bytes p ⦃ r => r.val = termsBytes p ⦄ ∧
  ∀ τ a j : Usize, τ.val < 2 ^ 32 → a.val < 2 ^ 32 → j.val < 32 →
    garble.sent_bytes p τ a j ⦃ r => r.val = garbleBytes p τ.val a.val j.val ∧ r.val < 2 ^ 15 ⦄

/-- **Tables, bundles and rows,** under any layer keys and on any seeds that the caller hands in. Each part has the length that the coordinator expects. -/
def Garbles : Prop := ∀ aes, Real X aes → ∀ sh k (layer : Slice (Array U8 32#usize)) made (fresh : Array U8 48#usize) without
    (out : alloc.vec.Vec U8), ShareOn Served sh → ¬ Three sh.group.profile → Seeded k → Serves k.terms sh.group.profile → k.me = sh.me →
  layer.val.length = sh.group.profile.n.val → FitMade sh.group.profile sh.me.val made → out.val.length < 2 ^ 60 →
  let x : Garbling := ⟨sh, asKeys layer.val, ofBatch aes k (bytes made.rid.val), made, bytes fresh.val⟩
  (∀ a < made.order.attempts.val, ∀ b ∈ x.sent a, b.length = garbleBytes x.p made.order.turn.val a x.me) ∧
  ∀ b ∈ x.message, garble.send sh k layer made fresh without out ⦃ own r =>
    bytes r.val = bytes out.val ++ b ∧ own.val.val.map (asKeys ·.val) = x.keys ⦄

/-- **The terms of a body,** on unread streams. -/
def Answers : Prop := Words64 → ∀ p, InTwo p → ∀ (j : Usize) (y : items.Attempt) (steps : Slice U32) (z : garble.Answer)
    (pads : Slice (mldsa.keccak.Stream × Bool)) (t : List (Tape × Bool)) (out : alloc.vec.Vec U8),
  j.val < p.n.val → z.signers.val < 2 ^ p.n.val → z.garblers.val < 2 ^ p.n.val → (rising z.garblers.val).length = late p + 1 →
  z.v.val < M₀ p → FitAttempt p y → Sized (52 * p.n.val) (M₀ p) steps.val → out.val.length < 2 ^ 60 →
  List.Forall₂ (fun s t => Gives s.1 t.1 0 ∧ s.2 = t.2) pads.val t →
  ∀ b ∈ bodyTerms p j.val z.signers.val z.garblers.val z.v.val (nats y.labels.val) (nats steps.val) t, b.length = termsBytes p ∧
    garble.terms p j (y, steps) z pads out ⦃ pads' r => bytes r.val = bytes out.val ++ b ∧ List.Forall₂ (fun s t => s.2 = t.2 ∧
      ∃ e ∈ manyBelowM (M₀ p) t.1 (1 + 52 * (late p + 1)) 0, Gives s.1 t.1 e.2) pads'.val t ⦄

/-- **The coordinator's calls.** keep and sums return on all bytes and parts. On tables that fit, as keep gives them, bytes returns, uncover returns for a row
under cells p and one key for each garbler, and keys_of for b under 2 and a seed for each garbler. walk_to (on five labels or more, with words under 2^32) and
open (on tables that fit) return where
the tables are long enough and the walk or the keys have a value (walkTo, openKeys), which they fail to have only if a stream of
BelowM runs out. -/
def Opens : Prop := Words64 → ∀ p, InTwo p →
  (∀ (τ a : Usize) (parts : Slice (alloc.vec.Vec U8)), τ.val < 2 ^ 32 → a.val < 2 ^ 32 → garble.keep p τ a parts ⦃ r =>
    Matches (fun l L => tablesOf l = L ∧ FitTables p L) r (keepParts p τ.val a.val (asBytes parts.val)) ⦄) ∧
  (∀ w terms, IsWalk w p → garble.sums p w terms ⦃ r =>
    r.map (fun y => (y.1.val, y.2.val.map (nats ·.val))) = sumTerms p (asBytes terms.val) ⦄) ∧
  ∀ l, FitTables p (tablesOf l) → garble.Left.bytes l ⦃ r => r.val = rowBytes p + (late p + 1) * garbledBytes p ⦄ ∧
    (∀ w n (g : Usize) (table : Slice U8) v (labels : Slice (alloc.vec.Vec U64)) y, IsWalk w p → tableBytes p ≤ table.val.length →
      5 ≤ labels.val.length → (∀ x ∈ labels.val, ∀ a ∈ x.val, a.val < 2 ^ 32) →
      walkTo p (nameOf n) g.val (bytes table.val) v.val (labels.val.map (nats ·.val)) = some y →
      garble.walk_to w n g table v labels ⦃ r => r.map (bytes ·.val) = y ⦄) ∧
    (∀ n (i : Usize) (keys : Slice (Array U8 32#usize)) without, i.val < cells p → keys.val.length = late p + 1 →
      garble.uncover n l i keys without ⦃ r => bytes r.val = uncovered (nameOf n) (tablesOf l) i.val (asKeys keys.val) ⦄) ∧
    (∀ n (seeds : Slice U8) (b : Usize), b.val < 2 → 32 * (late p + 1) ≤ seeds.val.length →
      garble.keys_of p n l seeds b ⦃ r => asKeys r.val = keysOf p (nameOf n) (tablesOf l) (bytes seeds.val) b.val ⦄) ∧
    ∀ (g : Group) (batch : Digest) (a : Usize) terms without y, g.profile = p →
      openKeys g (bytes batch.val, a.val) (tablesOf l) (asBytes terms.val) = some y →
      garble.open g (batch, a) l terms without ⦃ r => r.map (·.val.map (asKeys ·.val)) = y.map fun k => [k.1, k.2] ⦄

/-- **These are the maps of the model,** and each arc has a first row. -/
def WalkJoined : Prop := ∀ p, InTwo p → (∀ i < cells p, firstOf p i < lastPrime p) ∧ (laterRows p).length = lastPrime p - cells p ∧
  ∀ v : MoulinTables.Two.Fm (known p), endOf p v.val = MoulinTables.Two.digit (lastPrime p) v ∧
    (arcOf p (endOf p v.val) : ℤ) = MoulinTables.Two.arc (rowOf p) (lastPrime p) v % cells p

/-- **The walk finds the key.** On the tables of a garbler and the labels K + v Δ, it gives the key of the arc of v. -/
def WalkFinds : Prop := ∀ p, InTwo p → ∀ nm g K Δ seed T keys rest v, tables p nm g K Δ seed = some (T, keys) →
  T.length = tableBytes p ∧ walkTo p nm g (T ++ rest) v ((List.range 5).map fun t => primeLabel p K Δ t v) = some keys[arcOf p (endOf p v)]?

/-- **True seeds open the keys.** Let the holders x j share a group, a batch and symmetric layer keys, and let the coordinator keep what they
sent for attempt a. Then the seeds σ^b of the garblers give the keys k^b of all holders. -/
def SeedsOpen : Prop := ∀ p, InTwo p → ∀ (x : ℕ → Garbling) (parts : List Bytes) τ a nm L b, b < 2 →
  (∀ j < p.n.val, (x j).p = p ∧ (x j).me = j ∧ (x j).nm a = nm ∧ (x j).made.order.turn.val = τ ∧ (x j).sent a = parts[j]? ∧
    ∀ l < p.n.val, (x j).layer[l]! = (x l).layer[j]!) →
  keepParts p τ a parts = .ok L →
  keysOf p nm L ((rising L.garblers).flatMap fun g => (x g).seed a b) b = (List.range p.n.val).map fun l => (x l).key a b

/-- **Pads and covers come off.** In the same run, let keys hold the key of each garbler for arc i. Then row i shows the sum of the terms
of the row panel. -/
def RowsOpen : Prop := ∀ p, InTwo p → ∀ (x : ℕ → Garbling) (parts keys : List Bytes) τ a nm L, ∀ i < cells p,
  (∀ j < p.n.val, (x j).p = p ∧ (x j).me = j ∧ (x j).nm a = nm ∧ (x j).made.order.turn.val = τ ∧ (x j).sent a = parts[j]? ∧
    (∀ l < p.n.val, (x j).layer[l]! = (x l).layer[j]!) ∧ FitMade p j (x j).made ∧ a < (x j).made.order.attempts.val) →
  keepParts p τ a parts = .ok L → List.Forall₂ (fun g key => ∃ T ∈ (x g).ownTables a, T.2[i]? = some key) (rising L.garblers) keys →
  uncovered nm L i keys = (rising (rowPanel p τ a)).foldl (init := List.replicate (32 * (late p + 1)) 0)
    fun r j => xorBytes r (chunk (32 * (late p + 1)) ((x j).terms a) i)

end Refine.Frazil
