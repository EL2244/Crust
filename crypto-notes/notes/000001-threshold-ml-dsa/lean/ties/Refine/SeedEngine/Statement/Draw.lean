import Refine.SeedEngine.Statement.Keyed
import Refine.SeedEngine.Statement.Sizes
import Refine.SeedEngine.Statement.Long
import Rust.SeedEngineDraw.Funs
/-! # Points and values from the long streams

Long streams in section 1 and positions in section 2 of specs/seed-engine.md, with the slots of section 9 and the pieces of section 1
of specs/serac.md and of specs/frazil.md. -/
noncomputable section
namespace Refine.SeedEngine.Batch
open Aeneas Aeneas.Std Aeneas.Std.WP Rust seed_engine Classical _root_.SeedEngine
open seed_engine.program hiding Ring Unit
open Common (Bytes)
open Refine.Mldsa (read)

/-- Holder j knows the values of the family. -/
def Owns : Family → ℕ → Prop
  | .All, _ => False
  | .Known p _, j => j = p.val
  | .One V, j => V.val.testBit j = false

/-- Lane i of the piece of bits or over K that starts at word a of a stream. -/
def pieceK (ring : Ring) (t : Tape) (a i : ℕ) : K :=
  if ring = .Bit then bitK ((number (read t (8 * (a + i / 64)) 8)).testBit (i % 64)) else kOf (read t (8 * (a + 4 * i)) 32)
/-- Lane i of the piece over F that starts at string a, where x gives the residue of each string. -/
def pieceF (x : ℕ → ℕ) (a i : ℕ) : F := fOf ((List.range 11).map fun c => x (a + 11 * i + c))
/-- String number s of eight bytes, or its spare, modulo P. -/
def primeAt (aes : Cipher) (form : keys.Long) (κ : Bytes) (s : ℕ) : ℕ :=
  let v := number (read (longTape aes form κ) (8 * s) 8)
  (if v < wideRoom then v else spareWide aes form κ (2 * s)) % wideP
/-- The same modulo the large prime. -/
def largeAt (aes : Cipher) (form : keys.Long) (κ : Bytes) (s : ℕ) : ℕ :=
  let v := number (read (longTape aes form κ) (8 * s) 8)
  (if v < Large.room Large.P then v else spareUnder aes form κ (2 * s) (Large.room Large.P)) % Large.P
/-- Unit number i of a region of strings or numbers. -/
def cellAt (aes : Cipher) (form : keys.Long) (κ : Bytes) (G : Region) (i : ℕ) : ℕ := match G.unit with
  | .String => residueAt aes form κ (4 * G.start.val + i)
  | .Prime | .Down => primeAt aes form κ (2 * G.start.val + i)
  | .Short => shortAt aes form κ (12 * G.start.val + i)
  | .Large => largeAt aes form κ (2 * G.start.val + i)
  | u => number (read (longTape aes form κ) (16 * G.start.val + unitBytes u * i) (unitBytes u))
/-- The second form of a piece. -/
def secondForm : program.Unit → ℕ → ℕ
  | .Up, r => 330 * q * (r % 2 ^ 17) + r % 2 ^ 17 / 2 ^ 16
  | .Down, r => 2 ^ 41 * r / wideP
  | _, r => r % 2 ^ 26
/-- The sum of g over the held sets U of the family of a region, where g reads U and the key of its stream. -/
def overSets {R : Type} [AddCommMonoid R] (k : keys.Keys) (rid : Bytes) (G : Region) (g : ℕ → Bytes → R) : R :=
  ∑ i ∈ Finset.range k.sets.val.length with InFamily G.family (nats k.sets.val)[i]!,
    g (nats k.sets.val)[i]! (kappa (keyList k.seeds)[i]! G.stream (bytes k.«name».val) (nats k.sets.val)[i]! rid)
/-- The sum of the pieces for the wire n at place a of the region G, held in h bits if it lies over 2^n. Each unit passes through form,
and the piece of U takes the factor w U. -/
def total (aes : Cipher) (k : keys.Keys) (rid : Bytes) (G : Region) (n : Node) (a h : ℕ) (form : ℕ → ℕ) (w : ℕ → Weights) : Vec :=
  let lanes := List.range n.count.val
  let x (κ : Bytes) (i : ℕ) : ℕ := form (cellAt aes k.terms.long κ G i)
  match n.ring with
  | .Residue => .q (lanes.map fun i => overSets k rid G fun U κ => (w U).q * x κ (a + i))
  | .F => .f (lanes.map fun i => overSets k rid G fun U κ => inF (w U).q * pieceF (x κ) a i)
  | .Z _ => .two h (lanes.map fun i => overSets k rid G fun U κ => (w U).l h * x κ (a + i))
  | .L _ => .two h (lanes.map fun i => overSets k rid G fun U κ => (w U).l h * along (genL h) 256 fun c => x κ (a + 256 * i + c))
  | .P => .big (lanes.map fun i => overSets k rid G fun U κ => (w U).p * x κ (a + i))
  | .Six => .six (lanes.map fun i => overSets k rid G fun U κ => inSix (w U).p * sixFrom ((List.range 6).map fun c => x κ (a + 6 * i + c)))
  | .Short => .ten (lanes.map fun i => overSets k rid G fun U κ => (w U).s * x κ (a + i))
  | .P26 => .p26 (lanes.map fun i => overSets k rid G fun U κ => inP (w U).s * pOf ((List.range 26).map fun c => x κ (a + 26 * i + c)))
  | .Large => .large (lanes.map fun i => overSets k rid G fun U κ => (w U).g * x κ (a + i))
  | .Large6 => .large6 (lanes.map fun i => overSets k rid G fun U κ =>
      Large.inSix (w U).g * Large.sixFrom ((List.range 6).map fun c => x κ (a + 6 * i + c)))
  | _ => .k (lanes.map fun i => overSets k rid G fun U κ => (w U).k * pieceK n.ring (longTape aes k.terms.long κ) (2 * G.start.val + a) i)
/-- φ_U at holder j for slot s, in all rings. Modulo P and the large prime it is taken for the point 0. -/
def phis (t : keys.Terms) (s j U : ℕ) : Weights := ⟨phi (pointE (degreeOf t)) (slotE t s) U j, phi pointQ (-s) U j,
  fun n => phi (pointZ (degreeOf t) n) (slotZ t n s) U j, phi pointP 0 U j, phi pointS (-s) U j, phi Large.pointP 0 U j⟩
/-- The memory after the wires of the regions in D are drawn. A point is the sum of the pieces, or of their second forms, times φ_U at
the slot of the region, and a value, where the holder knows it, the sum of the pieces. -/
def drawnOn (aes : Cipher) (P : Plan) (k : keys.Keys) (rid : Bytes) (D : ℕ → Prop) (x : Mem) : Mem :=
  { x with
    points := fun w => match (node P w).op with
      | .Drawn r a => let G := region P r.val
        if D r.val then total aes k rid G (node P w) a.val (heldBits P w) id (phis P.terms G.slot.val k.me.val) else x.points w
      | .Second r a => let G := region P r.val
        if D r.val then total aes k rid G (node P w) a.val (heldBits P w) (secondForm G.unit) (phis P.terms G.slot.val k.me.val)
        else x.points w
      | _ => x.points w
    values := fun w => match (node P w).op with
      | .Drawn r a => let G := region P r.val
        if D r.val ∧ Owns G.family k.me.val then total aes k rid G (node P w) a.val 0 id 1 else x.values w
      | _ => x.values w }
/-- The memory after the stream u is drawn under the name rid. -/
def drawn (aes : Cipher) (P : Plan) (k : keys.Keys) (u : Use) (rid : Bytes) : Mem → Mem :=
  drawnOn aes P k rid fun r => (region P r).stream = u

/-- The wires that take second forms from region r. -/
def seconds (P : Plan) (r : ℕ) : List ℕ := (List.range P.nodes.val.length).filter fun w => ∃ r' a, (node P w).op = .Second r' a ∧ r'.val = r
/-- Region r holds numbers or strings of eight bytes. All but plain strings take all sets. A copy follows its original, which holds
numbers and is no copy, and reads the same blocks. A small source lies in slot 0 and has one second form modulo P and then one modulo q. -/
def WideRegion (P : Plan) (r : ℕ) : Prop :=
  let G := region P r
  ((∃ n, Numbered n G.unit) ∨ G.unit = .Up ∨ G.unit = .Small ∨ G.unit = .Prime ∨ G.unit = .Down) ∧ (G.unit ≠ .Prime → G.family = .All) ∧
  (∀ c ∈ G.copy, c.val < r ∧ (region P c.val).copy = none ∧ ((∃ n, Numbered n G.unit) ∨ G.unit = .Small) ∧
    { region P c.val with slot := G.slot, copy := G.copy, apart := G.apart } = G) ∧
  (G.unit = .Small → G.copy = none → G.slot.val = 0 ∧ (seconds P r).map (fun w => (node P w).ring) = [.P, .Residue] ∧
    ∀ w r' a, (node P w).op = .Second r' a → r'.val = r → w < P.nodes.val.length → a.val + pieces (node P w) = G.len.val)
/-- Region r holds strings for the large prime. It takes all sets and is no copy. -/
def LargeRegion (P : Plan) (r : ℕ) : Prop := (region P r).unit = .Large ∧ (region P r).family = .All ∧ (region P r).copy = none
/-- The rules on regions that Program keeps outside runs, and a cap on first block plus length. Wires follow each other in their region, and a copy has
the unit of its original. -/
structure DrawOk (P : Plan) : Prop where
  units : ∀ r < P.regions.val.length,
    (region P r).unit = .Word ∨ (region P r).unit = .String ∨ (region P r).unit = .Short ∨ WideRegion P r ∨ LargeRegion P r
  regions : ∀ G ∈ P.regions.val, G.«name».1.val = 0 ∧ G.slot.val < P.terms.slots.val ∧
    G.start.val + G.len.val < cap ∧ ∀ p V, G.family = .Known p V → p.val < 32
  copies : ∀ G ∈ P.regions.val, ∀ c ∈ G.copy, (region P c.val).unit = G.unit
  apart : ∀ r < P.regions.val.length, ∀ r' < P.regions.val.length, let G := region P r; let G' := region P r'
    r ≠ r' → G.unit = .Prime → (G'.unit = .Word ∨ G'.unit = .String ∨ G'.unit = .Prime) → G.stream = G'.stream →
    G.start.val + blocksOf G.unit G.len.val ≤ G'.start.val ∨ G'.start.val + blocksOf G'.unit G'.len.val ≤ G.start.val
  order : ∀ w w' r a a', w < w' → w' < P.nodes.val.length → (node P w).op = .Drawn r a → (node P w').op = .Drawn r a' →
    a.val + pieces (node P w) ≤ a'.val
  second : ∀ w w' r a a', w < w' → w' < P.nodes.val.length → (node P w).op = .Second r a → (node P w').op = .Second r a' →
    (region P r.val).unit ≠ .Small → a.val + pieces (node P w) ≤ a'.val
/-- The part of Plain that draws need. A plan of sources alone meets it too. -/
structure Sourced (P : Plan) : Prop where
  terms : Valid P.terms
  lengths : P.nodes.val.length < cap ∧ P.regions.val.length < cap ∧ P.folds.val.length < cap
  nodes : ∀ w < P.nodes.val.length, NodeOk P w
  bits : checkBits P ≤ 41 ∧ ∀ f ∈ P.folds.val, ∀ n, f.ring = .L n → checkBits P = n.val

/-- A wire that takes pieces, or their second forms, fits its region. -/
def PieceOk (P : Plan) (w : ℕ) : Prop :=
  let n := node P w
  let fits (r a : Usize) := 0 < n.count.val ∧ n.count.val < cap ∧ r.val < P.regions.val.length ∧ a.val + pieces n ≤ (region P r.val).len.val
  match n.op with
  | .Drawn r a => fits r a ∧ RingOk n.ring ∧ FitsUnit n.ring (region P r.val).unit
  | .Second r a => fits r a ∧ (region P r.val).copy = none ∧ SecondUnit n.ring (region P r.val).unit
  | _ => True
/-- All that draws need, in batches and in runs, where regions have names, follow each other from multiples of 2^32 on, and start under block 2^50. -/
structure Drawable (P : Plan) : Prop where
  terms : Valid P.terms
  lengths : P.nodes.val.length < cap ∧ P.regions.val.length < cap ∧ P.folds.val.length < cap
  nodes : ∀ w < P.nodes.val.length, PieceOk P w
  bits : checkBits P ≤ 41 ∧ ∀ f ∈ P.folds.val, ∀ n, f.ring = .L n → checkBits P = n.val
  units : ∀ r < P.regions.val.length,
    (region P r).unit = .Word ∨ (region P r).unit = .String ∨ (region P r).unit = .Short ∨ WideRegion P r ∨ LargeRegion P r
  regions : ∀ G ∈ P.regions.val, G.slot.val < P.terms.slots.val ∧ (G.start.val < 2 ^ 50 ∧ G.len.val < cap) ∧
    ∀ p V, G.family = .Known p V → p.val < 32
  copies : ∀ G ∈ P.regions.val, ∀ c ∈ G.copy, (region P c.val).unit = G.unit
  apart : ∀ r < P.regions.val.length, ∀ r' < P.regions.val.length, let G := region P r; let G' := region P r'
    r ≠ r' → G.unit = .Prime → (G'.unit = .Word ∨ G'.unit = .String ∨ G'.unit = .Prime) → G.stream = G'.stream →
    G.start.val + blocksOf G.unit G.len.val ≤ G'.start.val ∨ G'.start.val + blocksOf G'.unit G'.len.val ≤ G.start.val
  order : ∀ w w' r a a', w < w' → w' < P.nodes.val.length → (node P w).op = .Drawn r a → (node P w').op = .Drawn r a' →
    a.val + pieces (node P w) ≤ a'.val
  second : ∀ w w' r a a', w < w' → w' < P.nodes.val.length → (node P w).op = .Second r a → (node P w').op = .Second r a' →
    (region P r.val).unit ≠ .Small → a.val + pieces (node P w) ≤ a'.val

/-- The outside call to_line, which places a buffer at a line of the cache, returns. It may give any number. The translation reads it
as a function of the words, while the real call reads their address. -/
def Aligns (X : Ext) : Prop := ∀ s, ext.to_line s ⦃ _ => True ⦄

/-- draw sets the points and the known values of all wires of one stream, and changes nothing else. -/
def DrawsAll : Prop := Words64 → ∀ (X : Ext) aes, Aes X aes → Aligns X → ∀ P k s x u (rid : Array U8 64#usize), Sourced P → DrawOk P → Keyed k →
  k.terms = P.terms → Stands P s x → draw.draw k P u rid s ⦃ s' => Stands P s' (drawn aes P k u (bytes rid.val) x) ⦄

/-- outside draws the sources of a plan with no places, on keys of its kind of family that are sealed if it has guards (GuardedAs), from the stream release, and its readers give them. -/
def DrawsOutside : Prop := Words64 → ∀ (X : Ext) aes, Aes X aes → Aligns X → ∀ P k (id : Array U8 64#usize), Sourced P → DrawOk P → Keyed k →
  k.terms = P.terms → (P.covered = true ↔ k.tag.digest.val ≠ []) → k.tag.signers.val = 0 → P.publics.val = [] → P.steps.val = [] → GuardedAs P k → draw.outside k P id ⦃ o =>
    let x := drawn aes P k .Release (bytes id.val) ⟨fun _ => .none, fun _ => .none, fun _ => .none, fun _ => .none, []⟩
    ∀ w : Usize, w.val < P.nodes.val.length → let ring := (node P w.val).ring
      (ring = .K → draw.Outside.k o w ⦃ l => elsK l.val = (x.points w.val).ks ⦄ ∧ draw.Outside.known_k o w ⦃ l => elsK l.val = (x.values w.val).ks ⦄) ∧
      (draw.Outside.f o w ⦃ l => RedF l.val ∧ elsF l.val = (x.points w.val).fs ⦄ ∧
        draw.Outside.known_f o w ⦃ l => RedF l.val ∧ elsF l.val = (x.values w.val).fs ⦄) ∧
      (ring = .P → draw.Outside.p o w ⦃ l => RedP l.val ∧ l.val.map resP = (x.points w.val).ps ⦄ ∧
        draw.Outside.known_p o w ⦃ l => RedP l.val ∧ l.val.map resP = (x.values w.val).ps ⦄) ∧
      (ring = .Large → draw.Outside.p o w ⦃ l => Large.RedP l.val ∧ l.val.map Large.resP = (x.points w.val).larges ⦄) ⦄

/-- draw_among does the same for the regions of one name with numbers from a up to b. A copy of numbers in this stream comes with its original. -/
def DrawsAmong : Prop := Words64 → ∀ (X : Ext) aes, Aes X aes → Aligns X → ∀ P k s x u (id a b : Usize) (rid : Array U8 64#usize),
  Drawable P → Keyed k → k.terms = P.terms → Stands P s x → b.val ≤ P.regions.val.length →
  (∀ r, a.val ≤ r → r < b.val → (region P r).stream = u → WideRegion P r → ∀ c ∈ (region P r).copy, a.val ≤ c.val) →
  draw.draw_among k P u (id, a, b) rid s ⦃ s' => Stands P s' (drawnOn aes P k (bytes rid.val)
    (fun r => a.val ≤ r ∧ r < b.val ∧ (region P r).stream = u ∧ (region P r).«name».1 = id) x) ⦄

/-- **These sums are the points of the model,** on keys with no seal (by ReadsBare draws read none). For seeds given by a function of the set, a sum with the factors φ_U is Points.point
on the pieces, which are zero outside the family. In F the factors are those of the images of the points modulo q. -/
def Pointed : Prop := (∀ a U j, inF (phi pointQ a U j) = phi (fun l => inF (pointQ l)) (inF a) U j) ∧
  ∀ (k : keys.Keys) (rid : Bytes) (G : Region) (seed : ℕ → Bytes), Fit k → keyList k.seeds = (nats k.sets.val).map seed →
  ∀ (R : Type) [CommRing R] (π : Points (Fin k.terms.n.val) R) (x : ℕ → R), (∀ j, π.x j = x j) → ∀ (a : R) (piece : Bytes → R)
    (j : Fin k.terms.n.val), j.val = k.me.val →
    overSets k rid G (fun U κ => phi x a U j * piece κ) = π.point (f := k.terms.f.val) a (fun U =>
      let V := ∑ l ∈ U.1, 2 ^ l.val
      if InFamily G.family V then piece (kappa (seed V) G.stream (bytes k.«name».val) V rid) else 0) j

end Refine.SeedEngine.Batch
