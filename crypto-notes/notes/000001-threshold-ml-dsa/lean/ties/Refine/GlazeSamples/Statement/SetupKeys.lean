import Rust.GlazeSamplesRounds.Funs.SetupKeys
import Refine.GlazeSamples.Statement.Inner
import Refine.GlazeSamples.Statement.Leaves
import Refine.GlazeSamples.Statement.Shape
import Refine.GlazeSamples.Statement.Tie
import Refine.GlazeSamples.Statement.Transfers
import Refine.GlazeLasting.Statement.SetupRounds
import Refine.GlazeLasting.Statement.SetupHonest
/-! # Values, samples, tags and keys of a set-up (step 6 of section 5 of specs/glaze-lasting-samples.md)

Tree τ < 40 serves column τ mod 20, and the first 20 trees are the deep ones. Entry i of tree τ stands at 9,984 τ + i, and its residue m at 4 τ + m.
key is the key of draws. Chains read SHAKE256, an outside call. A step has no value if a draw does not end. -/
noncomputable section
namespace Refine.GlazeSamples.Keys
open Aeneas Aeneas.Std Aeneas.Std.WP Rust glaze_lasting_samples Classical Finset
open Common (Bytes)
open Mldsa (read)
open Glaze (F Flow Runs Words64 text)
open GlazeJoined (cut)
open GlazeLasting (Alike AreZ DrawsIs IsZ Pairs PairsIs ZQ drawsQ need)
open GlazeLasting.Draws (chain near stream)
open GlazeLasting.Trees (Grown Names title)
open GlazeLasting.Setup (Go drawn tested)
open _root_.Refine.MoulinUnaided (RowsOf Stores)
open glaze_lasting (error.Abort zq.Zq)

/-! ## The text -/
def listOf {α : Type} (n : ℕ) (f : ℕ → α) : List α := (List.range n).map f
/-- What a prover commits to, with the rests of its samples and its vectors va. -/
structure Own where
  (secret masks rests : ℕ → ℤ)
  values : ℕ → ZQ
  V : ℕ → List ℕ
/-- Tags or keys of a pair: by tree on the own secret and on the mask values, the long ones by column, and those on the places. -/
structure Part where
  (trees masks long : ℕ → ℤ)
  table : ℕ → ZQ
structure Held where
  (missing digits : ℕ → ℤ)
  keys : Part
structure Fns where
  values : Pairs → Bytes → Bytes → List ZQ → (ℕ → F) → Option (List ZQ)
  own : Bytes → ℕ → Bytes → List ZQ → Option (Own × Bytes)
  commit : Own → Bytes → Bytes → ℕ → ℕ → Bytes → Except error.Abort (Part × Bytes × List ℕ)
  hold : Bytes → ℕ → ℕ → Bytes → Bytes → Bytes → Bytes → Go Held

def all : List (ℕ × ℕ) := [(0, 8207)]
def vectors (sid : Bytes) (prover : ℕ) : Option (ℕ → List ℕ) := Inner.public [sid, sid, le 1 prover ++ le 1 0, le 4 0] 39 all
/-- Depth, tree use and the number of leaf 0, for the deep trees (t = 0) and the others. -/
def depth (t : ℕ) : ℕ := if t = 0 then 6 else 5
def use (t : ℕ) : ℕ := if t = 0 then 0 else 3
def least (t : ℕ) : ℤ := if t = 0 then -32 else 0
def names (sid : Bytes) (prover verifier t : ℕ) : Names := GlazeLasting.Trees.names sid prover verifier (use t)
/-- The stream of the node at place y of tree τ, which is leaf y XOR δ. -/
def leaf (sid : Bytes) (prover verifier τ : ℕ) (nodes : Bytes) (δ y : ℕ) : Flow := let b := depth (τ / 20)
  Leaves.stream (Leaves.label sid prover verifier (use (τ / 20))) nodes (listOf (2 ^ b) fun y => title (τ % 20) b (y ^^^ δ)) y
/-- The sums over the leaves of tree τ under the weights w. -/
def vector (τ : ℕ) (f : ℕ → Flow) (w : ℕ → ℤ) (i : ℕ) : ℤ := ∑ y ∈ range (2 ^ depth (τ / 20)), w y * Leaves.entry (f y) i
def residue (τ : ℕ) (f : ℕ → Flow) (w : ℕ → ℤ) (m : ℕ) : ℤ := (∑ y ∈ range (2 ^ depth (τ / 20)), w y * Leaves.mask (f y) m) % Q2
/-- 32 times the part of the deep tree plus that of the other, for parts of n entries. -/
def byColumn (n : ℕ) (x : ℕ → ℤ) (i : ℕ) : ℤ := 32 * x i + x (20 * n + i)
def Fit (bits n : ℕ) (x : ℕ → ℤ) : Prop := ∀ i < n, -2 ^ (bits - 1) ≤ x i ∧ x i < 2 ^ (bits - 1)
/-- Differences plus 2^13 in 14 bits each, four in seven bytes, and difference i in such bytes. -/
def put (x : ℕ → ℤ) : Bytes := (List.range 2496).flatMap fun i => le 7 (∑ l ∈ range 4, (x (4 * i + l) + 2 ^ 13).toNat * 2 ^ (14 * l))
def got (b : Bytes) (i : ℕ) : ℤ := (number ((b.drop (7 * (i / 4))).take 7) / 2 ^ (14 * (i % 4)) % 2 ^ 14 : ℕ) - 2 ^ 13

section
variable [moulin_core.Ext] (G : Grown)
/-- The share of sk, Y, M and two masks. -/
def values (π : Pairs) (key dg : Bytes) (tied : List ZQ) (mask : ℕ → F) : Option (List ZQ) := do
  let M ← π.padQ "glaze-lasting/mask-pad" [dg] [0]
  let mu ← drawsQ (stream key "mu" 0) 2
  pure (tied ++ listOf 12 (fun l => (near (chain key "g" 0 18 0 12)[l]! (mask l) : ZQ)) ++ M ++ mu)
/-- The own secret, the mask values and the listed samples. -/
def own (sid : Bytes) (j : ℕ) (key : Bytes) (values : List ZQ) : Option (Own × Bytes) := (vectors sid j).map fun V =>
  let os i := (chain key "os" 0 1 0 9984)[i]!
  let c v := Packed.committed onQ (Inner.table V 39 all os v) values[v]! (chain key "er" 0 6 70400 8207)[v]!
  (⟨os, fun m => (number (read (stream key "mask" 0) (48 * m) 48) : ℤ) % Q2, fun v => (c v).2, (values[·]!), V⟩, Packed.samples 148 (listOf 8207 fun v => (c v).1.toNat))
/-- Toward verifier h, on both strings of 220 transfers: the tags, the message before the counters, and the counters. -/
def commit (o : Own) (sid key : Bytes) (j h : ℕ) (strings : Bytes) : Except error.Abort (Part × Bytes × List ℕ) := do
  let roots := cut 32 40 (read (stream key "root" h) 0 1280)
  let grown t := G.grow (names sid j h t) (depth t) ((roots.drop (20 * t)).take 20) ((cut 64 (20 * depth t) (strings.drop (64 * 120 * t))).map (cut 32 2))
  let f τ := leaf sid j h τ (G.leaves (names sid j h (τ / 20)) (depth (τ / 20)) (τ % 20) roots[τ]!) 0
  let moved τ i := o.secret i - vector τ (f τ) 1 i
  let trees x := vector (x / 9984) (f (x / 9984)) (· + least (x / 9984 / 20)) (x % 9984)
  let long := byColumn 9984 trees
  need ((∀ τ < 40, Fit 14 9984 (moved τ)) ∧ Fit 24 199680 long) .Nobody
  let y := Inner.dithered o.V 39 all long key "dt" h
  pure (⟨trees, fun x => residue (x / 4) (f (x / 4)) (· + least (x / 4 / 20)) (x % 4), long,
      fun i => Tags.tag onQ (y i) (Tags.counter onQ 8207 (fun v => y (i / 8207 * 8207 + v)) o.rests (i % 8207 / 28))⟩,
    grown 0 ++ grown 1 ++ (List.range 40).flatMap fun τ => put (moved τ) ++ packWide (listOf 4 fun m => (o.masks m - residue τ (f τ) 1 m) % Q2),
    Tags.counters onQ 8207 y o.rests)
/-- At verifier h, on its choices and strings, the message m and the listed samples of prover j. -/
def hold (sid : Bytes) (j h : ℕ) (choices strings m listed : Bytes) : Go Held := do
  let some counters := Packed.readCounters (20 * 294) (m.drop Shape.keys) | throw .Form
  let some samples := Packed.readSamples 148 8207 listed | throw .Form
  let part τ := m.drop (19200 + 17560 * τ)
  let moves x := number (((part (x / 4)).drop (17472 + 22 * (x % 4))).take 22)
  tested (need (∀ x < 160, moves x < Q2) .Form)
  let M t := (m.drop (10240 * t)).take (20 * (64 * depth t + 128)); let e t := (choices.drop (120 * t)).take (20 * depth t)
  let s t := cut 32 (20 * depth t) (strings.drop (32 * 120 * t))
  tested (need (∀ t < 2, G.Passes (names sid j h t) (depth t) (M t) (e t) (s t)) .Transfer)
  let δ τ := (G.digits (depth (τ / 20)) (e (τ / 20)))[τ % 20]!
  let f τ := let t := τ / 20; leaf sid j h τ (G.turned (names sid j h t) (depth t) (τ % 20) (G.digits (depth t) (e t))
    (G.paths (names sid j h t) (depth t) (M t) (e t) (s t))) (δ τ)
  let w τ y : ℤ := δ τ - (y ^^^ δ τ : ℕ); let ν τ : ℤ := δ τ + least (τ / 20)
  let trees x := let τ := x / 9984; vector τ (f τ) (w τ) (x % 9984) + ν τ * got (part τ) (x % 9984)
  let long := byColumn 9984 trees; let digits := byColumn 1 ν
  tested (need (Fit 24 199680 long) .Column)
  let V ← drawn (vectors sid j)
  pure ⟨ν, digits, trees, fun x => (residue (x / 4) (f (x / 4)) (w (x / 4)) (x % 4) + moves x * ν (x / 4)) % Q2, long,
    fun i => Tags.key onQ (digits (i / 8207)) samples[i % 8207]! (Inner.table V 39 all long i) counters[294 * (i / 8207) + i % 8207 / 28]!⟩
def spelled : Fns := ⟨values, own, commit G, hold G⟩
end

/-! ## The calls -/
def OwnIs (o : setup.keys.Own) (x : Own) : Prop := (Tie.Short o.secret.val 9984 x.secret ∧ Fit 9 9984 x.secret) ∧ Tie.Residues o.masks.val 4 x.masks ∧
  Tags.Holds IsZ o.values.val 8207 x.values ∧ (Tags.Bigs o.rests.val 8207 x.rests ∧ ∀ v < 8207, |x.rests v| < 2 ^ 150) ∧ Inner.IsPublic o.vectors 39 all x.V
def PartIs (s : setup.keys.Side) (x : Part) : Prop := Tie.SideIs s x.trees x.masks x.table ∧ Tags.Holds (·.val = ·) s.long.val 199680 x.long ∧ Fit 24 199680 x.long
def HeldIs (h : setup.keys.Held) (x : Held) : Prop := PartIs h.keys x.keys ∧ (Tags.Holds (·.val = ·) h.missing.val 40 x.missing ∧ ∀ τ < 40, |x.missing τ| ≤ 64) ∧
  Tags.Holds (·.val = ·) h.digits.val 20 x.digits ∧ Fit 11 20 x.digits

/-- **The calls of setup/keys.rs**, and hold on all bytes that hold the trees and differences. -/
class Laws [Ext] (K : outParam Fns) : Prop where
  values : ∀ {p π d key v R first} {S : RowsOf 1 8204} dg (tied : Slice zq.Zq), PairsIs p π → DrawsIs d key → AreZ tied.val v → v.length = 8192 → Stores R first S →
    Runs (setup.keys.values p d dg tied R) (K.values π key (bytes dg.val) v fun l => S.mask 0 (.ofNat _ (8192 + l))) fun r y => AreZ r.val y ∧ y.length = 8207
  own : ∀ {s a d key v} sid (j : Usize) (x : alloc.vec.Vec zq.Zq), ShapeIs s a → DrawsIs d key → AreZ x.val v → v.length = 8207 →
    Runs (setup.keys.Own.new s sid j d x) (K.own (bytes sid.val) j.val key v) fun r y => OwnIs r.1 y.1 ∧ text r.2 = y.2 ∧ y.2.length = 151830
  commit : ∀ {s a o x d key} sid (ends : Std.Array Usize 2#usize) (strings : Slice U8) (out : alloc.vec.Vec U8), ShapeIs s a → OwnIs o x → DrawsIs d key →
    ends.val[1]!.val < 32 → strings.length = 64 * 220 → out.length < 2 ^ 20 → o.commit s sid d ends strings out ⦃ r =>
      Alike (fun z y => PartIs z.1 y.1 ∧ text r.2 = text out ++ y.2.1 ∧ y.2.1.length = Shape.keys ∧ nats z.2.val = y.2.2 ∧ y.2.2.length = 20 * 294) r.1
        (K.commit x (bytes sid.val) key ends.val[0]!.val ends.val[1]!.val (bytes strings.val)) ⦄
  hold : ∀ {s a} sid (ends : Std.Array Usize 2#usize) (choices strings m listed : Slice U8), ShapeIs s a → choices.length = 220 → strings.length = 32 * 220 →
    Shape.keys ≤ m.length → m.length < 2 ^ 40 → Runs (setup.keys.hold s sid ends choices strings m listed)
      (K.hold (bytes sid.val) ends.val[0]!.val ends.val[1]!.val (bytes choices.val) (bytes strings.val) (bytes m.val) (bytes listed.val)).run (Alike HeldIs)

/-- **Step 6 is that of the text**, on the laws of the layers below. -/
def Claim : Prop := ∀ [Ext], Words64 → ∀ G [GlazeLasting.Arith.Laws] [GlazeLasting.Streams.Laws] [GlazeLasting.Streams.Wide] [GlazeLasting.Trees.Laws]
  [GlazeLasting.Trees.Grows G] [Transfers.Laws G] [Wide.Laws] [Packed.Laws] [Tags.Laws modQ onQ IsZ] [Leaves.Laws] [Inner.Laws] [Inner.Columns], Laws (spelled G)
/-- **An honest pair in step 6**, in the text. On transfers that agree and samples in their form, the verifier refuses the message of a prover only for
the range of its long keys. Otherwise each key on a tree, a mask value or a long entry is the number of the missing leaf, or the digit, times the own secret
or the mask value, less the tag. Statement/SetupHeld holds the pass and the keys on the places. -/
def Honest : Prop := ∀ [moulin_core.Ext] (o : Own) sid key j h strings p x m c listed z, GlazeLasting.Setup.Agree 220 strings p →
  commit GlazeLasting.Trees.grown o sid key j h strings = .ok (x, m, c) → (Packed.readSamples 148 8207 listed).isSome →
  (hold GlazeLasting.Trees.grown sid j h p.choices p.strings (m ++ Packed.counters c) listed).run = some z → z = .error .Column ∨ ∃ y, z = .ok y ∧
    (∀ τ < 40, (∀ i < 9984, y.keys.trees (9984 * τ + i) = y.missing τ * o.secret i - x.trees (9984 * τ + i)) ∧
      ∀ l < 4, y.keys.masks (4 * τ + l) ≡ y.missing τ * o.masks l - x.masks (4 * τ + l) [ZMOD Q2]) ∧
    ∀ c < 20, ∀ i < 9984, y.keys.long (9984 * c + i) = y.digits c * o.secret i - x.long (9984 * c + i)

end Refine.GlazeSamples.Keys
