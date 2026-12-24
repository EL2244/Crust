import Refine.GlazeSamples.Statement.Prover
import Refine.GlazeSamples.Statement.Weigh
import Refine.GlazeSamples.Statement.Inner
import Refine.GlazeSamples.Statement.Bytes
/-! # The steps of the proof of a score (section 7 of specs/glaze-lasting-samples.md)

A step has no value if a draw by rejection does not end, and a refusal is a value. Chains read SHAKE256, an outside call with no law. Attempts enter salt and noise modulo 2^32,
the prover enters vectors, and prover and verifier enter lanes and hash, modulo 2^8, and the block enters vectors modulo 2^32. No claim is on soundness, on hiding or on the chance that trials run out. -/
noncomputable section
namespace Refine.GlazeSamples.Prover
open Aeneas Aeneas.Std Rust Classical Finset
open Common (Bytes)
open Mldsa (read)
open Glaze (F Flow Words64 cshake digest draws eight sq stream text)
open Glaze.Argument (many sample)
open GlazeJoined (Fail residues)
open GlazeLasting (Draws.chain Draws.key Draws.stream drawsP)
open GlazeLasting.Merged (Block Leaf)
open Score
variable [moulin_core.Ext]

/-- The vectors of the block for the places below stop, and the key of draws under a label. -/
def vectors (P : Places) (stop : ℕ) : Option (ℕ → List ℕ) := Inner.public [P.setup, P.run, le 1 P.prover ++ le 1 2, le 4 P.block] 39 [(0, stop)]
def keyOf (l : String) (ctx seed : Bytes) (P : Places) : Bytes := Draws.key (digest cshake l [ctx, seed]) P.run
/-- Samples and rests of the values w at the places from first on, under the noise (title, k). -/
def commit (V : ℕ → List ℕ) (os : List ℤ) (key : Bytes) (title : String) (k first : ℕ) (w : List F) : List (ℤ × ℤ) :=
  (List.range w.length).map fun i => Packed.committed onP (Inner.value V 39 (os[·]!) (first + i)) w[i]! (Draws.chain key title k 6 70400 w.length)[i]!
def packed (x : List ℤ) : Bytes := Packed.samples 59 (x.map Int.toNat)
def saltOf (key : Bytes) (a : ℕ) : Bytes := read (Draws.stream key "salt" a) 0 32
def leafDigest (ctx : Bytes) (a : ℕ) (salt samples : Bytes) : Bytes := read (stream cshake "glaze-samples/leaf" [ctx, eight a, salt, samples]) 0 48
def leaves (P : Places) (os : List ℤ) (b : Block) (first : ℕ) (x : List Leaf) : Option (List Bytes) := (vectors P 400).map fun V =>
  let key := keyOf "glaze-samples/block-draws" b.context b.seed P
  x.zipIdx.map fun (y, k) => leafDigest b.context (first + k) (saltOf key (first + k)) (packed ((commit V os key "leaf" (first + k) 0 (leafValues b.kappa y)).map (·.1)))
def testMatrix (s : Input) (leaf first : List ℤ) : Option (List ℤ) := matrix (stream cshake "glaze-samples/matrix" [s.binding, packed leaf, packed first])

/-- A kept trial: the values of the first stage, their samples and rests, G and z. -/
structure Kept where
  values : List F
  sent : List (ℤ × ℤ)
  (G z : List ℤ)
/-- At most n trials, from the number t and the place i of the stream D on, for the roots g and the vector x. -/
def trials (s : Input) (V : ℕ → List ℕ) (os : List ℤ) (key : Bytes) (leaf : List ℤ) (g : List F) (x : List ℤ) (D : Flow) : ℕ → ℕ → ℕ → Option (Option Kept)
  | 0, _, _ => some none
  | n + 1, t, i => do
    let (y, i) ← many 59 (maskEntry D) i
    let e : ℤ := 1 - 2 * (number (read D i 8) % 2 : ℕ)
    let values := residues (y ++ [e]) ++ g
    let sent := commit V os key "first" t 400 values
    let G ← testMatrix s leaf (sent.map (·.1))
    let v := times G x; let z := (List.range 59).map fun j => y[j]! + e * v[j]!
    if Keeps z v D (i + 8) then pure (some ⟨values, sent, G, z⟩) else trials s V os key leaf g x D n (t + 1) (i + 56)
/-- pd, the context of the tags and the weights, from the listed part, which begins with a path of so many bytes, and its samples. -/
def formed (s : Input) (listed : Bytes) (path : ℕ) (all : List ℤ) : Option (Bytes × Bytes × List Kq) := do
  let f := stream cshake "glaze-samples/weights"
    [s.binding, packed (all.take 400), packed ((all.drop 400).take 66), listed.drop (listed.length - 185), packed (all.drop 466)]
  let n := count s.row.slack - 385
  let (x, _) ← draws (sample f) (5 * n) 64
  pure (read f 0 64, digest cshake "glaze-samples/proof-string" [read f 0 64, listed.take (path + 32)], Kq.group x n)
/-- Five lanes on m places, each with 1 at its own mask and 0 at the other masks. -/
def lanes (pd : Bytes) (prover h : ℕ) (masks counters : Bytes) (m : ℕ) : Option (List (List F)) :=
  (draws (draws (sample (stream cshake "glaze-samples/columns" [pd, le 1 prover ++ le 1 h, masks, counters])) (m - 5)) 5 0).map fun x =>
    x.1.zipIdx.map fun (l, i) => l ++ (List.range 5).map fun j => if j = i then 1 else 0
/-- The sums of the column test on a table, by column and lane, and U_0, packed as one list. -/
def sums (column : ℕ → F) (u : Kq) : Bytes := onP.packed ((List.range 100).map column ++ List.ofFn u.coords)
def column (L : List (List F)) (m : ℕ) (table : ℕ → F) (j : ℕ) : F := Tags.laneSum m ((L[j % 5]!)[·]!) table (j / 5)
/-- The listed places and slice i, and the joined tag or key at place v of a table on m places. -/
def parts (n i : ℕ) : List (ℕ × ℕ) := [(0, n), (557 + 20 * i, 20)]
def joined (m : ℕ) (table : ℕ → F) (v : ℕ) : Kq := .of (Tags.joinK fun c => table (c * m + v))

/-- Tag j of the table toward verifier h on n listed places and slice i, on the rests rs. -/
def tagAt (V : ℕ → List ℕ) (key : Bytes) (rs : List ℤ) (n i h : ℕ) (long : List ℤ) (j : ℕ) : F :=
  let m := n + 20; let y := Inner.dithered V 39 (parts n i) (long[·]!) key "dither" h
  Tags.tag onP (y j) (Tags.counter onP m (fun v => y (j / m * m + v)) (rs[·]!) (j % m / 28))

/-- What a prover holds after the listed part. -/
structure Listed where
  (values : List F) (rests G z : List ℤ) (pd context : Bytes) (chi : List Kq)
/-- The handed part toward verifier h on slice i, under its long tags. -/
def hand (s : Input) (P : Places) (V : ℕ → List ℕ) (os : List ℤ) (key : Bytes) (x : Listed) (i h : ℕ) (long : List ℤ) : Option Bytes := do
  let n := x.values.length; let m := n + 20
  let masks ← drawsP (Draws.stream key "mask" i) 20
  let sent := commit V os key "masks" i (557 + 20 * i) masks
  let w := x.values ++ masks; let rs := x.rests ++ sent.map (·.2)
  let y := Inner.dithered V 39 (parts n i) (long[·]!) key "dither" h
  let counters := Packed.counters (Tags.counters onP m y (rs[·]!))
  let tags := tagAt V key rs n i h long
  let L ← lanes x.pd P.prover h (packed (sent.map (·.1))) counters m
  let U := proven s (split cshake s) x.G x.z x.chi (joined m tags) (x.values[·]!) (maskKey fun c => joined m tags (n + c)) ((Kq.group masks 3)[·]!)
  let message := packed (sent.map (·.1)) ++ onP.packed (L.map (fun l => ∑ v ∈ range m, l[v]! * w[v]!) ++ U.tail.flatMap (List.ofFn ·.coords)) ++ counters
  pure (message ++ Packed.sums x.context P.prover h message (sums (column L m tags) U[0]!))
def prove (s : Input) (P : Places) (os : List ℤ) (b : Block) (x : Leaf) (r : ℤ) (path seed : Bytes) (dest : List (ℕ × Partner)) : Option (Except Fail Proof) :=
  if ¬ s.Formed ∨ s.context ≠ b.context then some (.error .form) else
  match witness s (split cshake s) b.kappa x r with
  | none => some (.error .witness)
  | some (w, v) => do
    let V ← vectors P (557 + 20 * dest.length)
    let block := keyOf "glaze-samples/block-draws" b.context b.seed P; let key := keyOf "glaze-samples/call-draws" b.context seed P
    let leaf := commit V os block "leaf" s.attempt 0 (w.take 400)
    let some k ← trials s V os key (leaf.map (·.1)) ((w.drop 460).take 6) v (stream cshake "glaze-samples/trial" [b.context, seed]) 4096 0 0 | pure (.error .tries)
    let all := leaf ++ k.sent ++ commit V os key "second" 0 466 (w.drop 466)
    let listed := path ++ saltOf block s.attempt ++ packed (all.map (·.1)) ++ Packed.samples 25 (k.z.map fun a => (a + 2 ^ 24).toNat)
    let (pd, context, chi) ← formed s listed path.length (all.map (·.1))
    let y : Listed := ⟨w.take 400 ++ k.values ++ w.drop 466, all.map (·.2), k.G, k.z, pd, context, chi⟩
    pure (.ok ⟨listed, context, ← dest.zipIdx.mapM fun ((h, p), i) => hand s P V os key y i h p.tags.long⟩)

/-- A proof that has passed the tests that read no digit, but those of path and tag. -/
structure Read where
  (s : Input) (P : Places) (leaf context pd handed : Bytes) (G z samples : List ℤ) (chi : List Kq) (counters : List ℕ) (opened : List F)
/-- The samples of both parts, z, the counters and the 20 residues, each in its count and range. -/
def fields (n : ℕ) (listed handed : Bytes) : Option (List ℤ × List ℤ × List ℕ × List F) := do
  let all ← Packed.readSamples 59 n (listed.take (listed.length - 185))
  let masks ← Packed.readSamples 59 20 (handed.take 148)
  let counters ← Packed.readCounters (20 * ((n + 47) / 28)) ((handed.take (handed.length - 64)).drop 258)
  let z ← Packed.readSamples 25 59 (listed.drop (listed.length - 185))
  let opened ← Packed.readSamples 44 20 ((handed.take 258).drop 148)
  if ∀ x ∈ opened, x < Moulin.P then pure ((all ++ masks).map Nat.cast, z.map fun a : ℕ => (a : ℤ) - 2 ^ 24, counters, opened.map Nat.cast) else none
def readProof (s : Input) (P : Places) (path : ℕ) (listed handed : Bytes) : Option (Option Read) :=
  if ¬ s.Formed ∨ listed.length ≠ path + listedBytes s.row ∨ handed.length < 322 then some none else
  let n := count s.row.slack
  match fields n (listed.drop (path + 32)) handed with
  | none => some none
  | some (all, z, counters, opened) => if bound < sq z then some none else do
    let G ← testMatrix s (all.take 400) ((all.drop 400).take 66)
    let (pd, context, chi) ← formed s listed path (all.take n)
    pure (some ⟨s, P, leafDigest s.context s.attempt ((listed.drop path).take 32) (packed (all.take 400)), context, pd, handed, G, z, all, chi, counters, opened⟩)
/-- Key j of the table on a proof that was read. -/
def keyAt (V : ℕ → List ℕ) (x : Read) (i : ℕ) (p : Partner) (j : ℕ) : F := let n := count x.s.row.slack; let m := n + 20
  Tags.key onP p.digits[j / m]! x.samples[j % m]! (Inner.table V 39 (parts n i) (p.keys.long[·]!) j) x.counters[(m + 27) / 28 * (j / m) + j % m / 28]!
/-- The digit test fails at verifier h with slice i, on its digits and long keys. -/
def fails (x : Read) (h i : ℕ) (p : Partner) : Option Bool := do
  let n := count x.s.row.slack; let m := n + 20; let message := x.handed.take (x.handed.length - 64); let d (c : ℕ) : ℤ := p.digits[c]!
  let V ← vectors x.P (557 + 20 * (i + 1))
  let keys := keyAt V x i p
  let L ← lanes x.pd x.P.prover h (message.take 148) (message.drop 258) m
  let u := solved x.s (split cshake x.s) x.G x.z x.chi (joined m keys) (.of (Tags.joinK (d ·))) (maskKey fun c => joined m keys (n + c)) ((Kq.group (x.opened.drop 5) 3)[·]!)
  pure (Packed.sums x.context x.P.prover h message (sums (fun j => column L m keys j - d (j / 5) * x.opened[j % 5]!) u) ≠ x.handed.drop (x.handed.length - 64))
/-- **What prove gives is read, opens the leaf of leaves, and passes the digit test on true keys.** Values, samples, rests and counters are those of the prover's steps, and
values from place 400 on are bound through samples and handed bytes. That each key
is tag plus digit times value is a premise. -/
def Complete : Prop := ∀ s P os (b : Block) (x : Leaf) r path seed dest y, b.kappa.length = 128 → x.a.length = 257 → prove s P os b x r path seed dest = some (.ok y) →
  let key := keyOf "glaze-samples/call-draws" b.context seed P; let n := count s.row.slack; let block := keyOf "glaze-samples/block-draws" b.context b.seed P
  ∃ V w t all, vectors P (557 + 20 * dest.length) = some V ∧ w.values.length = n ∧ w.values.take 400 = leafValues b.kappa x ∧
    all = commit V os block "leaf" s.attempt 0 (w.values.take 400) ++ commit V os key "first" t 400 ((w.values.drop 400).take 66) ++ commit V os key "second" 0 466 (w.values.drop 466) ∧
    w.rests = all.map (·.2) ∧ ∀ i (_ : i < dest.length), let h := dest[i].1; let long := dest[i].2.tags.long
    hand s P V os key w i h long = some y.handed[i]! ∧ ∃ ρ, readProof s P path.length y.listed y.handed[i]! = some (some ρ) ∧ ρ.context = y.context ∧
    leaves P os b s.attempt [x] = some [ρ.leaf] ∧ ∀ masks ∈ drawsP (Draws.stream key "mask" i) 20,
      ρ.samples = (all ++ commit V os key "masks" i (557 + 20 * i) masks).map (·.1) ∧
      ρ.counters = Tags.counters onP (n + 20) (Inner.dithered V 39 (parts n i) (long[·]!) key "dither" h) ((w.rests ++ (commit V os key "masks" i (557 + 20 * i) masks).map (·.2))[·]!) ∧
      ∀ p : Partner,
      (∀ j < 20 * (n + 20), keyAt V ρ i p j = tagAt V key (w.rests ++ (commit V os key "masks" i (557 + 20 * i) masks).map (·.2)) n i h long j +
        (p.digits[j / (n + 20)]! : ℤ) * (w.values ++ masks)[j % (n + 20)]!) → fails ρ h i p = some false

open glaze_lasting_samples
structure ReadIs (r : relation.Read) (x : Read) : Prop where
  (input : input r.st = x.s ∧ InputOk r.st ∧ x.s.Formed ∧ x.s.Short) (places : PlacesIs r.places x.P)
  (strings : GlazeLasting.Relation.Short r.leaf x.leaf ∧ bytes r.context.val = x.context ∧ bytes r.pd.val = x.pd ∧ text r.handed = x.handed)
  (sizes : 322 ≤ x.handed.length ∧ x.handed.length < 2 ^ 32) (weights : Weighs r.weights x.s x.G x.z x.chi)
  (samples : Bigs r.samples.val x.samples ∧ x.samples.length = count x.s.row.slack + 20 ∧ ∀ y ∈ x.samples, 0 ≤ y ∧ y < 2 ^ 59)
  (counters : nats r.counters.val = x.counters ∧ x.counters.length = 20 * ((count x.s.row.slack + 47) / 28))
  (opened : MoulinUnaided.Wire.Holding r.opened.val x.opened ∧ x.opened.length = 20)
end Refine.GlazeSamples.Prover

namespace Refine.GlazeSamples.Prover
open glaze_lasting_samples (Ext)
def text [Ext] : Fns := ⟨Read, ReadIs, (·.leaf), (·.context), leaves, prove, readProof, fails⟩
/-- **The calls of relation.rs compute the text**, on the laws of the layers below. -/
def Claim : Prop := ∀ [Ext], Glaze.Words64 → ∀ [GlazeLasting.Streams.Laws] [GlazeLasting.Streams.Wide] [Wide.Laws] [Quintic.Laws] [Packed.Laws]
  [Tags.Laws modP onP IsP] [Tags.Joins] [Inner.Laws] [Inner.Columns] [Score.Values] [Score.Signed] [Score.Weigh], Sized ∧ Laws text
end Refine.GlazeSamples.Prover
