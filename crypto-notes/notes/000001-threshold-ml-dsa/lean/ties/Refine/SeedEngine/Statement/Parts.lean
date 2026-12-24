import Refine.SeedEngine.Statement.Terms
import Refine.SeedEngine.Statement.Sizes
/-! # Pads of Verdict, byte forms of parts, cuts and the last reads of wires

Steps 3 and 4 of Algorithm 2 and Algorithm 5 in specs/seed-engine.md. -/
noncomputable section
namespace Refine.SeedEngine.Batch
open Aeneas Aeneas.Std Rust seed_engine Classical
open seed_engine.program hiding Ring Unit
open Common (Bytes)

/-! ## Verdict -/
/-- The parts hold one element of each ring. -/
def AreParts (rings : List Ring) (parts : List terms.Part) (v : List Vec) : Prop :=
  parts.length = rings.length ∧ v.length = rings.length ∧ ∀ i (h : i < parts.length), IsPart rings[i]! 1 parts[i] v[i]!
/-- One element of each ring in turn, from place i of a stream. -/
def nextVecs (t : Tape) : ℕ → List Ring → Option (List Vec)
  | _, [] => some []
  | i, ring :: rest => (nextVec t i ring 1).bind fun a => (nextVecs t a.2 rest).map (a.1 :: ·)
/-- The elements v with the pads toward target u from the streams of the pairs with the holders ends. -/
def covered (k : keys.Keys) (rings : List Ring) (u : ℕ) (g : Bytes) (ends : List ℕ) (v : List Vec) : Option (List Vec) :=
  ends.foldlM (init := v) fun v l =>
    (nextVecs (tape k l "seed-engine/verdict" (le 1 u ++ g)) 0 rings).map (List.zipWith (Vec.move (k.me.val < l)) v)
/-- Minus one public element of each ring. -/
def negated (rings : List Ring) (b : Bytes) : Option Bytes :=
  (rings.zipIdx.mapM fun a => (decode a.1 1 ((b.drop (eachBytes (rings.take a.2))).take (ringBytes a.1 1))).map fun v =>
    encode 0 a.1 v.neg).map List.flatten

/-! ## Cuts -/
/-- Group g of the padded terms d is void. -/
def Void (k : Cut) (d : List ℕ) (g : ℕ) : Prop := ∃ i < k.group.val, d[k.group.val * g + i]! = q - 1
/-- One bit for each group, and one cell for each lane. -/
def voids (k : Cut) (d : List ℕ) : List ℕ := (List.range (d.length / k.group.val)).map fun g => if Void k d g then 1 else 0
def cells (k : Cut) (d : List ℕ) : List ℕ := d.mapIdx fun i a => if Void k d (i / k.group.val) then 0 else a / ((q - 1) / 2 ^ k.bits.val)

/-! ## Last reads -/
/-- The wires whose points the engine reads, each with a round after which it does so. Points of masks, of outputs and in other rings
than bits are never dropped. -/
def readers (P : Plan) : List (ℕ × ℕ) :=
  let first := P.folds.val[0]!
  let folded := P.weighed.val + (if first.blocks.val = [] then 0 else 1) + first.split.toNat
  ((List.range P.nodes.val.length).flatMap fun i => let n := node P i
    (operands n.op).map (·, n.ready.val) ++ [(i, if n.ring = .Bit ∧ n.output = false then n.ready.val else Usize.max)]) ++
  (P.lines.val.flatMap fun l => (l.form.products.val.flatMap fun p => [(p.1.val, folded), (p.2.val, folded)]) ++
    (l.form.linear.toList ++ l.wire.toList ++ l.parts.val ++ l.dot.toList.flatMap fun d => [d.left.wire, d.right.wire]).map
      (·.val, P.weighed.val)) ++
  (P.steps.val.flatMap fun s => (s.mask.toList ++ s.also.val.map (·.1)).map (·.val, Usize.max)) ++
  P.link.toList.flatMap fun k => ((P.numbers.val.flatMap fun n => n.bits.val.map (·.1)) ++
    k.dealers.val.flatMap fun d => d.sums.val.flatMap fun s => [s.nu_bits, s.quotients]).map (·.val, k.after.val + 4)
/-- The last round after which the points of wire w are read. -/
def lastRead (P : Plan) (w : ℕ) : ℕ := (((readers P).filter (·.1 = w)).map (·.2)).foldr max 0
/-- Rules that Program keeps in a batch: all these wires exist. -/
def ReadersOk (P : Plan) : Prop := (∀ r ∈ readers P, r.1 < P.nodes.val.length) ∧ P.weighed.val < cap ∧ (∀ k ∈ P.link, k.after.val < cap) ∧
  P.run = false

/-- The points in count lanes of some planes of words. -/
def lanesOf (m planes count : ℕ) (l : List U64) : List K :=
  (List.range count).map fun i => ∑ c ∈ Finset.range planes, bitK (bit l (64 * (c * ((count + 63) / 64)) + i)) * zeta m ^ c

end Refine.SeedEngine.Batch
