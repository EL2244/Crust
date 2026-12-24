import Rust.GlazeSamplesScore.Funs
import Refine.GlazeSamples.Statement.Limbs
import Refine.GlazeSamples.Statement.Signed
import Refine.GlazeLasting.Statement.Streams
/-! # The calls on values, witness and the signed test (section 7 of specs/glaze-lasting-samples.md) -/
noncomputable section
namespace Refine.GlazeSamples.Score
open Aeneas Aeneas.Std Aeneas.Std.WP Rust glaze_lasting_samples Classical
open Common (Bytes)
open Mldsa (Gives)
open Glaze (F Flow Runs Words64 fp fourOf ip sq)
open GlazeJoined (Words adjoined)
open GlazeLasting.Relation (leafOf LeafOk)
open MoulinUnaided.Wire (Holding)
open _root_.Refine.MoulinUnaided (Word)

def numbersOf (n : relation.Numbers) : Numbers := ⟨n.m0.val, n.m1.val, n.b.val, n.constant.val, n.slack.val, n.tau.val⟩
def input (s : relation.Statement) : Input := ⟨bytes s.context.val, bytes s.binding.val, s.attempt.val, numbersOf s.numbers, ip s.c, ints s.rotation.val,
  bytes s.toss.val, (s.shifts.val[0]!.val, s.shifts.val[1]!.val), fourOf s.lambda, fp s.score, fourOf s.link⟩
/-- The words of the field are below P, as in all values of the type Fp. -/
def InputOk (s : relation.Statement) : Prop := Words (s.score :: s.lambda.val ++ s.link.val)
/-- The two lists hold both parts of a rotation, and no row of either is long. -/
def PartsAre (p : Std.Array (alloc.vec.Vec I16) 2#usize) (O : List ℤ × List ℤ) : Prop := p.val.map (ints ·.val) = [O.1, O.2] ∧
  ∀ M ∈ [O.1, O.2], M.length = 257 * 257 ∧ ∀ t < 257, ∑ i ∈ Finset.range 257, |M[257 * t + i]!| < 2 ^ 16
def RangesAre (v : List relation.values.Range) (slack : ℤ) : Prop := v.map (fun r => (r.first.val, (⟨ints r.weights.val, r.least.val, r.free.val⟩ : Range))) =
  (ranges slack).zipIdx.map fun (r, i) => (first slack i, r)
def WitnessIs (w : relation.values.Witness) (y : List F × List ℤ) : Prop := Holding w.values.val y.1 ∧ ints w.x.val = y.2

/-- **Ranges, leaves and the witness.** Where the witness fails, the law binds the verdict alone. -/
class Values : Prop where
  takes : ∀ n, relation.takes n ⦃ b => b = true ↔ (numbersOf n).Taken ⦄
  ranges : ∀ n, (numbersOf n).Taken → relation.values.ranges n ⦃ r => RangesAre r.val n.slack.val ⦄
  count : ∀ n, (numbersOf n).Taken → relation.values.count n ⦃ r => r.val = Score.count n.slack.val ∧ 556 ≤ r.val ∧ r.val ≤ 557 ⦄
  residue : ∀ x : I64, |x.val| < 2 ^ 61 → relation.values.residue x ⦃ r => Word r (x.val : F) ⦄
  whole : ∀ k : Slice I64, k.length = 128 → (∀ x ∈ k.val, |x.val| < 2 ^ 62) → relation.values.whole k ⦃ r => ip r.val = adjoined (ints k.val) ⦄
  leaf : ∀ kappa x (w : Slice U64) v, LeafOk x → Holding w.val v → 400 ≤ v.length →
    relation.values.leaf kappa x w ⦃ r => Holding r.val (leafValues (ints kappa.val) (leafOf x) ++ v.drop 400) ⦄
  witness : ∀ s p O kappa x (r : I64), InputOk s → (input s).Formed → PartsAre p O → LeafOk x → relation.values.witness s p kappa x r ⦃ w off =>
    let y := Score.witness (input s) O (ints kappa.val) (leafOf x) r.val
    (off.val = 0 ↔ y.isSome) ∧ ∀ z ∈ y, WitnessIs w z ∧ z.1.length = Score.count s.numbers.slack.val ∧ z.2.length = 391 ∧ sq z.2 ≤ 2 ^ 26 ⦄

/-- **The matrix, its product, the mask and the keep.** -/
class Signed : Prop where
  hidden : ∀ {f} s (g : Slice I16), Gives s f 0 → g.length = 59 * 391 →
    Runs (relation.signed.hidden_matrix s g) (matrix f) fun r G => ints r.2.val = G ∧ G.length = 59 * 391 ∧ ∀ a ∈ G, |a| ≤ 190
  matrix : ∀ {f} s, Gives s f 0 → Runs (relation.signed.matrix s) (Score.matrix f) fun r G => ints r.1.val = G ∧ G.length = 59 * 391 ∧ ∀ a ∈ G, |a| ≤ 190
  times : ∀ (g : Slice I16) (x : Slice I32) (v : Slice I64), g.length = 59 * 391 → (∀ a ∈ g.val, |a.val| ≤ 190) → x.length = 391 → sq (ints x.val) ≤ 2 ^ 26 →
    v.length = 59 → relation.signed.times g x v ⦃ r => ints r.val = Score.times (ints g.val) (ints x.val) ∧ ∀ a ∈ r.val, |a.val| ≤ 2 ^ 25 ⦄
  bounded : ∀ z : Slice I64, z.length = 59 → (∀ a ∈ z.val, |a.val| ≤ 2 ^ 24) → relation.signed.bounded z ⦃ b => b = true ↔ sq (ints z.val) ≤ bound ⦄
  mask : ∀ {f i} d r (y : Slice I64), Gives d f i → Glaze.Normal.IsRounder r → ∃ t, relation.signed.TEST = .ok t ∧ t.z_bits.val = 25 ∧
    Runs (glaze_joined.short.mask t d r y) (Glaze.Argument.many y.length (maskEntry f) i) fun x z =>
      Gives x.1 f z.2 ∧ ints x.2.val = z.1 ∧ z.1.length = y.length ∧ ∀ a ∈ z.1, |a| ≤ 2 ^ 26
  keep : ∀ {f i} d (z v : Slice I64), Gives d f i → z.length = 59 → v.length = 59 → (∀ a ∈ z.val, |a.val| ≤ 2 ^ 27) → (∀ a ∈ v.val, |a.val| ≤ 2 ^ 25) →
    relation.signed.keep d z v ⦃ b d' => (b = true ↔ Keeps (ints z.val) (ints v.val) f i) ∧ Gives d' f (i + 48) ⦄

def Values.Claim : Prop := Words64 → Values
def Signed.Claim : Prop := Words64 → Signed

end Refine.GlazeSamples.Score
