import Refine.Aggregate.Proof.Check.Decode
import Refine.Aggregate.Proof.Check.Picks
import Refine.Aggregate.Proof.Layers.Carry
import Refine.Aggregate.Proof.Layers.Last
import Refine.Aggregate.Proof.Messages.Blocks
import Refine.Aggregate.Proof.Messages.Point
import Refine.Aggregate.Proof.Opening.Batch
import Refine.Aggregate.Proof.Opening.Level
import Refine.Aggregate.Proof.Table.Accumulator
import Refine.Aggregate.Proof.Table.Parse
open Aggregate.Iop.MessageClaim aggregate_verify.domains aggregate_verify.forms.two_layer aggregate_verify.inner_hash

namespace Refine.Aggregate.Check
open Aeneas Aeneas.Std Result Aeneas.Std.WP Finset Aggregate.Iop Aggregate.Iop.Compile Aggregate.Iop.CompileOuter Aggregate.Iop.Entries Aggregate.Iop.KeyLists aggregate_verify Refine.Aggregate.Math.Check
open aggregate_verify.forms.two_layer (Asked)
open aggregate_verify.signers (Signers)
open aggregate_verify.api.need (Need)

theorem mtEntries_congr {ln k : ℕ} {f g : ℕ → ℕ → ℕ → W} (h : ∀ i < k, f i = g i) :
    (mtEntries ln k f : List (ClaimFold.Entry Fields.E4)) = mtEntries ln k g := by
  unfold mtEntries
  exact List.flatMap_congr fun i hi => by rw [h i (List.mem_range.1 hi)]

theorem hw_eq : HW = ok 7#usize := by
  unfold HW shake.hw
  rw [if_neg (by decide)]

theorem level_spec : OUTER_LEVEL ⦃ r => r.val = 65535 ⦄ := by
  unfold OUTER_LEVEL OUTER_TAG TAG_BOUND
  step as ⟨a, ha⟩
  step as ⟨b, hb⟩
  rw [hb, ha]; simp [U64.size, U64.numBits]

theorem wide_spec (x : U8) : lift (core.convert.num.FromUsizeU8.from x) ⦃ r => r.val = x.val ⦄ := by
  simp [lift]

theorem wds_fn (a : Array U64 8#usize) : wds a.val = List.ofFn (fn (k := 8) a) := by
  have : a.val.length = 8 := by simp
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp only [wds, List.getElem_map, List.getElem_ofFn, fn]
  rw [getElem!_pos a.val i (by simpa using h1)]

end Refine.Aggregate.Check
