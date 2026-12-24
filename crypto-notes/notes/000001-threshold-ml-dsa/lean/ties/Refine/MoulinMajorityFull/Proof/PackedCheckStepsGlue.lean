import Refine.MoulinMajorityFull.Proof.AuditDraw
import Refine.MoulinMajorityFull.Proof.CheckOddFill
import Refine.MoulinMajorityFull.Proof.CheckTests
import Refine.MoulinMajorityFull.Proof.CircuitHot
import Refine.MoulinMajorityFull.Proof.FieldRootsCode
import Refine.MoulinMajorityFull.Proof.Mixer
import Refine.MoulinMajorityFull.Proof.PointsSpecSmall
import Refine.MoulinMajorityFull.Proof.ProgramNodeAt
import Refine.MoulinMajorityFull.Proof.ProgramRoundWeighLeft
import Refine.MoulinMajorityFull.Proof.Slots
import Rust.MoulinMajorityFull.Funs.PackedCheck
open Rust moulin_majority_full.field
noncomputable section
namespace Refine.MoulinMajorityFull.Packed
open Aeneas Aeneas.Std Aeneas.Std.WP Result moulin_majority_full Moulin.Proof Finset
open Common (Bytes)
variable [X : MoulinMajority.Rust.Ext]

theorem first_step_none (packed1 : packed.program.Packed) own coins k k1 k2 :
    packed.check.first_step none packed1 own coins k k1 k2 = ok ((none, alloc.vec.Vec.new _), packed1) := rfl

omit X in
theorem last_step_some {folded : packed.check.Folded} {packed1 : packed.program.Packed} {own sums : Slice field.Fp}
    {f f2 : Kp} {f1 : Kq} {sizes : Array Usize 2#usize}
    {R : Array (secret.Secret (alloc.vec.Vec U8)) 3#usize → Prop} {B : Bytes}
    (hf : packed.program.Packed.fits packed1 f f1 ⦃ a => R a ⦄)
    (hl : ∀ a, R a → packed.check.last_entry folded own sums f2 sizes a ⦃ v => bytes v.val = B ⦄) :
    packed.check.last_step (some folded) packed1 own sums (f, f1, f2) sizes ⦃ o =>
      ∃ d : alloc.vec.Vec U8, o.val = [d] ∧ bytes d.val = B ⦄ := by
  unfold packed.check.last_step
  step with hf as ⟨a, ha⟩
  step with hl a ha as ⟨v, hv⟩
  step as ⟨y, ey⟩
  exact ⟨v, by rw [ey]; rfl, hv⟩

omit X in
theorem taken_spec {packed1 : packed.program.Packed} {sizes : Array Usize 2#usize}
    {R1 : ((secret.Secret (alloc.vec.Vec field.Fp)) × (secret.Secret (alloc.vec.Vec field.Fp)) ×
      (secret.Secret (alloc.vec.Vec field.Fq))) × packed.program.Packed → Prop}
    {R2 : packed.program.Packed → packed.program.Packed → Prop}
    (ht : packed.program.Packed.take_check packed1 sizes ⦃ r => R1 r ⦄)
    (hc : ∀ r, R1 r → packed.program.Packed.close r.2 ⦃ p => R2 r.2 p ⦄) :
    packed.check.taken packed1 sizes ⦃ o => ∃ r, R1 r ∧ o.1 = r.1 ∧ R2 r.2 o.2 ⦄ := by
  unfold packed.check.taken
  step with ht as ⟨own, p2, hr⟩
  step with hc (own, p2) hr as ⟨p3, hp3⟩
  exact ⟨(own, p2), hr, rfl, hp3⟩
end Refine.MoulinMajorityFull.Packed
