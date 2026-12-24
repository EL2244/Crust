import Refine.SeedEngine.Statement.RingCheck
/-! # The rules that the calls need, also for the claim of one slot -/
noncomputable section
namespace Refine.SeedEngine.Polys.Ring
open Aeneas Aeneas.Std Rust seed_engine
open seed_engine.program hiding Ring Unit
open Refine.SeedEngine.Batch
open Refine.SeedEngine.Batch.Check (blocks)
open Refine.SeedEngine.Batch.Check.Wide
variable (n : ℕ) (P : Plan) (f : Folds)

def LineFit (i : ℕ) : Prop :=
  let L := line P i
  i < P.lines.val.length ∧ (∃ k, L.ring = .Z k ∧ 1 ≤ k.val ∧ k.val ≤ n) ∧ 0 < L.count.val ∧
  (f.alone = true ∨ L.slot.elim 0 (·.val) ≤ f.further.val.length) ∧
  (∀ w ∈ formWires L.form, IsWire P w L.ring L.count.val) ∧ (∀ a ∈ L.wire, IsWire P a.val L.ring L.count.val) ∧
  (∀ u ∈ L.public, IsShown P u.val L.ring L.count.val) ∧ ∀ a ∈ L.form.star, ∃ G p, (0 < p ∧ 256 * (p * G) < cap) ∧ L.count.val = 256 * G ∧
    IsWire P a.1.val L.ring (256 * (p * G)) ∧ IsWire P a.2.val L.ring (256 * p)
structure RingFit : Prop where
  ring : (∃ k, f.ring = .L k ∧ k.val = n) ∧ 1 ≤ n ∧ Valid P.terms
  lines : ∀ i ∈ nats f.small.val, LineFit n P f i
  size : ((nats f.small.val).map fun i => (line P i).count.val * ((line P i).form.products.val.length + 1) +
    (line P i).form.star.elim 0 fun a => (node P a.2.val).count.val).sum < cap ∧ f.further.val.length < cap
  blocks : (∀ l < f.blocks.val.length, 1 ≤ blocks f l ∧ blocks f l ≤ 8) ∧ (f.blocks.val ≠ [] → 0 < groups P f → blocks f 0 = 8)
  last : match f.last with
    | none => f.blocks.val = []
    | some a => f.blocks.val ≠ [] ∧ (f.alone = false → f.further.val = []) ∧ a.2.val < P.steps.val.length ∧ (step P a.2.val).public.isSome
variable {n P f}
theorem _root_.Refine.SeedEngine.Batch.Check.Wide.LineOk.fit {i : ℕ} (h : LineOk n P f i) : LineFit n P f i :=
  ⟨h.1, h.2.1, h.2.2.1, .inr h.2.2.2.1, h.2.2.2.2⟩
theorem _root_.Refine.SeedEngine.Batch.Check.Wide.RingOk.fit (h : RingOk n P f) : RingFit n P f where
  ring := h.ring
  lines i hi := (h.lines i hi).fit
  size := h.size
  blocks := h.blocks
  last := by
    have := h.last
    split <;> rename_i e <;> rw [e] at this
    · exact this
    · exact ⟨this.1, fun _ => this.2.1, this.2.2⟩

end Refine.SeedEngine.Polys.Ring
