import Refine.SeedEngine.Statement.Checks
/-! # Rings that do not spread, on plans that may fold on slots

Section 1 of specs/moulin-on-coverings.md: a ring with levels and all lines in slot 0 runs as on one slot. -/
noncomputable section
namespace Refine.SeedEngine.Batch.Check
open Aeneas Aeneas.Std Aeneas.Std.WP Rust seed_engine _root_.SeedEngine Classical
open seed_engine.program hiding Ring Unit
open Refine.Mldsa (Gives read)
variable (P : Plan) (f : Folds)

/-- With levels the ring has no further blinds, its lines and parts lie in slot 0, and the other rules of FoldsOk hold. -/
def FoldsOn {R : Type} [CommRing R] (C : Checks R) : Prop := if f.blocks.val = [] then FoldsOk C P f else
  (∃ g, FoldsOk C P { f with further := g }) ∧ f.further.val = [] ∧
    ∀ i ∈ order f, (∀ s ∈ (line P i).slot, s.val = 0) ∧ ∀ a ∈ (line P i).parts.val, (node P a.val).slot.val = 0
/-- The rules ring, levels and last of WideOk, and one line or more. By ring there are further blinds only where the ring has no level. The rest of small and
the rules lines, counts and further are left out, so these rules do not say that the levels end on one entry. -/
structure WideOn (n : ℕ) : Prop where
  ring : Wide.RingOk n P f
  small : f.small.val ≠ []
  levels : f.levels.val.length = f.blocks.val.length ∧ f.weighed = P.weighed ∧ ∀ l < f.blocks.val.length,
    Handed (Wide.checkL n) P (nats f.levels.val)[l]! .Kept (2 * blocks f l - 2) P.parties.wide ∧
      (step P (nats f.levels.val)[l]!).round.val = P.weighed.val + 1 + l
  last : ∀ a ∈ f.last, IsWire P a.1.val f.ring 1 ∧ Handed (Wide.checkL n) P a.2.val .Open 1 P.parties.narrow ∧
    P.weighed.val + f.blocks.val.length < (step P a.2.val).round.val
def OnOk : Prop := f.by_slot.val = [] ∧ f.alone = false ∧ match f.ring with
  | .K => FoldsOn P f checkK
  | .L n => WideOn P f n.val
  | .Six => FoldsOk checkSix P f ∧ f.further.val = []
  | .P26 => FoldsOn P f checkP
  | .Large6 => FoldsOk checkLarge P f ∧ f.further.val = [] ∧ f.whole.val = []
  | _ => FoldsOn P f checkF

/-- **The calls of check.rs on a ring that does not spread,** as in Checked. -/
def CheckedOn : Prop := Words64 → ∀ P, Regular P → ∀ f ∈ allFolds P, OnOk P f → ∀ s x, Stands P s x →
  (∀ st t i without σ j, RowsThere P f x → Gives st t i → batch P f x t i = some (σ, j) →
    check.Claim.batch P f s st without ⦃ c st' => Claims P f 0 c σ ∧ Gives st' t j ⦄) ∧
  (∀ (l : Usize) c σ, l.val < f.blocks.val.length → Claims P f l.val c σ → GroupsThere P f x l.val →
    check.Claim.values c P f s l ⦃ d c' => c' = c ∧ IsVec (deg P) 1 f.ring (2 * blocks f l.val - 2) d (values P f x l.val σ) ⦄ ∧
    ∀ st t i r j, KeptThere P f x l.val → Gives st t i → foldAt P f x l.val t i σ = some (r, j) →
      check.Claim.fold c P f s l st ⦃ b c' st' => Gives st' t j ∧ match r with
        | some σ' => b = true ∧ Claims P f (l.val + 1) c' σ'
        | none => b = false ∧ c' = c ⦄) ∧
  ∀ c σ, Claims P f f.blocks.val.length c σ →
    (f.blocks.val ≠ [] → check.Claim.left c ⦃ d => IsVec (deg P) 1 f.ring 1 d (left P x σ) ⦄) ∧
    (OpenThere P f x → check.Claim.tested c P f s ⦃ d => IsVec (deg P) 1 f.ring (testedCount f) d (tested P f x σ) ⦄)

end Refine.SeedEngine.Batch.Check
