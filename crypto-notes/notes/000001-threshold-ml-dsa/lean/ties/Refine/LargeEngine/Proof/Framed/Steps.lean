import Refine.LargeEngine.Statement.Frames
import Refine.LargeEngine.Proof.Calls
import Refine.LargeEngine.Proof.Pointed
import Refine.LargeEngine.Proof.Matrices.Cells
import Refine.SeedEngine.Proof.Roots.Base
/-! # Kinds, sizes and places in the circle -/
noncomputable section
namespace Refine.LargeEngine.Proof.Frames
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust large_engine Finset Classical Refine.SeedEngine Refine.SeedEngine.Proof Calls
open large_engine.base (Ring Planes)
open large_engine.points (Terms)
open large_engine.program (Shape Code)
open large_engine.supply (Kind)
open seed_engine (Abort)
open Roots (set_same set_other sget vget vmut vget' vmut' push_last push_before bne_val eq_val)
open Gauss (aget aput bang_set)


theorem unc {α β γ : Type} (f : α → β → γ) (p : α × β) : Std.uncurry f p = f p.1 p.2 := rfl
theorem shape_eq (a b : Shape) : program.Shape.Insts.CoreCmpPartialEqShape.eq a b = ok (decide (a = b)) := by
  unfold program.Shape.Insts.CoreCmpPartialEqShape.eq
  cases a <;> cases b <;> simp [read_discriminant, program.Shape.read_discriminant, Std.lift, core.cmp.impls.PartialEqUsize.eq]
theorem kind_eq (a b : Kind) : supply.Kind.Insts.CoreCmpPartialEqKind.eq a b = ok (decide (a = b)) := by
  unfold supply.Kind.Insts.CoreCmpPartialEqKind.eq
  cases a <;> cases b <;>
    simp [read_discriminant, supply.Kind.read_discriminant, shape_eq, core.cmp.impls.PartialEqBool.eq]
@[step] theorem Kind.eq_spec (a b : Kind) : supply.Kind.Insts.CoreCmpPartialEqKind.eq a b ⦃ r => (r = true ↔ a = b) ⦄ := by
  rw [kind_eq]; simp
theorem kind_ne (a b : Kind) : core.cmp.PartialEq.ne.trait_default supply.Kind.Insts.CoreCmpPartialEqKind a b = ok (decide (a ≠ b)) := by
  rw [ne_of_eq supply.Kind.Insts.CoreCmpPartialEqKind (kind_eq a b)]; simp
@[step] theorem Kind.ne_spec (a b : Kind) :
    core.cmp.PartialEq.ne.trait_default supply.Kind.Insts.CoreCmpPartialEqKind a b ⦃ r => (r = true ↔ a ≠ b) ⦄ := by
  rw [kind_ne]; simp
theorem single_eq (s : Shape) : program.Shape.single s = ok (decide (Single s)) := by cases s <;> simp [program.Shape.single, Single]

/-! ## Sizes of valid terms -/
section
variable {t : Terms} (v : Valid t)
include v
theorem n_le : t.n.val ≤ 254 := by have := v.apart.2; have := v.slots; omega
theorem room : 2 * (t.f.val + t.slots.val - 1) < t.n.val := v.majority
theorem slots_pos (κ : Kind) : 1 ≤ slotsOf t κ ∧ slotsOf t κ ≤ t.slots.val := by
  have := v.slots.1
  cases κ <;> simp only [slotsOf] <;> (try split) <;> omega
end
theorem free_lt {F : Frame} (v : Valid F.t) : 1 ≤ F.free ∧ F.free < F.t.n.val := by
  have := room v
  have := v.corrupt
  have := v.slots.1
  unfold Frame.free
  split <;> omega
theorem holder_lt {F : Frame} (v : Valid F.t) (i : ℕ) : F.holder i < F.t.n.val := Nat.mod_lt _ (by have := free_lt v; omega)

/-! ## Places in the circle -/
@[step] theorem Frame.holder_spec (x : supply.Frame) (t : Terms) (place : Usize) (hn : 0 < t.n.val) (h : x.start.val + place.val < 2 ^ 32) :
    supply.Frame.holder x t place ⦃ r => r.val = (x.start.val + place.val) % t.n.val ⦄ := by
  have := @usize_big
  unfold supply.Frame.holder
  step as ⟨i, hi⟩
  step as ⟨r, hr⟩
  rw [hr, hi]
@[step] theorem Frame.rank_spec (x : supply.Frame) (t : Terms) (j : Usize) (hs : x.start.val < t.n.val) (h : j.val + t.n.val < 2 ^ 32) :
    supply.Frame.rank x t j ⦃ r => let place := (j.val + t.n.val - x.start.val) % t.n.val
      r.map (·.val) = if x.free.val ≤ place then some (place - x.free.val) else none ⦄ := by
  have := @usize_big
  unfold supply.Frame.rank
  step as ⟨i, hi⟩
  step as ⟨k, hk⟩
  step as ⟨r, hr⟩
  have := Usize.checked_sub_bv_spec r x.free
  rw [← hi, ← hk, ← hr]
  cases e : Usize.checked_sub r x.free <;> rw [e] at this <;> simp at this ⊢ <;> omega
/-- The holder at a place, for a frame that is read as F. -/
theorem holder_of {ρ : Ring} {x : supply.Frame} {F : Frame} (h : IsFrame ρ x F) (ok : F.Ok ρ) (place : Usize) (hp : place.val < 2 ^ 31) :
    supply.Frame.holder x F.t place ⦃ r => r.val = F.holder place.val ⦄ := by
  have := n_le ok.1
  have := ok.2.2
  have e := h.head.2.1
  exact spec_mono (Frame.holder_spec x F.t place (by omega) (by omega)) fun r hr => by rw [hr, e, Frame.holder]

end Refine.LargeEngine.Proof.Frames
