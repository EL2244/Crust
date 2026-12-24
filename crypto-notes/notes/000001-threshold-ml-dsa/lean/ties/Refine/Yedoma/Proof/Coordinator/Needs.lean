import Refine.Yedoma.Statement.Books
import Refine.Yedoma.Proof.Orders
import Refine.Yedoma.Proof.Request
import Refine.Yedoma.Proof.Profile
import Refine.Yedoma.Proof.Sets
import Refine.Yedoma.Proof.Pool.Calls
/-! # What the coordinator takes from other parts -/
noncomputable section
namespace Refine.Yedoma.Proof.Coordinator
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow Rust yedoma Classical
open Refine.SeedEngine (Matches Words64)

theorem Name.of_inj {a b : items.Name} (h : Name.of a = Name.of b) : a = b := by
  cases a; cases b; simp only [Name.of, Name.mk.injEq] at h; obtain ⟨rfl, h⟩ := h; congr 1; exact UScalar.eq_of_val_eq h
theorem poolReads : PoolReads := poolReads_of onOrders
@[step] theorem name_eq_spec (a b : items.Name) :
    items.Name.Insts.CoreCmpPartialEqName.eq a b ⦃ r => (r = true ↔ Name.of a = Name.of b) ⦄ := by
  unfold items.Name.Insts.CoreCmpPartialEqName.eq
  rw [array_eq]
  by_cases h : a.batch = b.batch <;> simp [h, Name.of, UScalar.eq_equiv]
@[step] theorem kind_eq_spec (a b : profile.Kind) : profile.Kind.Insts.CoreCmpPartialEqKind.eq a b ⦃ r => (r = true ↔ a = b) ⦄ := by
  cases a <;> cases b <;> simp [profile.Kind.Insts.CoreCmpPartialEqKind.eq, read_discriminant, profile.Kind.read_discriminant]
@[step] theorem state_eq_spec (a b : pool.State) :
    pool.State.Insts.CoreCmpPartialEqState.eq a b ⦃ r => (r = true ↔ Pool.State.of a = Pool.State.of b) ⦄ := by
  cases a <;> cases b <;>
    simp [pool.State.Insts.CoreCmpPartialEqState.eq, read_discriminant, pool.State.read_discriminant, Pool.State.of]
  simpa using name_eq_spec _ _

/-- All of the state that is not in the books. -/
def rest [Engine] (c : coordinator.Coordinator) := (c.group, c.key, c.terms, c.setup, c.limits, c.work, c.live)
/-- The books of c' are B, and the rest is that of c. -/
def Holds [Engine] (c' c : coordinator.Coordinator) (B : Books) : Prop := Books.of c' = B ∧ rest c' = rest c
/-- Caps with room for what one call adds. -/
def Loose (B : Books) : Prop :=
  (∀ n ∈ [B.parts.length, B.gates.length, B.ready.length, B.stale.length], n < 2 ^ 50) ∧
  ∀ n ∈ [B.counts.runs, B.counts.started, B.counts.kept, B.counts.gates, B.counts.bands, B.counts.released, B.counts.void], n < 2 ^ 63
theorem loose_of_small {B : Books} (h : B.Small) : Loose B :=
  ⟨fun n hn => (h.1 n hn).trans (by norm_num), fun n hn => (h.2 n hn).trans (by norm_num)⟩
abbrev prof [Engine] (c : coordinator.Coordinator) : Profile := .of c.group.profile

end Refine.Yedoma.Proof.Coordinator
