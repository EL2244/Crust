import Refine.SeedEngine.Proof.Check.Base
import Refine.SeedEngine.Statement.Checks
/-! # Sums by slots, and lines of whole values -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Refine.SeedEngine.Batch.Check.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine _root_.SeedEngine Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open seed_engine.program hiding Ring Unit
open Finset hiding fold
open Refine.Mldsa (Gives read)
variable {R T : Type} [CommRing R] {C : Checks R} {good : T → Prop} {el : T → R}

/-- The words r are n elements, and cell s holds g s. -/
def Tally (good : T → Prop) (el : T → R) (r : List T) (n : ℕ) (g : ℕ → R) : Prop :=
  r.length = n ∧ (∀ a ∈ r, good a) ∧ ∀ s < n, (r.map el).getD s 0 = g s
theorem Tally.congr {r : List T} {n g g'} (h : Tally good el r n g) (e : ∀ s < n, g s = g' s) : Tally good el r n g' :=
  ⟨h.1, h.2.1, fun s hs => (h.2.2 s hs).trans (e s hs)⟩
theorem Tally.get {r : List T} {n g} (h : Tally good el r n g) {i : ℕ} (hi : i < r.length) : Is good el r[i] (g i) :=
  h.2.2 i (h.1 ▸ hi) ▸ (are_self h.2.1).get hi
theorem Tally.read {r : Slice T} {n g} (h : Tally good el r.val n g) (i : Usize) (hi : i.val < n) :
    Slice.index_usize r i ⦃ a => Is good el a (g i.val) ⦄ :=
  spec_mono (Slice.index_usize_spec r i (by have := h.1; scalar_tac)) fun _ e => e ▸ h.get _
theorem Tally.set {r : List T} {n g} (h : Tally good el r n g) {i : ℕ} {c : T} {z : R} (hc : Is good el c (g i + z)) :
    Tally good el (r.set i c) n fun s => g s + if i = s then z else 0 := by
  have a := (are_self (el := el) h.2.1).set hc i
  refine ⟨by rw [List.length_set, h.1], a.1, fun s hs => ?_⟩
  rw [a.2, getD_set, h.2.2 s hs, List.length_map, h.1]
  by_cases e : i = s
  · subst e; simp [hs]
  · simp [e]
theorem Tally.write {r : Slice T} {n g} (h : Tally good el r.val n g) (i : Usize) (hi : i.val < n) {c : T} {z : R}
    (hc : Is good el c (g i.val + z)) : Slice.update r i c ⦃ a => Tally good el a.val n fun s => g s + if i.val = s then z else 0 ⦄ :=
  spec_mono (Slice.update_spec r i c (by have := h.1; scalar_tac)) fun _ e => by rw [e, Slice.set_val_eq]; exact h.set hc

/-- A line of whole values whose vectors are there, beside n sums. -/
structure Whole (C : Checks R) (P : Plan) (x : Mem) (n : ℕ) (L : Line) : Prop where
  ring : L.ring = C.whole ∧ C.small ≠ C.whole
  products : ∀ p ∈ L.form.products.val, (IsWire P p.1.val C.whole L.count.val ∧ (x.points p.1.val).There) ∧
    IsWire P p.2.val C.whole L.count.val ∧ (x.points p.2.val).There
  linear : ∀ a ∈ L.form.linear, (x.points a.val).There ∧ ∃ c, IsWire P a.val C.whole c ∧ L.count.val ≤ c ∧ (L.slot = none → n ≤ c)
  wire : ∀ a ∈ L.wire, IsWire P a.val C.whole L.count.val ∧ (x.points a.val).There
  shown : ∀ u ∈ L.public, IsShown P u.val C.whole L.count.val ∧ (x.publics u.val).There
  slot : (L.slot = none ∧ L.count.val = 1 ∧ L.wire = none ∧ L.public = none) ∨ ∃ a, L.slot = some a ∧ a.val = 0

end Refine.SeedEngine.Batch.Check.Proof
