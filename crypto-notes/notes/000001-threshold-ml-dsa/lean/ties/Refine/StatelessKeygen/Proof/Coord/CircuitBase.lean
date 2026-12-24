import Refine.StatelessKeygen.Proof.Coord.CircuitWindows
/-! # Small facts for the steps on replies -/
noncomputable section
namespace Refine.StatelessKeygen.Coord
open Aeneas Aeneas.Std Result ControlFlow Common Rust Classical nunatak_stateless keygen.coordinator Aeneas.Std.WP
open Refine.Stateless (Words64)

variable [Outside] {C : Calls} {S : Certs} {B : ℕ} {o c : Coordinator}

theorem all_some {α : Type} {n : Usize} {a : Std.Array (Option α) n} {P : α → Prop} (h : ∀ x ∈ a.val, ∀ y ∈ x, P y) {v : α}
    (hv : P v) (i : Usize) (x : Option α) : ∀ z ∈ ((a.set i x).set i (some v)).val, ∀ y ∈ z, P y := by
  rw [set_twice]
  exact all_set h (fun y hy => by cases hy; exact hv) i
theorem signed_returns (law : Laws C) (ids π) (i : Usize) (kind body sig : Slice U8) (hk : kind.val.length ≤ 64)
    (hb : body.val.length ≤ 2 ^ 30) : keygen.seeds.signed ids π i kind body sig ⦃ _ => True ⦄ :=
  spec_mono (signed_spec (E := ⟨C, owned ids.val, bytes π.val⟩) law ids π i kind body sig rfl rfl hk hb) fun _ _ => trivial
theorem spec_ite {α : Type} {p : Prop} [Decidable p] {a b : Result α} {P : α → Prop} (ha : p → a ⦃ P ⦄) (hb : ¬ p → b ⦃ P ⦄) :
    (if p then a else b) ⦃ P ⦄ := by
  split
  exacts [ha ‹_›, hb ‹_›]
theorem then_true {c : Result Coordinator} {P : Coordinator → Prop} (h : c ⦃ P ⦄) :
    (do let x ← c; ok (true, x)) ⦃ _ x => P x ⦄ := spec_bind h fun _ hx => (spec_ok _).2 hx

theorem given_again_goes (h : Goes S B o c) (j s : Usize) (hj : j.val < 4) (hs : s.val < 3) :
    circuit.Coordinator.given_again c j s ⦃ c' => Goes S B o c' ⦄ := by
  unfold circuit.Coordinator.given_again
  refine spec_bind (Pₘ := fun x => x.1 = c.circuit) (by split <;> step*) ?_
  rintro ⟨k, b⟩ rfl
  step*
  exact h.of { h.shape with circuit := { h.shape.circuit with check := { h.shape.circuit.check with } } }

end Refine.StatelessKeygen.Coord
