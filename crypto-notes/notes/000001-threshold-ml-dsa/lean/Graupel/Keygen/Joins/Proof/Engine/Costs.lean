import Graupel.Keygen.Joins.Statement.Engine
import Graupel.Keygen.Whole.Proof.Costs
/-! # Key generation before any later game: the calls and messages of the reduction -/
noncomputable section
namespace Graupel.Keygen.Whole.Joins
open Classical Finset Function Common Common.Hop _root_.Graupel.Keygen.Joins
open Counting (calls_run step_calls dite_calls)
namespace Tally
variable (T N : ℕ) (C : Finset Party) (loads : Table → Prop) {D α : Type} (F : After D α)
variable {c : Ideal.Call F → Bool} {k : ℕ} (oracle : ∀ z, (c (.oracle z)).toNat ≤ k)
include oracle in
theorem relay_calls (P : Public) (z : Oracle ⊕ Stream) : Law.Calls (onBelow c) (relay F P z) k := by
  rcases z with z | (ω | ω | ω)
  · exact calls_call _ (oracle z)
  all_goals exact calls_ite trivial (calls_call _ (Nat.zero_le _))
theorem first_calls {j : ℕ} (choice : ∀ x, (c (.choose x)).toNat ≤ j) (y) : Law.Calls (onBelow c) ((toIdeal T N C loads F).first y) j := by
  intro _ _ _ _ _ _ _ _ _ _ _ _
  exact dite_calls (fun _ => ⟨choice _, fun _ _ _ => trivial⟩) fun _ _ _ => trivial
include oracle in
theorem host_calls {k' j : ℕ} (change : ∀ x, (c (.name x)).toNat ≤ j) (store : ∀ i, c (.store i) = false) (step : k * 3 + j ≤ k')
    (move : ∀ x, (c (.later x)).toNat ≤ if F.isOracle x then k else k') (x s) :
    Law.Calls (onBelow c) ((toIdeal T N C loads F).host x s) (if isOracle F x then k else k') := by
  obtain ⟨K, named, s⟩ := s
  rcases x with (x | z | ⟨i, r, d⟩) | σ
  · exact Law.calls_map.2 (calls_call _ (move x))
  · exact Law.calls_map.2 (relay_calls F oracle _ _)
  · refine calls_ite trivial (calls_le (calls_via (k := k) (step_calls T N C loads s i r) fun z => ?_) (fun y => ?_) step)
    · exact Law.calls_mono (relay_calls F oracle _ z) (Nat.mul_one k).ge
    · have one (n : ℕ) : (onBelow (Z := Stream) c (.inl (.store i))).toNat ≤ n := (congrArg Bool.toNat (store i)).trans_le (Nat.zero_le n)
      exact calls_ite ⟨change _, fun _ => calls_ite ⟨one _, fun _ => trivial⟩ trivial⟩ (calls_ite ⟨one _, fun _ => trivial⟩ trivial)
  · trivial
end Tally
open Tally
theorem costs : Costs := fun T N C loads D α F A qH M ⟨u, u'⟩ y => by
  have a := calls_run (toIdeal T N C loads F) (first_calls T N C loads F (c := Ideal.isOracle F) (j := 0) fun _ => le_rfl)
    (host_calls T N C loads F (k := 1) (k' := 3) (j := 0) (fun _ => le_rfl) (fun _ => le_rfl) (fun _ => rfl) le_rfl fun x => by
      cases e : F.isOracle x <;> simp [Ideal.isOracle, e]) (fun _ _ => trivial) (fun _ => u) (fun _ => u') y
  have b := calls_run (toIdeal T N C loads F) (first_calls T N C loads F (c := Ideal.isMessage F) (j := 1) fun _ => le_rfl)
    (host_calls T N C loads F (k := 0) (k' := 1) (j := 1) (fun _ => le_rfl) (fun _ => le_rfl) (fun _ => rfl) le_rfl fun x => by
      cases e : F.isOracle x <;> simp [Ideal.isMessage, e]) (fun _ _ => trivial) (fun _ => u) (fun _ => u') y
  rw [zero_add, one_mul] at a
  rw [zero_mul, zero_add, one_mul, add_comm] at b
  exact ⟨a, b⟩
end Graupel.Keygen.Whole.Joins
