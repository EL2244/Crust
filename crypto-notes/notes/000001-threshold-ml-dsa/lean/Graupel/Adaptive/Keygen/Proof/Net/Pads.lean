import Graupel.Adaptive.Keygen.Statement.Cell
import Graupel.Adaptive.Keygen.Proof.Pads
/-! # Key generation on the lattice engine under adaptive corruption: the calls of the layer with the pads -/
noncomputable section
namespace Graupel.Adaptive.Keygen.Net.Padded
open Classical Finset Function Common Common.Threshold Common.Hop
open Graupel.Keygen.Whole (Names)
open Graupel.Keygen.Whole.Counting (serve_one calls_aside)
open Counting (serve_pair)
variable {T N : ℕ} {D : Tape} {E : Evaluator} {F : Primitives E} {m : Move T N F → Bool}

/-- The mark on the calls of Game that the mark m on moves gives. -/
abbrev base (m : Move T N F → Bool) : Keygen.Call T N F ⊕ Names → Bool := Sum.elim (fun x => m (.base x)) fun _ => false
theorem lifted_calls {α : Type} {p : Pads.Under T N D F α} {k : ℕ} (u : Law.Calls (onBelow (base m)) p k) :
    Law.Calls (onBelow m) (lifted T N D F p) k :=
  Law.calls_mono (calls_via (k := 1) u fun z => by
    rcases z with (x | σ) | z
    exacts [⟨(one_mul _).ge, fun _ => trivial⟩, trivial, ⟨Nat.zero_le _, fun _ => trivial⟩]) (one_mul k).le
theorem answer_calls {a : ℕ} {n : Move T N F ⊕ Pads.Edge → ℕ} (oracle : ∀ z, (m (.base (.move (.oracle z)))).toNat ≤ a)
    (stream : ∀ z, (m (.base (.stream z))).toNat ≤ a) (pass : ∀ x, (m x).toNat ≤ n (.inl x))
    (reply : ∀ i r O u u', a * 3 + (m (.base (.reply i r O u'))).toNat ≤ n (.inl (.base (.reply i r O u)))) (x k) :
    Law.Calls (onBelow m) (answer T N D F x k) (n x) := by
  have old := Pads.answer_calls (D := D) (c := base m) (n := Sum.elim (Sum.elim (fun x => n (.inl (.base x))) fun _ => 0) fun z => n (.inr z))
    oracle stream (fun | .inl _ => pass _ | .inr _ => le_rfl) reply Pads.Cover.fell
  rcases x with (x | _ | _ | _ | _ | _) | z
  exacts [lifted_calls (old (.inl (.inl x)) k), Law.calls_map.2 (calls_call _ (pass _)), Law.calls_map.2 (calls_call _ (pass _)),
    Law.calls_map.2 (calls_call _ (pass _)), Law.calls_map.2 (calls_call _ (pass _)), Law.calls_map.2 (calls_call _ (pass _)),
    lifted_calls (old (.inr z) k)]
theorem costs : Costs := fun T N D E F A qH M u s => by
  refine ⟨calls_aside _ (Law.calls_map.2 ?_), calls_aside _ (Law.calls_map.2 (serve_one (answer_calls (a := 0)
    (n := fun x => (Sum.elim (isLate T N F) (fun _ => false) x).toNat) (fun _ => le_rfl) (fun _ => le_rfl) (fun _ => le_rfl)
      fun _ _ _ _ _ => le_rfl) (u s).2 _))⟩
  have := serve_pair (k := 1) (k' := 3) (answer_calls (D := D) (m := isOracle T N F) (a := 1) (fun _ => le_rfl) (fun _ => le_rfl)
    (fun x => le_add_right (one_mul _).ge) fun _ _ _ _ _ => le_rfl) (u s).1 (u s).2 (.start 0)
  rwa [one_mul] at this
end Graupel.Adaptive.Keygen.Net.Padded
