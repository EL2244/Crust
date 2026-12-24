import Graupel.Adaptive.Keygen.Statement.Pads
import Graupel.Adaptive.Keygen.Proof.All
/-! # Key generation under adaptive corruption: the calls of the layer with the pads, and the bound for it -/
noncomputable section
namespace Graupel.Adaptive.Keygen.Pads
open Classical Finset Function Common Common.Threshold Common.Hop
open Graupel.Keygen.Whole (Names)
open Graupel.Keygen.Whole.Counting (serve_two serve_one calls_aside take_calls)
variable {T N : ℕ} {D : Tape} {E : Evaluator} {F : Primitives E} {c : Keygen.Call T N F ⊕ Names → Bool}

theorem pad_calls (k z) : Law.Calls (onBelow c) (pad T N D F k z) 0 := Law.calls_map.2 (calls_call _ le_rfl)
theorem total_calls (k i ι v) : Law.Calls (onBelow c) (total T N D F k i ι v) 0 :=
  Law.calls_map.2 (calls_each (n := 0) fun _ => calls_ite (Law.calls_map.2 (pad_calls ..)) trivial)
/-- An answer makes the marked calls of the call that it passes on, and a reply makes those of three oracle calls more. -/
theorem answer_calls {a : ℕ} {n : Call T N F → ℕ} (oracle : ∀ z, (c (.inl (.move (.oracle z)))).toNat ≤ a)
    (stream : ∀ z, (c (.inl (.stream z))).toNat ≤ a) (pass : ∀ x, (c x).toNat ≤ n (.inl x))
    (reply : ∀ i r O u u', a * 3 + (c (.inl (.reply i r O u'))).toNat ≤ n (.inl (.inl (.reply i r O u)))) (fell x k) :
    Law.Calls (onBelow c) (answer T N D F fell x k) (n x) := by
  rcases x with ((x | z | ⟨i, r, O, u⟩ | i) | σ) | z
  · exact Law.calls_map.2 (calls_call _ (pass _))
  · exact Law.calls_map.2 (calls_call _ (pass _))
  · simp only [answer]
    rcases e : (k.view i).take (k.round i) r with _ | p
    · trivial
    refine Law.calls_bind.2 (Law.spends_of_calls (calls_via (k := a) (take_calls _ _ _ p e) fun z => ?_)
      (le_self_add.trans (reply i r O u 0)) fun v m l => calls_le (total_calls ..) (fun y => Law.calls_map.2 (calls_call _ ?_))
        (Nat.zero_add m).le)
    · rcases z with z | z
      exacts [calls_call _ ((oracle _).trans (Nat.mul_one a).ge), calls_call _ ((stream z).trans (Nat.mul_one a).ge)]
    · have := reply i r O u y.2.2.2
      show (c (.inl (.reply i r O y.2.2.2))).toNat ≤ m
      omega
  · exact Law.calls_map.2 (calls_call _ (pass _))
  · exact Law.calls_map.2 (calls_call _ (pass _))
  · exact calls_ite (Law.calls_map.2 (Law.calls_mono (pad_calls ..) (Nat.zero_le _))) trivial

theorem costs : Costs := fun T N loads D E F c A qH M u => by
  refine ⟨calls_aside _ (Law.calls_map.2 ?_), calls_aside _ (Law.calls_map.2 (serve_one (answer_calls (a := 0)
    (n := fun x => (!isOracle T N F x).toNat) (fun _ => le_rfl) (fun _ => le_rfl) (fun _ => le_rfl) (fun _ _ _ _ _ => le_rfl) _) u.2 _))⟩
  have := serve_two (k := 1) (k' := 3) (answer_calls (D := D) (c := Keygen.isOracle T N F) (a := 1)
    (n := fun x => if isOracle T N F x then 1 else 3) (fun _ => le_rfl) (fun _ => le_rfl)
    (fun x => by split_ifs; exacts [Bool.toNat_le _, (Bool.toNat_le _).trans (by omega)]) (fun _ _ _ _ _ => le_rfl) Cover.fell)
    u.1 u.2 (.start 0)
  rwa [one_mul] at this
theorem unforgeable : Unforgeable := fun T N loads D E F c A qH M ε h1 h2 h3 ε0 blind right u => by
  have := All.unforgeable T N loads D E F c _ _ M h1 h2 h3 blind (costs T N loads D E F c A qH M u) ε ε0 right
  rwa [show qH + 3 * M + 6 * M = qH + 9 * M by ring, show ((qH + 3 * M : ℕ) : ℝ) + 6 * M = qH + 9 * M by push_cast; ring] at this
theorem with_of {x y} (w : Keygen.UnforgeableWith x y) : UnforgeableWith x y :=
  fun T N loads D E F c A qH M ε h1 h2 h3 ε0 blind right u => by
  have := w T N loads D E F c _ _ M h1 h2 h3 blind (costs T N loads D E F c A qH M u) ε ε0 right
  rwa [show qH + 3 * M + 6 * M = qH + 9 * M by ring, show ((qH + 3 * M : ℕ) : ℝ) + 6 * M = qH + 9 * M by push_cast; ring] at this
theorem fromStandard : FromStandard := fun x m =>
  ⟨fun y l => with_of ((All.fromStandard x m).1 y l), fun p pre S a b => with_of ((All.fromStandard x m).2 p pre S a b)⟩
end Graupel.Adaptive.Keygen.Pads
