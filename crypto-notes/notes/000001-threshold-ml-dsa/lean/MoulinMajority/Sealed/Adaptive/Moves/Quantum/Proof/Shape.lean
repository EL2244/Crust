import MoulinMajority.Sealed.Adaptive.Moves.Quantum.Proof.Relayed
import MoulinMajority.Sealed.Adaptive.Moves.Proof.CountsPairs
/-! # The reads of the code below the relay -/
noncomputable section
namespace MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Making.Superposed
open Classical Common Common.Threshold Finset Moulin.Proof
open MoulinMajority.Adaptive.OnBytes.Superposed.Beside (tally)
open Moulin.Proof.Box (X)
variable {G : Setup} {α β : Type} {W : Gear G} {fin : α → Seats W → X Bool}

theorem upper_own (hG : G.Fit) {A M} (hM : Common.Sends Threshold.Move.isOracle A M) : (upper W fin).Own Threshold.Move.isOracle (tally true) A (own G M) := by
  refine upper_tally hM fun B hB none k pk => ?_
  have hB' := (replayer_passes (α := α) hG hB).2.1
  refine Law.calls_mono (served_reads (W := W) (world_owns hG hB') (served_calls hG hB none) (world_tame hG hB').flows nofun).calls ?_
  have : 2 * (2 * G.n * M) ≤ inside G M := by rw [← Nat.mul_assoc, ← Nat.mul_assoc]; exact Nat.mul_le_mul (by omega) (by omega)
  have : own G M = inside G M + inside G M := by unfold own inside; ring
  omega
theorem served_toll {p : Served G β} {s : Trail G} {t : Rung G} (o : MoulinMajority.Linking.Fairly.Obeys trail s p fun _ _ => True) (f : t.Formed s.names) :
    Pay (toll G) (p.serve (Rung.answer W) t) s.left fun _ => True := by
  induction p generalizing s t with
  | ret => trivial
  | draw d k ih => exact fun c m => ih c (o c m) f
  | ask x k ih =>
    obtain ⟨n, l, u⟩ := t.toll_answer (W := W) s f x o.1
    exact (Pay.bind (p := Rung.answer W x t) (m := s.left - n) u fun r v => (ih r.1 (o.2 r.1 trivial) v.1).up (Nat.eq_sub_of_add_eq v.2).le).up (by omega)
theorem upper_decaps (hG : G.Fit) {A M} (hM : Common.Sends Threshold.Move.isOracle A M) : (upper W fin).Own Threshold.Move.isOracle (tally false) A (2 ^ 8 * M) :=
  upper_tally hM fun B hB _ k pk => Law.calls_iff.2 (Adaptive.OnBytes.Superposed.Lifting.spends_less (by rintro ((_ | _ | _ | _ | _) | _) <;> simp [tally, Adaptive.OnBytes.Linking.Solver.keyed])
    (Law.calls_iff.1 (served_toll (W := W) (obeys_world hG (replayer_passes (α := α) hG hB).2.1) nofun).calls) le_rfl fun _ _ _ _ _ => trivial)
end MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Making.Superposed
