import MoulinMajority.Sealed.Identify.Proof.BatchPlan
import MoulinMajority.Sealed.Identify.Proof.CarriesStarts
import MoulinMajority.Sealed.Proof.Top
/-! # The moves of the reduction, its starts and its starts of key generation -/
noncomputable section
namespace MoulinMajority.Sealed.Identify
open Classical Finset Function Common Common.Threshold Common.Hop MoulinMajority.Linking.Mch
open MoulinMajority.Sessions (Room types)
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
variable {G : Setup} {V α β : Type} {D : Form G V}
variable {pick : Pick D α β} {A : Threshold.Adversary (layered D) α} {n₀ M₀ S₀ M q r : ℕ}

theorem calls_both {Q : Type} {R : Q → Type} {o : Q → Bool} {p : Prog Q R α} {a b : ℕ} (u : Law.Calls o p a) (v : Law.Calls (!o ·) p b) :
    Law.Calls (fun _ => true) p (a + b) := by
  induction p generalizing a b with
  | ret => trivial
  | draw d f ih => exact fun y hy => ih y (u y hy) (v y hy)
  | ask x f ih =>
    have u₁ := u.1; have v₁ := v.1
    refine ⟨?_, fun r => Law.calls_mono (ih r (u.2 r) (v.2 r)) ?_⟩ <;> cases e : o x <;> simp [e] at u₁ v₁ ⊢ <;> omega
theorem unlayer_all (hG : G.Ok) (room : Room D.driver n₀ M₀ S₀ M) (hq : ∀ z, Law.Calls Threshold.Move.isOracle (A z) q) (hM : Common.Sends Threshold.Move.isOracle A M) :
    Law.Calls (fun _ => true) ((unlayerBy D pick).run A ()) (q + (n₀ + own G M) + moves M₀ M) :=
  let h := counted_by pick hG room hq hM
  Law.calls_mono (calls_both (h.1 ()) (h.2 ())) (by omega)
theorem unlayer_starts (hG : G.Ok) (room : Room D.driver n₀ M₀ S₀ M) (hM : Common.Sends Threshold.Move.isOracle A M) :
    Law.Calls (· matches .start ..) ((unlayerBy D pick).run A ()) (S₀ + min G.n 128 * M) := by
  refine Law.calls_mono (Starts.unlayer_marked (e := 1) (n := S₀) ⟨rfl, fun _ _ _ => rfl, fun _ => rfl, fun _ => rfl, fun _ _ _ _ => le_rfl⟩ hG ?_ hM) (by simp)
  convert room.2.2.2.1 using 2 with x
theorem unlayer_keys (hG : G.Ok) (hr : Law.Calls startsKey D.driver r) (hM : Common.Sends Threshold.Move.isOracle A M) :
    Law.Calls startsKey ((unlayerBy D pick).run A ()) r := by
  simpa using Starts.unlayer_marked (e := 0) ⟨rfl, fun _ _ _ => rfl, fun _ => rfl, fun _ => rfl, fun _ _ _ _ => by simp [startsKey, Task.cap]⟩ hG hr hM
end MoulinMajority.Sealed.Identify
