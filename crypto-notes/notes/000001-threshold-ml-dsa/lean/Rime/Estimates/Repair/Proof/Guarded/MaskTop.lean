import Rime.Estimates.Repair.Proof.Guarded.Mask
import Rime.Estimates.Repair.Proof.Work
open Common.Hop
noncomputable section
namespace Rime.Estimates.Repair.Strict.Masked
open Rime.Estimates.Strict Rime.Estimates.Strict.Masked
open Classical Function Shared.Games Shared.GamesRime Common
open Rime.Estimates.Masked
open Rime.Estimates.Repair.Masked
open Rime.Estimates.Rest.Share (calls_then calls_elim work)
variable {ρ : Row} {W : World ρ.n} (g : Group (setting ρ W)) (a : Share (setting ρ W))
theorem calls_watchOffer (m : Option Seed) : Law.Calls (fun _ => true) (watchOffer (ρ := ρ) (W := W) m) 2 :=
  calls_le (n := 0) (calls_sample _) (fun _ => calls_add (calls_one _) fun _ =>
    calls_add (m := 0) (calls_elim (calls_pure _) fun _ => calls_one _) fun _ => trivial) le_rfl
theorem calls_watch (room x s m) : Law.Calls (fun _ => true) (watchStep g a room x s m) (2 * work ρ) := by
  have w : ρ.K * 2 + 24 ≤ work ρ := by unfold work; nlinarith
  cases x with
  | offer => rw [watchStep]; exact calls_ite (calls_then (calls_watchOffer m) (by omega) fun _ => trivial) trivial
  | commit u salt =>
    rw [watchStep]
    exact calls_ite (calls_then (all_values g a u salt) (by omega) fun _ => calls_ite (calls_then (calls_each fun _ => calls_one _)
      (by omega) fun _ => calls_then (calls_watchOffer m) (by omega) fun _ => trivial) trivial) trivial
  | _ => exact Law.calls_map.2 (Law.calls_mono (all_step ..) (by omega))
theorem all_strict (room x s) : Law.Calls (fun _ => true) (step g a room x s) (work ρ) := by
  have w : ρ.K * 2 + 24 ≤ work ρ := by unfold work; nlinarith
  have one (last) : Law.Calls (fun _ => true) (offer (ρ := ρ) (W := W) last) 1 :=
    calls_le (n := 0) (calls_sample _) (fun _ => calls_add (m := 0) (calls_one _) fun _ => trivial) le_rfl
  obtain ⟨s, last⟩ := s
  cases x with
  | offer => rw [step]; exact calls_ite (calls_then (one _) (by omega) fun _ => trivial) trivial
  | commit u salt =>
    rw [step]
    exact calls_ite (calls_then (all_values g a u salt) (by omega) fun _ =>
      calls_ite (calls_then (one _) (by omega) fun _ => trivial) trivial) trivial
  | _ => exact Law.calls_map.2 (all_step ..)
theorem spared_strict {c : Ask (setting ρ W) (Masked.Point ρ W) → Bool} (h : Spares c a.i) {e : ℕ}
    (hf : ∀ y, Law.Calls c (fips (ρ := ρ) (W := W) y) e) (room x s) : Law.Calls c (step g a room x s) ((16 * ρ.K + 2) * e) := by
  have zero (last) : Law.Calls c (offer (ρ := ρ) (W := W) last) 0 := no_then (calls_sample _) fun _ => no_then (no_H h _) fun _ => trivial
  obtain ⟨s, last⟩ := s
  cases x with
  | offer => rw [step]; exact calls_ite (no_then (zero _) fun _ => trivial) trivial
  | commit u salt =>
    rw [step]
    exact calls_ite (no_then (no_values h ..) fun _ => calls_ite (no_then (zero _) fun _ => trivial) trivial) trivial
  | _ => exact Law.calls_map.2 (spared_step h hf ..)
theorem fits : Fits := fun _ _ hK light =>
  ⟨⟨_, mirrors⟩, seldom, ⟨_, mark, rare, spread light, scarce hK, calls_watch, shown⟩, fun g a room x s =>
    ⟨all_strict g a room x s, spared_strict (e := 0) g a (spares_barred a.i) (fun _ => calls_call _ le_rfl) room x s⟩⟩
end Rime.Estimates.Repair.Strict.Masked
