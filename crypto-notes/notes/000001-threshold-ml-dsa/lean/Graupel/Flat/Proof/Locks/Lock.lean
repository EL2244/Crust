import Graupel.Flat.Proof.Locks.Count
import Graupel.Flat.Proof.Locks.Hides
import Graupel.Proof.Figures.SampBase
/-! # Flat Graupel: the secrets g₃ to g₀ leave the lock -/
noncomputable section
namespace Graupel.Flat.Signer
open Classical Function Common Common.Hop
open Graupel.Proof.Sign (Caps)
namespace Locks
variable {C : Caps}
theorem fits (h : 11 ≤ C.bits) : (setting C).Fits :=
  ⟨fun z => by cases z <;> infer_instance, Proof.Figures.unif_restrict (Fin.castLE_injective _), h⟩
theorem accepts : Accepts (setting C) := fun _ _ => leaves_map _ fun _ a ha => by
  obtain ⟨j, -, rfl⟩ := Option.mem_map.1 ha
  rfl
theorem price {n t : ℝ} (hn : 0 ≤ n) (t0 : 0 ≤ t) (ht : t ≤ 2 ^ 60) :
    2 * ((n + (t + (t * 50 + 6))) * t * Lock.mass) ≤ (n + 2 ^ 67) / 2 ^ 319 := by
  have a : n + (t + (t * 50 + 6)) ≤ n + 2 ^ 67 := by linarith
  calc _ ≤ 2 * ((n + 2 ^ 67) * 2 ^ 60 * Lock.mass) := by unfold Lock.mass; gcongr
    _ = _ := by
      rw [Lock.mass, show (2 : ℝ) ^ 384 = 2 ^ 319 * 2 ^ 65 by rw [← pow_add]]
      generalize (2 : ℝ) ^ 319 = x
      ring
end Locks
open Locks
theorem locks : Locks := fun C B n h few => by
  have pass := (Pass.passes _ _ _ _ _ _ _ _ (toLock C) _ _ _ lock_profile).1
    ⟨(holders.support_nonempty.some, .start, fun _ => none, ())⟩ B _ _ (lock_own B) ((Pass.meets _ _ _ _ _).1 B n few)
  have m : 0 ≤ Lock.mass := by unfold Lock.mass; positivity
  have := four (fits (by rw [h.bits]; decide)) accepts ((toLock C).run B) _ pass rfl
    (by simp only [Gains.under, Gains.counted]; positivity)
  rw [set_eq, ideal_eq] at this
  refine this.trans (add_le_add_right ?_ _)
  have := price (n := n) (t := C.tries) n.cast_nonneg C.tries.cast_nonneg (by exact_mod_cast h.tries)
  simpa [Gains.under, Gains.counted] using this
end Graupel.Flat.Signer
