import Rime.BoundSessions.Proof.Agreement.KeyOpenTop
import Rime.BoundSessions.Proof.KeyGeneration.Idle
open Common.Hop
namespace Rime.BoundSessions.Agreement.Keygen
export Rime.BoundSessions.Keygen (W)
end Rime.BoundSessions.Agreement.Keygen
namespace Rime.BoundSessions.Agreement.Keygen.Opening
export Rime.Keygen.Opening (climb unit unit_ne_top unit_real unmade unmade_init)
end Rime.BoundSessions.Agreement.Keygen.Opening
namespace Rime.BoundSessions.Agreement.Keygen.Opening
export Rime.BoundSessions.Keygen.Opening (Calm Dead Low' dead_stay host idle_step)
end Rime.BoundSessions.Agreement.Keygen.Opening
noncomputable section
namespace Rime
namespace BoundSessions
section
namespace Agreement
namespace Keygen
namespace Opening
open Classical Finset Function Shared.Games Shared.GamesRime Common
open scoped ENNReal
variable {G : Setting} {T : Signer G} (C' : PieceSet G) (ld : Party G)
theorem idle_top : Idles := fun G T c C' ld _ B _ M _ _ hM h => by
  have e : ((G.W.qRun * M : ℕ) / 2 ^ 256 : ℝ) = (G.W.qRun * (M * unit) : ℝ≥0∞).toReal := by
    simp only [ENNReal.toReal_mul, unit_real, ENNReal.toReal_natCast]; push_cast; ring
  show (boxed C' ld 2 T c).chance B ≤ _
  rw [boxed_val, e]
  refine ENNReal.toReal_mono (by finiteness [unit_ne_top]) ((avg_le_avg fun x _ => ?_).trans (avg_const ..).le)
  rw [← unmade_init (T := T) x]
  refine (climb (h' := host C' ld 2) (fin' := fun _ _ => 0) (Calm M) Dead (fun s => unmade s.1 * (M * unit) + 0)
    (fun _ _ => PMF.coe_le_one ..) (dead_final c) (dead_stay C' ld 2) (fun a s _ i => ?_) (fun x s n F F' b => idle_step C' ld x b s n F F') (B ()) M _ (hM ()) h
    ⟨fun _ _ _ => rfl, rfl, (zero_add _).le, rfl, rfl, rfl, rfl⟩).trans ?_
  · have : final c a s = 0 := by
      unfold final ending; rw [i.2.1, i.2.2.2.2.2.2]; cases a <;> simp [lazy_pure]
    exact this.le.trans zero_le
  · rw [le_zero_iff.1 (val_le_falls (fun _ => 0) (fun _ _ => le_rfl) (fun _ _ => (avg_const ..).le) _ _), zero_add, add_zero]
end Opening
theorem idles : Idles := Opening.idle_top
end Keygen
end Agreement
end
end BoundSessions
end Rime
