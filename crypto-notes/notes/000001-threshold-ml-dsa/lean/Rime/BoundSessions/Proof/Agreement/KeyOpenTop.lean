import Rime.BoundSessions.Proof.Agreement.KeyOpenClimb
import Rime.BoundSessions.Proof.KeyGeneration.OpenTop
open Common.Hop
namespace Rime.BoundSessions.Agreement.Keygen
export Rime.Keygen (Fit)
end Rime.BoundSessions.Agreement.Keygen
namespace Rime.BoundSessions.Agreement.Keygen
export Rime.BoundSessions.Keygen (Caller Op Op.isOra W)
end Rime.BoundSessions.Agreement.Keygen
namespace Rime.BoundSessions.Agreement.Keygen.Opening
export Rime.Keygen.Opening (avg_plus calls_none climb init unit unit_ne_top unit_real unmade unmade_init)
end Rime.BoundSessions.Agreement.Keygen.Opening
namespace Rime.BoundSessions.Agreement.Keygen.Opening
export Rime.BoundSessions.Keygen.Opening (Dead Inv Low' dead_stay guess_step host)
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
variable {G : Setting} {T : Signer G} {C' : PieceSet G} {ld : Party G}
theorem avg_ne_top (lv c) (B : Caller T) :
    (avg (unif _) fun x => Hop.val (host C' ld lv) (final c) (B ()) (init x, fun _ => none)) ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top ((avg_le_avg fun _ _ =>
    val_le_falls (fun _ => 1) (fun _ _ => PMF.coe_le_one ..) (fun _ _ => (avg_const ..).le) _ _).trans (avg_const ..).le)
theorem guess_hop {w M : ℕ} (fit : Fit T C' ld w) (c) (B : Caller T) (hM : Sends Op.isOra B M) :
    (boxed C' ld 12 T c).chance B ≤ (boxed C' ld 13 T c).chance B + (G.W.qRun * M + 1 : ℕ) / 2 ^ 256 := by
  have e : ((G.W.qRun * M + 1 : ℕ) / 2 ^ 256 : ℝ) = (G.W.qRun * (M * unit) + unit : ℝ≥0∞).toReal := by
    rw [ENNReal.toReal_add (by finiteness [unit_ne_top]) unit_ne_top]
    simp only [ENNReal.toReal_mul, unit_real, ENNReal.toReal_natCast]; push_cast; ring
  rw [boxed_val, boxed_val, e, ← ENNReal.toReal_add (avg_ne_top 13 c B) (by finiteness [unit_ne_top])]
  refine ENNReal.toReal_mono (by finiteness [unit_ne_top, avg_ne_top (C' := C') (ld := ld) 13 c B]) ?_
  rw [← avg_const (unif (Key × Dig × Mat)) (_ + unit), ← avg_plus]
  refine avg_le_avg fun x _ => ?_
  rw [← unmade_init (T := T) x]
  exact climb (bar := fun _ => false) (Inv M) Dead (fun s => unmade s.1 * (M * unit) + unit) (fun _ _ => PMF.coe_le_one ..)
    (dead_final c) (dead_stay C' ld 12) (fun _ _ _ _ => le_self_add) (fun x s n F F' _ => guess_step fit x s n F F') (B ()) M _ (hM ())
    (calls_none _) ⟨fun _ _ _ => rfl, rfl, (zero_add _).le, fun _ => rfl, fun _ _ _ _ => rfl⟩
end Opening
theorem opens (tl : Tools) : Opens := fun _ _ c C' ld _ B _ _ fit hv hM =>
  ⟨Opening.factor_hop C' ld c B tl fit hv hM, Opening.guess_hop fit c B hM⟩
end Keygen
end Agreement
end
end BoundSessions
end Rime
