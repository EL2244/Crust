import Rime.Estimates.Repair.Proof.MoveZeroBase
open Common.Hop
noncomputable section
namespace Rime.Estimates.Repair.Moves.Zeroed
open Classical Finset Function Shared.Games Shared.GamesRime Common
open Rime.Estimates.Repair.Moves.Lidded (unit avg_comm)
open scoped ENNReal
variable {G : Setting}

theorem xor_assoc' (a b c : Key) : xor (xor a b) c = xor a (xor b c) := funext fun _ => Fin.ext (by simp [xor, Nat.xor_assoc])
theorem xor_self' (a : Key) : xor a a = 0 := funext fun _ => Fin.ext (by simp [xor])
theorem xor_zero' (a : Key) : xor a 0 = a := funext fun _ => Fin.ext (by simp [xor])
theorem xor_eq_zero {a b : Key} : xor a b = 0 ↔ a = b := by
  refine ⟨fun h => ?_, fun h => h ▸ xor_self' a⟩
  have := congrArg (xor · b) h
  simpa [xor_assoc', xor_self', xor_zero', Rime.xor_comm 0 b] using this
theorem xorPad_invol (m : Fin G.width → Key) : Involutive fun y => xorPad y m := fun y =>
  funext fun k => by simp only [xorPad, xor_assoc', xor_self', xor_zero']
theorem avg_xorPad (m : Fin G.width → Key) (φ : (Fin G.width → Key) → ℝ≥0∞) :
    avg (unif (Fin G.width → Key)) (fun y => φ (xorPad y m)) = avg (unif (Fin G.width → Key)) φ := by
  conv_rhs => rw [← Rime.unif_map_invol (xorPad_invol m), avg_map]
  rfl
theorem dead_rare (hw : 0 < G.width) {len : ℕ} (hl : 0 < len) :
    avg (unif (Fin G.width → Key)) (fun y => if Live y len then 0 else 1) ≤ unit := by
  let z : Fin G.width := ⟨0, hw⟩
  refine (avg_le_avg (F' := fun y => if y z = 0 then 1 else 0) fun y _ => ?_).trans ?_
  · by_cases h : Live y len
    · simp [h]
    · have : y z = 0 := by by_contra n; exact h ⟨z, hl, n⟩
      simp [h, this]
  let mk (k : Key) : Fin G.width → Key := fun j => if j = z then k else 0
  have e (k : Key) : avg (unif (Fin G.width → Key)) (fun y => if y z = 0 then (1 : ℝ≥0∞) else 0) =
      avg (unif _) (fun y => if xorPad y (mk k) z = 0 then 1 else 0) := (avg_xorPad (mk k) _).symm
  refine ((avg_const (unif Key) _).symm.trans (congrArg (avg _) (funext e))).le.trans ?_
  rw [avg_comm]
  refine (avg_le_avg fun y _ => ?_).trans (avg_const ..).le
  have one (c : Key) : avg (unif Key) (fun k => if k = c then (1 : ℝ≥0∞) else 0) = unit := by
    unfold avg unit
    rw [tsum_eq_single c fun b hb => by simp only [hb, if_false, mul_zero]]
    simp only [if_true, mul_one]
    exact PMF.uniformOfFintype_apply c
  refine (avg_le_avg (F' := fun k => if k = y z then 1 else 0) fun k _ => ?_).trans (one _).le
  have mz : mk k z = k := if_pos rfl
  simp only [xorPad, mz, xor_eq_zero]
  by_cases hk : k = y z
  · rw [if_pos hk.symm, if_pos hk]
  · rw [if_neg (Ne.symm hk), if_neg hk]
end Rime.Estimates.Repair.Moves.Zeroed
