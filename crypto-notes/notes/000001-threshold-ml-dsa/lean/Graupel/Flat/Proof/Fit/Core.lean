import Graupel.Flat.Proof.Fit.Bounds
/-! # Flat Graupel: the base form's five terms of the lock, at one place -/
noncomputable section
namespace Graupel.Flat.Shift
open Classical Finset Function Common Graupel.Lock
open Graupel.Proof Graupel.Proof.Two.Up Graupel.Proof.Two.Up.Sums
open Graupel.Proof.Flood (Lane)
variable {E : Two.Sign.Engine} {S : Two.Up.Setup E} {κ : Up.Keys E}

theorem lock_core (x : S.Exact κ) {d b : S.Ct} {u w : ℤ} (cd : S.Const κ d (u / P4) (2 ^ (-101.49 : ℝ)) (2 ^ (-122.55 : ℝ)))
    (cb : S.Const κ b (w / P) (24 * 2 ^ (-123 : ℝ)) (2 ^ (-127.9 : ℝ))) (j : Party)
    (near : ∀ k, let ct := if k = 4 then b else d
      Within (S.coef (S.phase κ (S.mul j κ.table k ct) - S.phase κ (S.switch κ.table k ct))) 0 (2 ^ (-107 : ℝ)))
    (m : Fin 5 → LockMatrix) (π : LockPlace) :
    Close (∑ k : Fin 4, P ^ k.val * S.laneSum (m k.castSucc) (S.phase κ (S.mul j κ.table k.castSucc d)) π +
      S.laneSum (m 4) (S.phase κ (S.mul j κ.table 4 b)) π) (Lock.mask m κ.k.D u w π) (2 ^ (-43.63 : ℝ) / 2 ^ 11) := by
  have same (x : S.R) : Within (S.coef (x - x)) 0 (2 ^ (-107 : ℝ)) :=
    ⟨0, by simp, fun i => by simp [EqModOne]⟩
  obtain ⟨el, n, e1, s1, a1⟩ := const_lanes x cd (by positivity) ⟨by positivity, le_rfl⟩
    (fun k => if k = 4 then S.switch κ.table k d else S.mul j κ.table k d) fun k => by
      by_cases e : k = 4
      · rw [if_pos e]; exact same _
      · have := near k; rw [if_neg e] at this ⊢; exact this
  obtain ⟨eb, n', e2, s2, a2⟩ := const_lanes x cb (by positivity)
    ⟨by positivity, Real.rpow_le_rpow_of_exponent_le one_le_two (by norm_num)⟩
    (fun k => if k = 4 then S.mul j κ.table k b else S.switch κ.table k b) fun k => by
      by_cases e : k = 4
      · have := near k; rw [if_pos e] at this ⊢; exact this
      · rw [if_neg e]; exact same _
  let a (k : Fin 5) : Lane ℤ := fun c i => (m k π.divNat c i).valMinAbs
  let D (k) := rows (κ.k.D k)
  let n₀ (k : Fin 5) := if k = 4 then n' k else n k
  refine ⟨Flood.noise a D el eb n₀ π.modNat, ?_, ?_⟩
  · have := Two.Flood.lockShift a D el eb n₀ ⟨fun k c i => by
        rw [Int.abs_eq_natAbs]; exact_mod_cast (m k π.divNat c i).natAbs_valMinAbs_le, fun k c i => (x.lanes k).1 _,
      fun k => (rows_sq fun i => (κ.k.D k i : ℝ)).trans_le (by exact_mod_cast (x.lanes k).2.1), e1, e2,
      fun k => by unfold n₀; split_ifs; exacts [s2 k, s1 k]⟩ π.modNat
    rwa [abs_mul, abs_of_pos (by positivity), mul_comm, ← le_div_iff₀ (by positivity)] at this
  · have ne (k : Fin 4) : k.castSucc ≠ 4 := (Fin.castSucc_lt_last k).ne
    have := (EqModOne.sum univ fun (k : Fin 4) _ => (a1 (m k.castSucc) k.castSucc π).times (P ^ k.val)).add (a2 (m 4) 4 π)
    simp only [Int.cast_pow, Int.cast_natCast, ne, if_false, if_true] at this
    refine this.shift 0 ?_
    have turn (k : Fin 4) (t d : ℝ) : (P : ℝ) ^ k.val * t * d / P4 = P ^ k.val * (d / P4 * t) := by ring
    unfold Lock.mask
    simp only [turn]
    simp only [Flood.noise, n₀, ne, if_false, if_true, mul_add, sum_add_distrib, a, D, Nat.cast_ofNat]
    ring
end Graupel.Flat.Shift
