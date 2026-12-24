import Sylvanite.Spec.Math.Sampler.Uniform
/-!
The vector sampler `vec` over ZMod q: a bound on its reads, equal mass for every vector, a bound on its failure
probability, and closeness to uniform up to that failure bound.
-/
open PMF ENNReal
namespace Sylvanite

namespace Sampler
theorem reads_vec (q bits n) : Reads (vec q bits n) (n * cap) :=
  ((reads_many (reads_uniform _ _) n).bind (m := 0) fun _ => .pure _ _).mono (by omega)

/-- Every vector has the same mass. -/
theorem vec_some {q bits : ℕ} [NeZero q] (hq : q ≤ 2 ^ bits) (hb : bits ≤ 64) (n : ℕ) (x : Fin n → ZMod q) :
    (vec q bits n).dist (some x) = mass q bits ^ n := by
  classical
  rw [vec, dist_map, map_apply, tsum_eq_single (some (List.ofFn fun i => (x i).val))]
  · rw [if_pos, many_uniform_some hq hb, if_pos]
    · simp [List.mem_ofFn, ZMod.val_lt]
    · simp only [Option.map_some, Option.some.injEq]; funext i; simp [toVec]
  · rintro (_ | l) h
    · simp
    · rw [many_uniform_some hq hb]
      split
      · rename_i hx
        rw [if_neg]
        rintro ⟨rfl, hv⟩
        apply h
        simp only [Option.map_some, Option.some.injEq] at hx ⊢
        subst hx
        apply List.ext_getElem (by simp)
        intro i h1 h2
        simp [toVec, List.getD_eq_getElem?_getD, ZMod.val_natCast, Nat.mod_eq_of_lt (hv _ (List.getElem_mem h1))]
      · rfl

theorem vec_some_le {q bits : ℕ} [NeZero q] (hq : q ≤ 2 ^ bits) (hb : bits ≤ 64) (n : ℕ)
    (x : Fin n → ZMod q) : (vec q bits n).dist (some x) ≤ ((q : ℝ≥0∞) ^ n)⁻¹ := by
  rw [vec_some hq hb, ENNReal.inv_pow]; gcongr; exact mass_le hq hb

theorem vec_none_le {q bits : ℕ} (hb : bits ≤ 64) (n : ℕ) :
    (vec q bits n).dist none ≤ n * (1 - (q : ℝ≥0∞) / 2 ^ bits) ^ 256 := by
  classical
  refine le_trans ?_ (many_uniform_none_le hb n)
  rw [vec, dist_map, map_apply, tsum_eq_single none]
  · simp
  · rintro (_ | r) h
    · exact absurd rfl h
    · simp

/-- The sampled vector is uniform up to the chance of failure. -/
theorem vec_close {q bits : ℕ} [NeZero q] (hq : q ≤ 2 ^ bits) (hb : bits ≤ 64) (n : ℕ) :
    Close (n * (1 - (q : ℝ≥0∞) / 2 ^ bits) ^ 256) (vec q bits n).dist
      ((uniformOfFintype (Fin n → ZMod q)).map some) := by
  classical
  refine Close.mono (close_of_le _ _ fun x => ?_) (vec_none_le hb n)
  refine (vec_some_le hq hb n x).trans_eq ?_
  rw [map_apply, tsum_eq_single x]
  · simp
  · intro y hy; simp [Ne.symm hy]

end Sampler
end Sylvanite
