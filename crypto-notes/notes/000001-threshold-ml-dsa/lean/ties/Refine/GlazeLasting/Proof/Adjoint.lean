import Refine.GlazeLasting.Statement.Adjoint
import Refine.GlazeLasting.Proof.Ring.Undo
/-! # adjoint and functional move weights -/
set_option maxRecDepth 20000
namespace Refine.GlazeLasting.Ring
open Finset
open _root_.Moulin (Fp)

theorem sum_blocks {R : Type} [AddCommMonoid R] (f : ℕ → R) (c : ℕ) : ∑ m ∈ range (256 * c), f m = ∑ j ∈ range c, ∑ i ∈ range 256, f (256 * j + i) := by
  induction c with
  | zero => simp
  | succ c ih => rw [mul_add, mul_one, sum_range_add, ih, sum_range_succ _ c]
theorem each_at {α : Type} [Inhabited α] {c j i : ℕ} (g : ℕ → ℕ → α) (hj : j < c) (hi : i < 256) : (each (256 * c) g)[256 * j + i]! = g j i := by
  rw [each, map_range_get _ (by omega), show (256 * j + i) / 256 = j by omega, show (256 * j + i) % 256 = i by omega]
theorem root_ne (i : ℕ) : root i ≠ 0 := pow_ne_zero _ psi_ne
theorem root_turn (i : ℕ) {u : ℕ} (hu : u ≤ 256) : root i ^ u * root i ^ (256 - u) = -1 := by
  rw [← pow_add, show u + (256 - u) = 256 by omega, root, ← pow_mul, mul_comm, pow_mul, psi_half, pow_succ, pow_mul]; simp
theorem flip_back {V : List ZQ} {c j u : ℕ} (hV : V.length = 256 * c) (hj : j < c) (hu : u < 256) :
    (flip (backward V))[256 * j + u]! = (∑ i ∈ range 256, V[256 * j + i]! * root i ^ u) / 256 := by
  have l : (backward V).length = 256 * c := by simp [backward, each, hV]
  rw [flip, l, each_at _ hj hu]
  split_ifs with h
  · subst h; rw [← add_zero (256 * j), backward, hV, each_at _ hj hu]; simp
  · rw [backward, hV, each_at _ hj (by omega), ← neg_div, ← sum_neg_distrib]
    refine congrArg (· / 256) (sum_congr rfl fun i _ => ?_)
    rw [eq_div_of_mul_eq (pow_ne_zero _ (root_ne i)) (root_turn i hu.le)]; ring
theorem forward_flip {g : List ZQ} {c j i : ℕ} (hg : g.length = 256 * c) (hj : j < c) (hi : i < 256) :
    (forward (flip g))[256 * j + i]! = ∑ w ∈ range 256, g[256 * j + w]! / root i ^ w := by
  have l : (flip g).length = 256 * c := by simp [flip, each, hg]
  rw [forward, l, each_at _ hj hi, sum_range_succ' _ 255, sum_range_succ' _ 255, ← sum_range_reflect _ 255]
  refine congrArg₂ (· + ·) ?_ ?_
  · refine sum_congr rfl fun w hw => ?_
    have := mem_range.1 hw
    rw [flip, hg, each_at _ hj (by omega), if_neg (by omega), show 255 - 1 - w + 1 = 256 - (w + 1) by omega, show 256 - (256 - (w + 1)) = w + 1 by omega,
      eq_div_iff (pow_ne_zero _ (root_ne i)), mul_assoc, mul_comm (root i ^ _), root_turn i (by omega)]; ring
  · rw [flip, hg, each_at _ hj (by omega)]; simp

theorem adjoins : Adjoins := by
  refine ⟨fun k A g x hg hx => ?_, fun c w v hw hv => ?_⟩
  · have fx {u i : ℕ} (hu : u < k) (hi : i < 256) : (forward x)[256 * u + i]! = ∑ t ∈ range 256, x[256 * u + t]! * root i ^ t := by
      rw [forward, hx, each_at _ hu hi]
    have left : pair (256 * k) (text.adjoint k A g) x = ∑ u ∈ range k, ∑ i ∈ range 256, ∑ j ∈ range A.length,
        (∑ w ∈ range 256, g[256 * j + w]! / root i ^ w) * entry k A j u i * (forward x)[256 * u + i]! / 256 := by
      rw [pair, sum_blocks]
      refine sum_congr rfl fun u hu => ?_
      have hu := mem_range.1 hu
      rw [sum_congr rfl fun t ht => by rw [text, flip_back (c := k) (by simp [each]) hu (mem_range.1 ht), sum_div, sum_mul], sum_comm]
      refine sum_congr rfl fun i hi => ?_
      have hi := mem_range.1 hi
      have e : ∑ j ∈ range A.length, (forward (flip g))[256 * j + i]! * entry k A j u i =
          ∑ j ∈ range A.length, (∑ w ∈ range 256, g[256 * j + w]! / root i ^ w) * entry k A j u i :=
        sum_congr rfl fun j hj => by rw [forward_flip hg (mem_range.1 hj) hi]
      rw [each_at _ hu hi, e, ← sum_div, ← sum_mul, fx hu hi, mul_sum, sum_div]
      exact sum_congr rfl fun t _ => by ring
    have right : pair (256 * A.length) g (backward (text.inner k A (forward x))) = ∑ j ∈ range A.length, ∑ w ∈ range 256, ∑ i ∈ range 256, ∑ u ∈ range k,
        g[256 * j + w]! / root i ^ w * entry k A j u i * (forward x)[256 * u + i]! / 256 := by
      rw [pair, sum_blocks]
      refine sum_congr rfl fun j hj => sum_congr rfl fun w hw => ?_
      rw [backward, show (text.inner k A (forward x)).length = 256 * A.length by simp [text, each], each_at _ (mem_range.1 hj) (mem_range.1 hw), sum_div, mul_sum]
      refine sum_congr rfl fun i hi => ?_
      rw [text, each_at _ (mem_range.1 hj) (mem_range.1 hi), sum_div, sum_div, mul_sum]
      exact sum_congr rfl fun u _ => by ring
    rw [left, right]
    simp only [sum_mul, sum_div]
    rw [sum_congr rfl fun u _ => sum_comm, sum_comm]
    refine sum_congr rfl fun j _ => ?_
    rw [sum_congr rfl fun u _ => sum_comm, sum_comm]
    exact sum_congr rfl fun w _ => sum_comm
  · rw [pair, pair, sum_blocks, sum_blocks]
    refine sum_congr rfl fun j hj => ?_
    have hj := mem_range.1 hj
    have e : ∀ u ∈ range 256, ((functional w).map (Int.cast : ℤ → Fp))[256 * j + u]! * v[256 * j + u]! =
        ∑ i ∈ range 256, w[256 * j + i]! * (_root_.Moulin.Proof.psi ^ ((2 * i + 1) * u) * v[256 * j + u]!) := fun u hu => by
      have hu := mem_range.1 hu
      rw [functional, each, List.map_map, hw, map_range_get _ (by omega), Function.comp, ZMod.coe_valMinAbs, show (256 * j + u) / 256 = j by omega,
        show (256 * j + u) % 256 = u by omega, sum_mul]
      exact sum_congr rfl fun i _ => mul_assoc ..
    rw [sum_congr rfl e, sum_comm]
    refine sum_congr rfl fun i hi => ?_
    have hi := mem_range.1 hi
    rw [← mul_sum, slotsOf, hv, each_at _ hj hi, _root_.Moulin.Proof.ntt, Fin.val_ofNat, Nat.mod_eq_of_lt hi,
      ← Fin.sum_univ_eq_sum_range (fun u => _root_.Moulin.Proof.psi ^ ((2 * i + 1) * u) * v[256 * j + u]!)]
    rfl
end Refine.GlazeLasting.Ring
