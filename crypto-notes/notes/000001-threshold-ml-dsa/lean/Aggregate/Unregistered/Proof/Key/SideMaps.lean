import Aggregate.Circuit.Proof.MessageRows.Table
import Aggregate.Unregistered.Statement.Key.Side
open Aggregate.Circuit.Rounds.Circ.Slot Aggregate.Circuit.Rounds.Circ.Slot.Each

open Aggregate.Circuit.Compact Finset

namespace Aggregate.Circuit.Unregistered.Side

open Aggregate.Circuit.Rounds.Circ.Slot.Each

variable {F : Type} [CommRing F]

theorem sum_grid (m : ℕ) (f : ℕ → F) : ∀ n, ∑ j ∈ range (m * n), f j = ∑ v ∈ range n, ∑ u ∈ range m, f (u + m * v)
  | 0 => by simp
  | n + 1 => by
    rw [Nat.mul_succ, sum_range_add, sum_range_succ, sum_grid m f n]
    congr 1
    exact sum_congr rfl fun u _ => by rw [Nat.add_comm]

theorem ext_add (a b : ℕ) (f x : ℕ → F) :
    Each.ext (a + b) f x = Each.ext b (fun v => Each.ext a (fun u => f (u + 2 ^ a * v)) x) fun i => x (a + i) := by
  unfold Each.ext
  rw [pow_add, sum_grid]
  refine sum_congr rfl fun v _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun u hu => ?_
  rw [eqN_add a b x u v (mem_range.1 hu)]
  ring

theorem ext_congr {n : ℕ} {f g x y : ℕ → F} (hf : ∀ j < 2 ^ n, f j = g j) (hx : ∀ i < n, x i = y i) :
    Each.ext n f x = Each.ext n g y :=
  sum_congr rfl fun j hj => by rw [eqN_congr hx, hf j (mem_range.1 hj)]

theorem ext_comm (a b : ℕ) (g : ℕ → ℕ → F) (x y : ℕ → F) :
    Each.ext a (fun u => Each.ext b (fun v => g u v) y) x = Each.ext b (fun v => Each.ext a (fun u => g u v) x) y := by
  unfold Each.ext
  simp only [mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun v _ => sum_congr rfl fun u _ => by ring

theorem ext_ones (g x : ℕ → F) (hx : ∀ i < 4, x i = 1) : Each.ext 4 g x = g 15 := by
  rw [← ext_bits 4 g 15 (by norm_num)]
  refine ext_congr (fun _ _ => rfl) fun i hi => ?_
  rw [hx i hi]
  interval_cases i <;> rfl

theorem ext6 (f x : ℕ → F) :
    Each.ext 6 f x = Each.ext 3 (fun v => Each.ext 3 (fun u => f (u + 2 ^ 3 * v)) x) fun i => x (3 + i) := ext_add 3 3 f x
theorem ext9 (f x : ℕ → F) :
    Each.ext 9 f x = Each.ext 2 (fun v => Each.ext 7 (fun u => f (u + 2 ^ 7 * v)) x) fun i => x (7 + i) := ext_add 7 2 f x
theorem ext10 (f x : ℕ → F) :
    Each.ext 10 f x = Each.ext 2 (fun v => Each.ext 8 (fun u => f (u + 2 ^ 8 * v)) x) fun i => x (8 + i) := ext_add 8 2 f x
theorem ext12 (f x : ℕ → F) : Each.ext 12 f x =
    Each.ext 3 (fun k => Each.ext 2 (fun y => Each.ext 7 (fun t => f (t + 2 ^ 7 * (k + 2 ^ 3 * y))) x) fun i => x (7 + (3 + i)))
      fun i => x (7 + i) :=
  (ext_add 7 5 f x).trans ((ext_add 3 2 _ _).trans (ext_comm 3 2 _ _ _).symm)
theorem ext14 (f x : ℕ → F) : Each.ext 14 f x =
    Each.ext 2 (fun y => Each.ext 4 (fun b => Each.ext 8 (fun t => f (t + 2 ^ 8 * (b + 2 ^ 4 * y))) x) fun i => x (8 + i))
      fun i => x (8 + (4 + i)) :=
  (ext_add 8 6 f x).trans (ext_add 4 2 _ _)

theorem side_point : SidePoint := by
  intro F _ m low bit pa u z pl wd
  rw [Nat.add_comm m 3, ext_add 3 m]
  refine ext_congr (fun l _ => ?_) fun i _ => by simp [pl]
  rw [ext6 _ bit]
  refine ext_congr (fun jl _ => ?_) fun i hi => by simp [pl, hi]
  rw [ext12]
  refine ext_congr (fun k hk => ?_) fun i hi => by
    simp only [wd]; rw [if_neg (by omega), if_pos (by omega)]; congr 1; omega
  rw [ext9]
  refine ext_congr (fun y _ => ?_) fun i _ => by
    simp only [wd]; rw [if_neg (by omega), if_neg (by omega)]; congr 1; omega
  refine ext_congr (fun t ht => ?_) fun i hi => by simp [wd, hi]
  refine ext_congr (fun b _ => ?_) fun _ _ => rfl
  unfold laneBit wordAt lane31
  rw [show 8 * l + (k + 2 ^ 3 * jl) / 8 = jl + 2 ^ 3 * l by omega,
    show 30 * 4096 + (4096 + 128 * ((k + 2 ^ 3 * jl) % 8 + 8 * ((t + 2 ^ 7 * y) / 128)) + (t + 2 ^ 7 * y) % 128) =
      126976 + (t + 2 ^ 7 * (k + 2 ^ 3 * y)) by omega]

theorem block_first (f wd : ℕ → F) :
    Each.ext 14 (fun w => f (114688 + w)) (fun i => if i < 8 then wd i else if i < 12 then 1 else wd (i - 4)) =
      Each.ext 10 (fun w => f (sigWord (7168 + w))) wd := by
  rw [ext14, ext10]
  refine ext_congr (fun y hy => ?_) fun i _ => by
    rw [if_neg (by omega), if_neg (by omega)]; congr 1; omega
  rw [ext_ones _ _ fun i hi => by rw [if_neg (by omega), if_pos (by omega)]]
  refine ext_congr (fun t ht => ?_) fun i hi => by rw [if_pos hi]
  rw [show sigWord (7168 + (t + 2 ^ 8 * y)) = 114688 + (t + 2 ^ 8 * (15 + 2 ^ 4 * y)) by unfold sigWord; omega]

theorem block_second (f pj : ℕ → F) :
    Each.ext 13 (fun a => ∑ w ∈ range 512, if sigWord (7168 + w) = 114688 + a then f w else 0) pj =
      (∏ i ∈ Ico 8 12, pj i) * Each.ext 9 f fun i => if i < 8 then pj i else pj (i + 4) := by
  unfold Each.ext
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun w hw => ?_
  have hw' : w < 512 := mem_range.1 hw
  rw [sum_eq_single (w % 256 + 2 ^ 8 * (15 + 2 ^ 4 * (w / 256))), if_pos (by unfold sigWord; omega)]
  · have h1 := eqN_add 8 5 pj (w % 256) (15 + 2 ^ 4 * (w / 256)) (by omega)
    have h2 := eqN_add 4 1 (fun i => pj (8 + i)) 15 (w / 256) (by norm_num)
    have h3 := eqN_add 8 1 (fun i => if i < 8 then pj i else pj (i + 4)) (w % 256) (w / 256) (by omega)
    have h4 : eqN 4 (fun i => pj (8 + i)) 15 = ∏ i ∈ Ico 8 12, pj i := by
      simp +decide [eqN, prod_Ico_eq_prod_range, prod_range_succ]
    have h5 : eqN 8 (fun i => if i < 8 then pj i else pj (i + 4)) (w % 256) = eqN 8 pj (w % 256) :=
      eqN_congr (fun i hi => if_pos hi) _
    have h6 : eqN 1 (fun i => if 8 + i < 8 then pj (8 + i) else pj (8 + i + 4)) (w / 256) =
        eqN 1 (fun i => pj (8 + (4 + i))) (w / 256) :=
      eqN_congr (fun i _ => by rw [if_neg (by omega)]; congr 1; omega) _
    rw [show w % 256 + 2 ^ 8 * (w / 256) = w by omega, h5, h6] at h3
    rw [show eqN 13 pj _ = _ from h1, show eqN 5 (fun i => pj (8 + i)) _ = _ from h2, h4,
      show eqN 9 (fun i => if i < 8 then pj i else pj (i + 4)) w = _ from h3]
    ring
  · intro a _ hne
    rw [if_neg (by unfold sigWord; omega), mul_zero]
  · intro h
    exact absurd (mem_range.2 (by omega)) h

theorem block_maps : BlockMaps := fun _ _ f wd pj => ⟨block_first f wd, block_second f pj⟩

end Aggregate.Circuit.Unregistered.Side
