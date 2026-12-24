import Ml87.Glaze.Groups.Proof.Check.Rows
import Ml87.Glaze.Centred.Proof.Check.Roots
-- A copy of `Ml87.Glaze.Joined.Proof.Check.Bounds` for keys on small groups.
/-! # Sizes in the key check -/
noncomputable section
namespace Glaze.Game.Joined.Check
open Common hiding Vec
open Common.KeyOnly JointTest Classical Row
open Finset hiding image
open Centred (cos_err cos_le card_rest mass atRoot_le product_zero sqrt_lt sqrt_le)
variable {L : Line} {x : Pair} {g : Fin 128 → ℤ}

/-! ## The parts of the program -/
def room (L : Line) (g : Fin 128 → ℤ) : ℤ := 2 * L.follow.half - 2 ^ 72 / 10 ^ 6 - 2 ^ 12 - 60 * g 0
def K4 (L : Line) (g : Fin 128 → ℤ) : Prop := 0 ≤ room L g ∧ 5490 * (2 * ∑ t with t ≠ 0, g t ^ 2).sqrt ≤ 100 * room L g
def K3 (L : Line) (k : Fin 256 → ℤ) : Prop :=
  0 ≤ L.follow.b ^ 2 - 60 * ∑ t, k t ^ 2 ∧ 5490 ^ 2 * (∑ t, polyMul k k t ^ 2 - (∑ t, k t ^ 2) ^ 2) ≤ (100 * (L.follow.b ^ 2 - 60 * ∑ t, k t ^ 2)) ^ 2
def target (L : Line) (g : Fin 128 → ℤ) (z : Fin 128) : ℤ :=
  L.follow.scale / 2 ^ 20 * (max ((atRoot g z / 2 ^ 48 * L.cover + 2 ^ 63) / 2 ^ 64) (2 ^ 44) * 2 ^ 64).sqrt / 2 ^ 76
def clipped (L : Line) (g : Fin 128 → ℤ) (t : Fin 128) : ℤ :=
  let v := (∑ z, target L g z * cosine t z + 2 ^ 86) / 2 ^ 87
  if t = 0 then v else min (max v (-364)) 364
theorem kappa_eq (t) : kappa L.toRow L.follow.scale g t = if t = 0 then clipped L g t + 1 -
    (univ.inf' univ_nonempty fun z => atRoot (clipped L g) z - 2 ^ 16 * target L g z) / 2 ^ 48 else clipped L g t := rfl
theorem check_eq : L.keyCheck x = if K4 L (L.gamma x) ∧ |kappa L.toRow L.follow.scale (L.gamma x) 0| ≤ 29524 ∧ K3 L (selfAdjoint (kappa L.toRow L.follow.scale (L.gamma x))) then
    some (kappa L.toRow L.follow.scale (L.gamma x)) else none := by
  rw [Line.keyCheck]; congr 1
theorem kappa_le {t} (h : t ≠ 0) : |kappa L.toRow L.follow.scale g t| ≤ 364 := by rw [kappa_eq, if_neg h, clipped, if_neg h, abs_le]; omega
theorem kappa_ge (z) : 2 ^ 16 * target L g z + 2 ^ 48 ≤ atRoot (kappa L.toRow L.follow.scale g) z := by
  have a := inf'_le (fun z => atRoot (clipped L g) z - 2 ^ 16 * target L g z) (mem_univ z)
  have e : ∑ t with t ≠ 0, kappa L.toRow L.follow.scale g t * cosine t z = ∑ t with t ≠ 0, clipped L g t * cosine t z :=
    sum_congr rfl fun t ht => by rw [kappa_eq, if_neg (mem_filter.1 ht).2]
  rw [atRoot, e, kappa_eq, if_pos rfl]
  conv at a => rhs; rw [atRoot]
  omega

/-! ## Step 1 at place zero -/
theorem gamma_zero (h : In L) : L.gamma x 0 = ∑ p, (∑ j with sort j = p, ∑ k, polyOf x j k ^ 2) * ((L.reduced p).2 * 2 ^ 64) / ((L.reduced p).1 * L.D ^ 2) :=
  sum_congr rfl fun p _ => by
    have := (h.variances p).1
    rw [show Fin.castLE _ (0 : Fin 128) = (0 : Fin 256) from rfl]
    simp only [product_zero]
    exact Int.tdiv_eq_ediv_of_nonneg (by positivity)
theorem part_nonneg (h : In L) (p) : 0 ≤ (∑ j with sort j = p, ∑ k, polyOf x j k ^ 2) * ((L.reduced p).2 * 2 ^ 64) / ((L.reduced p).1 * L.D ^ 2) := by
  obtain ⟨a, b, -⟩ := h.variances p
  positivity
theorem gamma_nonneg (h : In L) : 0 ≤ L.gamma x 0 := by rw [gamma_zero h]; exact sum_nonneg fun p _ => part_nonneg h p
/-- A long entry leaves no room. -/
theorem long_room (h : In L) {j k} (long : 2 ^ 21 ≤ |polyOf x j k|) : room L (L.gamma x) < 0 := by
  obtain ⟨a, b, c⟩ := h.variances (sort j)
  have d := h.scaled
  have big : 2 ^ 42 ≤ ∑ i with sort i = sort j, ∑ k, polyOf x i k ^ 2 := by
    refine le_trans ?_ ((single_le_sum (f := fun k => polyOf x j k ^ 2) (fun _ _ => by positivity) (mem_univ k)).trans
      (single_le_sum (f := fun i => ∑ k, polyOf x i k ^ 2) (fun _ _ => by positivity) (by simp)))
    rw [← sq_abs]; nlinarith
  have e := (Int.ediv_le_ediv (c := (L.reduced (sort j)).1 * L.D ^ 2) (by positivity)
    (mul_le_mul_of_nonneg_right big (show 0 ≤ (L.reduced (sort j)).2 * 2 ^ 64 by positivity))).trans
    (single_le_sum (fun p _ => part_nonneg (x := x) h p) (mem_univ (sort j)))
  rw [← gamma_zero h] at e
  rw [room]
  omega

/-! ## Sizes after (K4) -/
theorem mass_le (h : In L) (g0 : 0 ≤ g 0) (k : K4 L g) : mass g ≤ 2 ^ 58 := by
  obtain ⟨r, c⟩ := k
  have n := h.numbers
  have d := sqrt_lt (2 * ∑ t with t ≠ 0, g t ^ 2)
  have s0 := Int.sqrt_nonneg (2 * ∑ t with t ≠ 0, g t ^ 2)
  generalize (2 * ∑ t with t ≠ 0, g t ^ 2).sqrt = s at c d s0
  have e := sq_sum_le_card_mul_sum_sq (s := {t : Fin 128 | t ≠ 0}) (f := fun t => |g t|)
  simp only [sq_abs, card_rest] at e
  have f : ∑ t with t ≠ 0, |g t| ≤ 8 * (s + 1) := (abs_le_of_sq_le_sq' (by
    have := sq_nonneg (s + 1)
    rw [mul_pow]
    push_cast at e
    linarith) (by positivity)).2
  rw [mass, abs_of_nonneg g0]
  rw [room] at r c
  omega
/-- The reserve with 64 bits after the point. -/
def spare (L : Line) : ℤ := max (1200 ^ 2 * (L.reduced 2).2 * 2 ^ 64 / (L.reduced 2).1) (32 * 941 ^ 2 * (L.reduced 0).2 * 2 ^ 64 / (L.reduced 0).1)
theorem cover_eq (h : In L) : L.cover = 2 ^ 64 * 2 ^ 64 / (2 ^ 64 - spare L) := by
  have a := (h.variances 0).1
  have b := (h.variances 2).1
  rw [cover, Int.tdiv_eq_ediv_of_nonneg (by positivity), Int.tdiv_eq_ediv_of_nonneg (by positivity), Int.tdiv_eq_ediv_of_nonneg (by positivity), spare]
theorem spare_le (h : In L) : 0 ≤ spare L ∧ spare L ≤ 2 ^ 61 := by
  obtain ⟨a, b, -⟩ := h.variances 0
  obtain ⟨e, f, -⟩ := h.variances 2
  obtain ⟨c, d⟩ := h.reserve
  exact ⟨le_max_of_le_left (by positivity), max_le (Int.ediv_le_of_le_mul f (by linarith)) (Int.ediv_le_of_le_mul b (by linarith))⟩
theorem cover_le (h : In L) : 2 ^ 64 ≤ L.cover ∧ L.cover ≤ 5 * 2 ^ 62 := by
  obtain ⟨a, b⟩ := spare_le h
  rw [cover_eq h]
  exact ⟨Int.le_ediv_of_mul_le (by omega) (by omega), Int.ediv_le_of_le_mul (by omega) (by omega)⟩
theorem square_le (h : In L) (w : mass g ≤ 2 ^ 58) (z) : (atRoot g z / 2 ^ 48 * L.cover + 2 ^ 63) / 2 ^ 64 ≤ 6 * 2 ^ 56 := by
  have a := abs_le.1 ((atRoot_le g z).trans (mul_le_mul_of_nonneg_left w (by norm_num)))
  obtain ⟨c, d⟩ := cover_le h
  have b : |atRoot g z / 2 ^ 48| ≤ 2 ^ 58 + 2 ^ 16 := abs_le.2 ⟨by omega, by omega⟩
  have e : |atRoot g z / 2 ^ 48 * L.cover| ≤ (2 ^ 58 + 2 ^ 16) * (5 * 2 ^ 62) := by
    rw [abs_mul, abs_of_nonneg (by omega : 0 ≤ L.cover)]; gcongr
  rw [abs_le] at e
  omega

end Glaze.Game.Joined.Check
