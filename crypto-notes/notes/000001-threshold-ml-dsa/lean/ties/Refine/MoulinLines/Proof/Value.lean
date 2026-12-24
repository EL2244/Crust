import Refine.MoulinLines.Proof.Base
import MoulinTracked.Proof.Game.Tie
/-! # The two factors are linear, and their product on signs is the value of a line -/
noncomputable section
namespace Refine.MoulinLines
open Finset MoulinTracked.Lines MoulinTracked.Proof.Game
open _root_.Moulin (P Fp sign)

variable {M : Profile} {first : Fin 3 → M.Line} (A : M.Public) {n : ℕ} (w : Fin n → Fp) (x : Fin n → ℕ → Fp)
theorem read_sum (l : M.Line) (k : Fin M.length) : read M A (fun t => ∑ i, w i * x i t) l k = ∑ i, w i * read M A (x i) l k := by
  simp only [read, mul_sum]
  exact sum_congr rfl fun i _ => by ring
theorem short_sum (l : M.Line) : ∑ i, w i * short M A (x i) l = short M A (fun t => ∑ i, w i * x i t) l := by
  simp only [short, read_sum]
  rw [sum_comm, mul_sum, ← sum_add_distrib, mul_sum]
  exact sum_congr rfl fun i _ => by rw [← mul_sum]; ring
theorem long_sum (l : M.Line) : ∑ i, w i * long M A (x i) l = long M A (fun t => ∑ i, w i * x i t) l := by
  simp only [long, read_sum, mul_sum]
  rw [sum_comm, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_add, mul_sum]
  exact congrArg₂ _ (by ring) (sum_congr rfl fun k _ => by ring)

theorem four_levels (h : 4 ≤ M.length) : ∑ k : Fin M.length with k.val < 4, (1 : ℤ) = 4 := by
  rw [sum_const, Fin.card_filter_val_lt, min_eq_right h]; rfl
theorem half_fp {a : ℤ} (h : Even a) : (a : Fp) = 2 * (a / 2 : ℤ) := by
  obtain ⟨b, rfl⟩ := h
  rw [← two_mul, Int.mul_ediv_cancel_left _ two_ne_zero]; push_cast; rfl
theorem value_fp (G : Good M first) {e : ℕ → Fp} {s : M.Secret} (h : Lays M e s) (l : M.Line) :
    short M A e l * long M A e l = (Profile.value A s l : ℤ) := by
  have e1 := even_signs (univ.filter fun k : Fin M.length => k.val < 4) (fun _ => 1) (A l) (fun k => s.1 (M.point l k))
    40 (s.2.1 l) (by rw [four_levels G.length.1]; decide)
  have e2 := even_signs _ (fun k : Fin M.length => M.weight l k) (A l) (fun k => s.1 (M.point l k)) M.own (s.2.2.1 l) (G.even l)
  simp only [one_mul] at e1
  have h1 := half_fp e1
  have h2 := half_fp e2
  have h4 : (4 : Fp)⁻¹ * 4 = 1 := inv_mul_cancel₀ (by decide)
  have h5 : ∀ a b : Fp, 4⁻¹ * (2 * a) * (2 * b) = a * b := fun a b => by linear_combination (a * b) * h4
  simp only [short, long, read, h.points, h.first, h.second, Profile.value, Profile.read]
  rw [Int.cast_mul]
  simp only [Int.cast_add, Int.cast_mul, Int.cast_sum, Int.cast_ofNat] at h1 h2
  rw [h1, h2, h5]

theorem abs_sign (b : Bool) : |sign b| = 1 := by cases b <;> rfl
theorem abs_half (a : ℤ) : |a / 2| ≤ |a| := by
  rcases abs_cases a with h | h <;> rw [abs_le] <;> omega
theorem abs_sum_le {ι : Type} [Fintype ι] (S : Finset ι) (f : ι → ℤ) {c N : ℕ} (h : ∀ i ∈ S, |f i| ≤ c)
    (hN : Fintype.card ι ≤ N) : |∑ i ∈ S, f i| ≤ N * c := by
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ _ h).trans ?_)
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast (card_le_univ S).trans hN) (by positivity)
theorem abs_value (G : Good M first) (s : M.Secret) (l : M.Line) : |Profile.value A s l| ≤ (168 * 1576 : ℕ) := by
  have hr : ∀ k, |Profile.read A s l k| = 1 := fun k => by rw [Profile.read, abs_mul, abs_sign, abs_sign]; rfl
  have hc : Fintype.card (Fin M.length) ≤ 128 := by simpa using G.length.2.le
  have h1 := abs_sum_le (univ.filter fun k : Fin M.length => k.val < 4) (Profile.read A s l) (c := 1) (fun k _ => (hr k).le) hc
  have h2 := abs_sum_le (univ.filter fun k : Fin M.length => 4 ≤ k.val) (fun k => M.weight l k * Profile.read A s l k) (c := 12)
    (fun k hk => by
      rw [abs_mul, hr, mul_one, G.weight l k (mem_filter.1 hk).2 k.isLt, abs_of_nonneg (G.small _ _).1]
      exact (G.small _ _).2) hc
  have h3 : |M.own| ≤ 40 := by rw [abs_of_nonneg G.own.1]; exact G.own.2
  rw [Profile.value, abs_mul, Nat.cast_mul]
  refine mul_le_mul ((abs_half _).trans ((abs_add_le _ _).trans ?_)) ((abs_half _).trans ((abs_add_le _ _).trans ?_))
    (abs_nonneg _) (by positivity) <;> rw [abs_mul, abs_sign]
  · norm_num at h1 ⊢; omega
  · norm_num at h2 ⊢; omega
theorem abs_mixer (i j : M.Line) : |M.mixer i j| ≤ 1 := by
  unfold Profile.mixer
  split_ifs
  · rfl
  · rfl
  · rcases jacobiSym.trichotomy ((j : ℤ) - i) (M.lines - 1) with h | h | h <;> rw [h] <;> decide
/-- The integer of least size in the class of a coordinate is the coordinate. -/
theorem least_mixed (G : Good M first) (s : M.Secret) (v : M.Line) :
    ((Profile.mixed A s v : ℤ) : Fp).valMinAbs = Profile.mixed A s v := by
  have h := abs_sum_le univ (fun l => M.mixer v l * Profile.value A s l) (c := 168 * 1576) (N := 2 ^ 20) (fun l _ => by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (abs_mixer v l)).trans (abs_value A G s l)) (by simpa using G.order.2.2)
  rw [← one_mul |_|, ← abs_sign (s.2.2.2 v), ← abs_mul, ← Profile.mixed, abs_le] at h
  refine (ZMod.valMinAbs_spec _ _).2 ⟨rfl, ?_⟩
  norm_num at h ⊢
  omega
end Refine.MoulinLines
