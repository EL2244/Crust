import Graupel.Proof.FloodHopSpec
import Graupel.Proof.FloodLock
import Graupel.Proof.FloodSum
noncomputable section
namespace Graupel.Proof.Flood
open Classical Finset Real
variable {s th b : ℝ}

theorem two_sq (x : ℝ) : ((2 : ℝ) ^ x) ^ 2 = 2 ^ (2 * x) := by
  rw [← rpow_natCast, ← rpow_mul zero_le_two, mul_comm]; norm_num
theorem exp_small (h0 : 0 ≤ th) (hb : th ≤ 1 / 2 ^ 50) : exp (th * 16384) ≤ 1.0001 := by
  have u : th * 16384 ≤ 1 / 2 ^ 30 := by linarith
  have c := (abs_le.1 (abs_exp_sub_one_sub_id_le (x := th * 16384) (abs_le.2 ⟨by linarith, by linarith⟩))).2
  nlinarith
theorem ratio_le (h0 : 0 ≤ th) (h : th ≤ b) (hb : b ≤ 1 / 2 ^ 50) : ratio 16384 th ≤ 8193 * b ^ 2 := by
  have f : 16384 * b ^ 2 / 2 * 1.0001 ≤ 8193 * b ^ 2 := by nlinarith [sq_nonneg b]
  have e : th ^ 2 ≤ b ^ 2 := by gcongr
  have g : 1 + th ≤ exp th := by linarith [add_one_le_exp th]
  have d : (1 + th) ^ (16384 : ℝ) ≤ 1.0001 :=
    ((rpow_le_rpow (by positivity) g (by norm_num)).trans_eq (exp_mul _ _).symm).trans (exp_small h0 (h.trans hb))
  exact (mul_le_mul (by gcongr) d (by positivity) (by positivity)).trans f
theorem edge_le (h : eps s ≤ b) (hb : b ≤ 1 / 2 ^ 50) : edge 16384 s ≤ 2.001 * b := by
  have := eps_pos s
  rw [edge, div_le_iff₀ (by norm_num)]; nlinarith
theorem wide_sum (h : 4.25 ≤ s) : ratio 16384 (join s) ≤ 8193 * (1 / 2 ^ 200) ^ 2 := by
  have := (eps_half (s := s) (k := 200) (m := 0.01) (by norm_num) (by nlinarith)).trans (two_small 200 (by norm_num))
  exact ratio_le (join_pos s).le (by unfold join; linarith) (by norm_num)
theorem wide_edge (h : 4.25 ≤ s) : edge 16384 s ≤ 2.001 * (1 / 2 ^ 250) := by
  have := (eps_le (s := s) (k := 250) (m := 0) (by norm_num) (by nlinarith)).trans (two_small 250 (by norm_num))
  exact edge_le (by linarith) (by norm_num)
theorem two_sum : ratio 16384 (join 2) ≤ 8193 * (1.072 / 2 ^ 56) ^ 2 := by
  have := (eps_half (s := 2) (k := 55.9) (m := 0.01) (by norm_num) (by norm_num)).trans
    (two_le (-56) 1 10 1.072 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  exact ratio_le (join_pos 2).le (by unfold join; norm_num at this ⊢; linarith) (by norm_num)
theorem two_edge : edge 16384 2 ≤ 2.001 * (1.072 / 2 ^ 113) := by
  have := (eps_le (s := 2) (k := 112.9) (m := 0) (by norm_num) (by norm_num)).trans
    (two_le (-113) 1 10 1.072 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  exact edge_le (by norm_num at this ⊢; linarith) (by norm_num)
theorem fold_pos : 0 < fold := by unfold fold; positivity
theorem fold_le : ratio 16384 fold ≤ 8193 * (1.1344 / 2 ^ 59) ^ 2 := by
  have a := two_le (x := -58.9) (-59) 1 10 1.0718 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b := two_small (k := 63) 63 (by norm_num)
  have c := two_small (k := 121.9) 121 (by norm_num)
  exact ratio_le fold_pos.le ((add_le_add (add_le_add a b) c).trans (by norm_num)) (by norm_num)
theorem samp_le : samp ≤ 1.51572 / 2 ^ 93 :=
  (two_le (x := -92.4) (-93) 3 5 1.51572 (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans (by norm_num)
theorem squares : ((2 : ℝ) ^ (-93.3 : ℝ)) ^ 2 ≤ 1.31951 / 2 ^ 187 ∧ ((2 : ℝ) ^ (-55.64 : ℝ)) ^ 2 ≤ 1.6472 / 2 ^ 112 ∧
    ((2 : ℝ) ^ (-44.13 : ℝ)) ^ 2 ≤ 1.670176 / 2 ^ 89 ∧ ((2 : ℝ) ^ (-114.8 : ℝ)) ^ 2 ≤ 1 / 2 ^ 229 ∧
    ((2 : ℝ) ^ (41.49 : ℝ)) ^ 2 ≤ 2 ^ 82 * 1.97247 ∧ ((2 : ℝ) ^ (29.32 : ℝ)) ^ 2 ≤ 2 ^ 59 := by
  simp only [two_sq]
  exact ⟨(two_le (-187) 2 5 1.31951 (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans (by norm_num),
    (two_le (-112) 18 25 1.6472 (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans (by norm_num),
    (two_le (-89) 37 50 1.670176 (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans (by norm_num),
    (two_le (-230) 2 5 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans (by norm_num),
    (two_le 82 49 50 1.97247 (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans (by norm_num),
    (two_le 58 16 25 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans (by norm_num)⟩
theorem place_div (x : ℝ) : x / (2 * 4.25 ^ 2) = x * (8 / 289) := by norm_num [div_eq_mul_inv]
end Graupel.Proof.Flood
