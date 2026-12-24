import Cost.Statement.NilasNumbers
import Cost.Main
import Nilas.Proof.AtRows
/-! # The counted bound for Nilas, in numbers -/
set_option exponentiation.threshold 1100
noncomputable section
namespace Cost
open Classical Common _root_.Nilas Finset

theorem nilasInNumbers : Nilas.InNumbers := fun r hr T hT L hL n hn U hU => by
  obtain ⟨F, h1, h2, h3, h⟩ := nilas r hr T hT L hL n hn U (hU.trans_lt (by norm_num))
  refine ⟨F, h1, h2, h3, fun g qS c m w o q A hA hq hN => ⟨(h g qS c m w o A hA).1, ?_⟩⟩
  refine ((h g qS c m w o A hA).2 _ ((Hop.rulesMeet _ _ _ _ _).1 A q hq)).trans ?_
  have hm : m ≤ own (rowParams r T) n qS m (2 * L + 4) := by unfold own; nlinarith [Nat.zero_le ((rowParams r T).T * (12 + (2 * L + 4))), Nat.zero_le (m * L)]
  have c1 : (r.cap : ℝ) ≤ 4640 := Rows.cap_row hr T
  have eH : handles (rowParams r T) U = U * (r.cap + 1) := rfl
  simp only [Rules.counted, Rules.under, Gains.counted, add_zero, show max 1 2 = 2 from rfl, eH]
  generalize own (rowParams r T) n qS m (2 * L + 4) = k at *
  have c0 : (0 : ℝ) ≤ r.cap := Nat.cast_nonneg _
  have c2 : (q + k : ℝ) ≤ 2 ^ 128 := by exact_mod_cast hN
  have c3 : (m : ℝ) ≤ k := by exact_mod_cast hm
  have c4 : (U : ℝ) ≤ 2 ^ 40 := by exact_mod_cast hU
  have q0 : (0 : ℝ) ≤ q := Nat.cast_nonneg _
  have k0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have u0 : (0 : ℝ) ≤ U := Nat.cast_nonneg _
  have c5 : (U * (r.cap + 1) : ℝ) ≤ 2 ^ 40 * 4641 := by gcongr; linarith
  have h0 : (0 : ℝ) ≤ U * (r.cap + 1) := by positivity
  generalize (U * (r.cap + 1) : ℝ) = H at *
  have s0 : 0 ≤ ∑ u ∈ range U, max 0 (Nilas.lattice F g A u) := sum_nonneg fun _ _ => le_max_left ..
  have e0 : ((2 : ℕ) * q + ((4 * r.cap + 8 * m + 4 + 1 * k : ℕ) : ℝ)) * (r.cap * (16 / 2 ^ 1000)) ≤ 1 / 2 ^ 800 :=
    calc _ ≤ (2 ^ 133 : ℝ) * (4640 * (16 / 2 ^ 1000)) := by gcongr; push_cast; linarith
      _ ≤ _ := by norm_num
  have s := Rows.sum_le (U := U) (fun u => max 0 (Nilas.lattice F g A u)) 1.004 (1 / 2 ^ 800 + 1.004 * (1 / 2 ^ 199))
    (f := fun u => ((2 : ℕ) * q + ((4 * r.cap + 8 * m + 4 + 1 * k : ℕ) : ℝ)) * (r.cap * (16 / 2 ^ 1000)) + 1.004 * (Nilas.lattice F g A u + 1 / 2 ^ 199))
    fun u => by have := le_max_right 0 (Nilas.lattice F g A u); linarith
  have sq (N : ℝ) (a : 0 ≤ N) (b : N ≤ 2 ^ 128) : N * (N - 1) ≤ 2 ^ 256 := by nlinarith
  have e1 := sq (q + k) (by positivity) c2
  have e2 : (q + k) * (H / 2 ^ 384) ≤ 2 ^ 128 * (2 ^ 40 * 4641 / 2 ^ 384) := by gcongr
  have e3 : k * H / 2 ^ 512 ≤ 2 ^ 128 * (2 ^ 40 * 4641) / 2 ^ 512 := by gcongr; linarith
  have e4 : H ^ 2 / 2 ^ 385 ≤ (2 ^ 40 * 4641) ^ 2 / 2 ^ 385 := by gcongr
  have root (x y : ℝ) (a : x ≤ y) (b : 0 ≤ y) : √x ^ 2 ≤ y := (Real.sq_sqrt' ..).trans_le (max_le a b)
  simp only [Nat.cast_one, one_mul] at *
  refine (add_le_add le_rfl (root _ (1.004 * ∑ u ∈ range U, max 0 (Nilas.lattice F g A u) + 1.1 / 2 ^ 159) ?_ (by positivity))).trans ?_
  · linarith
  · linarith
end Cost
