import MoulinMajority.Witness.Bytes.RunTableMore
import MoulinMajority.Witness.Bytes.RunTablePad
open Moulin.Engine Moulin.Sampler
noncomputable section
namespace MoulinMajority.OnBytes.Witness
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinMajority

theorem tw_c_le (k : ℕ) (hk : 1 ≤ k) : c 13.2 155 16 k + 2 ^ 111 ≤ 2 ^ 127 := by
  have hS0 : 0 ≤ ∑ j ∈ Icc 1 155, r 13.2 j := sum_nonneg fun j _ => (Real.exp_pos _).le
  have hS1 : ∑ j ∈ Icc 1 155, r 13.2 j ≤ 155 := by
    calc ∑ j ∈ Icc 1 155, r 13.2 j ≤ ∑ _j ∈ Icc 1 155, (1 : ℝ) :=
          sum_le_sum fun j _ => Real.exp_le_one_iff.2 (by
            have : (0 : ℝ) ≤ (j : ℝ) ^ 2 := sq_nonneg _
            have : (0 : ℝ) < 2 * 13.2 ^ 2 := by norm_num
            exact div_nonpos_of_nonpos_of_nonneg (by linarith) this.le)
      _ = 155 := by simp
  have hZ : Moulin.Sampler.Z 13.2 155 = 1 + 2 * ∑ j ∈ Icc 1 155, r 13.2 j := rfl
  have hZpos : 0 < Moulin.Sampler.Z 13.2 155 := by rw [hZ]; linarith
  have sub : Icc k 155 ⊆ Icc 1 155 := Icc_subset_Icc_left hk
  have hreal : (c 13.2 155 16 k : ℝ) + 2 ^ 111 ≤ 2 ^ 127 := by
    rw [← le_sub_iff_add_le]
    unfold c
    push_cast
    calc ∑ j ∈ Icc k 155, (m 13.2 155 16 j : ℝ) ≤ ∑ j ∈ Icc 1 155, (m 13.2 155 16 j : ℝ) :=
          sum_le_sum_of_subset_of_nonneg sub fun _ _ _ => Nat.cast_nonneg _
      _ ≤ ∑ j ∈ Icc 1 155, (256 : ℝ) ^ 16 * r 13.2 j / Moulin.Sampler.Z 13.2 155 := by
          refine sum_le_sum fun j _ => Nat.floor_le ?_
          exact div_nonneg (mul_nonneg (by positivity) (Real.exp_pos _).le) hZpos.le
      _ = (256 : ℝ) ^ 16 * (∑ j ∈ Icc 1 155, r 13.2 j) / Moulin.Sampler.Z 13.2 155 := by
          rw [← sum_div, ← mul_sum]
      _ ≤ 2 ^ 127 - 2 ^ 111 := by
          rw [div_le_iff₀ hZpos, hZ]
          nlinarith
  exact_mod_cast hreal

def tbWide : Stream := fun i => if 14 ≤ i.val % 16 then 255 else 0
theorem tw_nth (n : ℕ) (hn : n < 2 ^ 25) : nth tbWide n = if 14 ≤ n % 16 then 255 else 0 := by
  simp only [nth, dif_pos hn, tbWide]

theorem tw_read16 (i : ℕ) (hi : i < 2 ^ 21) : tbWide.read (16 * i) 16 = List.replicate 14 0 ++ [255, 255] := by
  unfold Stream.read
  rw [List.map_congr_left (g := fun b => if 14 ≤ b then (255 : Fin 256) else 0) fun b hb => by
    have := List.mem_range.1 hb
    rw [tw_nth _ (by omega), show (16 * i + b) % 16 = b by omega]]
  decide

theorem tw_integer : integer (List.replicate 14 (0 : Fin 256) ++ [255, 255]) = 65535 * 2 ^ 112 := by
  decide +kernel

theorem tw_gauss (i : ℕ) (hi : i < 2 ^ 21) : gaussAt tbWide i = 0 := by
  unfold gaussAt
  dsimp only
  rw [tw_read16 i hi, tw_integer]
  have e : (Icc 1 155).filter (fun k => 65535 * 2 ^ 112 / 2 < c 13.2 155 16 k) = ∅ := by
    refine filter_eq_empty_iff.2 fun k hk => ?_
    have := tw_c_le k (mem_Icc.1 hk).1
    omega
  rw [e, card_empty]
  simp

theorem tw_wide : wideOf (fun _ => tbWide) = 0 := by
  funext n
  unfold wideOf
  split_ifs with hn
  · have h : ∀ x ∈ (weights 13 0).zipIdx, (x.1 : ℤ) * gaussAt (nth (fun _ : Fin 4 => tbWide) (n % 4))
        (n / 4 * (weights 13 0).length + x.2) = 0 := by
      intro x hx
      have hlen : (weights 13 0).length = 13 := by simp [weights]
      have hx2 : x.2 < 13 := by
        have := (List.mem_zipIdx hx).2.1
        omega
      have hnth : nth (fun _ : Fin 4 => tbWide) (n % 4) = tbWide := by
        unfold nth
        exact dif_pos (Nat.mod_lt n (show 0 < 4 by norm_num))
      rw [hnth, hlen, tw_gauss _ (by omega), mul_zero]
    simp only [drawGa]
    rw [List.sum_eq_zero fun y hy => by
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
      exact h x hx]
    rfl
  · rfl

theorem tw_integer_lt (l : Bytes) : integer l < 256 ^ l.length := by
  induction l with
  | nil => simp [integer]
  | cons a l ih =>
    simp only [integer, List.foldr_cons, List.length_cons, pow_succ] at ih ⊢
    have := a.2
    nlinarith
theorem tw_integer_zero (l : Bytes) : integer (l ++ [0]) = integer l := by
  simp [integer, List.foldr_append]

theorem tw_not_spent : ¬ Spent tbWide := by
  refine tb_not_spent_gen _ 0 0 (by norm_num) (by norm_num) (fun i hi h0 => ?_) (fun i hi h0 => ?_) (fun start hs => ?_)
  · rw [tb_log_q, show (22 + 1 + 7) / 8 = 3 from rfl, Nat.zero_add]
    unfold Stream.read
    simp only [List.range_succ, List.range_zero, List.nil_append, List.map_cons, List.map_nil,
      List.cons_append]
    rw [tw_nth _ (by omega), tw_nth _ (by omega), tw_nth _ (by omega)]
    simp only [integer, List.foldr_cons, List.foldr_nil]
    split_ifs <;> (try simp only [Fin.val_zero]) <;> norm_num [q] <;> omega
  · rw [tb_log_pm, show (43 + 1 + 7) / 8 = 6 from rfl, Nat.zero_add]
    have e : tbWide.read (6 * i) 6 = tbWide.read (6 * i) 5 ++ [0] := by
      unfold Stream.read
      rw [List.range_succ, List.map_append, List.map_cons, List.map_nil, tw_nth _ (by omega), if_neg (by omega)]
    rw [e, tw_integer_zero]
    have h5 : (tbWide.read (6 * i) 5).length = 5 := by simp [Stream.read]
    have := tw_integer_lt (tbWide.read (6 * i) 5)
    rw [h5] at this
    exact lt_of_le_of_lt (Nat.mod_le _ _) (this.trans (by norm_num [Moulin.P]))
  · refine ⟨(16 - start % 16) % 16, by omega, ?_⟩
    rw [tw_nth _ (by omega), if_neg (by omega)]
end MoulinMajority.OnBytes.Witness
