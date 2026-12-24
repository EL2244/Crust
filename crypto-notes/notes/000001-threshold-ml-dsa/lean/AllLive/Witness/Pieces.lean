import AllLive.Witness.Won
/-! # A draw of a piece passes with a positive chance -/
noncomputable section
namespace AllLive.Witness
open Classical Common Function
open Finset hiding image

theorem pi_pos {r : Row} (N : 0 < r.N) (h : ∀ i, ∃ x ∈ (r.pieceLaw i).support, r.Passes x) : 0 < r.π := by
  have : Nonempty r.Party := ⟨⟨0, N⟩⟩
  obtain ⟨i, e⟩ := exists_eq_ciInf_of_finite (f := fun i => ((r.pieceLaw i).toOuterMeasure {x | r.Passes x}).toReal)
  unfold Row.π; rw [← e]
  refine ENNReal.toReal_pos (fun z => ?_) (ne_top_of_le_ne_top ENNReal.one_ne_top ?_)
  · obtain ⟨x, hx, p⟩ := h i
    exact Set.disjoint_left.1 ((PMF.toOuterMeasure_apply_eq_zero_iff ..).1 z) hx p
  · rw [PMF.toOuterMeasure_apply]
    exact (ENNReal.tsum_le_tsum fun x => Set.indicator_le_self _ _ x).trans_eq (PMF.tsum_coe _)
theorem narrow_mem {r : Row} (k : r.kind = .narrow) (i : r.Party) (b) : r.narrow b ∈ (r.pieceLaw i).support := by
  unfold Row.pieceLaw; rw [k]
  exact (PMF.mem_support_map_iff ..).2 ⟨b, PMF.mem_support_uniformOfFintype _, rfl⟩
theorem stock_mem {r : Row} (k : r.kind = .stock) (i : r.Party) : 0 ∈ (r.pieceLaw i).support := by
  unfold Row.pieceLaw; rw [k]
  exact (PMF.mem_support_map_iff ..).2 ⟨0, zero_mem_key, window_zero i⟩
theorem narrow_const (r : Row) (b : Fin 256) (v : ℤ) (h : r.dense ≤ 127 ∧
    (∑ e : Fin r.weights.length, if b.val.testBit e then (r.weights[e] : ℤ) else -r.weights[e]) / 2 = v) :
    r.narrow (fun _ => b, fun _ => 127) = (fun _ => v, 0) :=
  Prod.ext (funext fun _ => h.2) (funext fun _ => if_neg (not_lt.2 h.1))
theorem ones_le (d : Fin 256) : |Rime.times (fun _ => 1) (Rime.conj fun _ => 1) d| ≤ 256 := by
  refine (abs_sum_le_sum_abs ..).trans ((sum_le_card_nsmul _ _ 1 fun e _ => ?_).trans (by simp))
  unfold Rime.conj; split_ifs <;> simp
/-- The piece with ones in its first part passes at the narrow row for 5 of 9. -/
theorem passes_ones : narrow5of9.Passes (fun _ => 1, 0) := by
  have t (d) : Rime.times (fun _ => 0) (Rime.conj fun _ => 0) d = 0 := by simp [Rime.times]
  have p (l : Fin 6) : part (0 : Vec 6 ℤ) l = fun _ => 0 := rfl
  have p' (l : Fin 5) : part (fun _ => 1 : Vec 5 ℤ) l = fun _ => 1 := rfl
  have a0 := abs_le.1 (ones_le 0)
  have s : ∑ d : Fin 256 with 1 ≤ d.val ∧ d.val ≤ 127, (5 * Rime.times (fun _ => 1) (Rime.conj fun _ => 1) d) ^ 2 ≤ 256 * 1280 ^ 2 := by
    refine (sum_le_card_nsmul _ _ (1280 ^ 2) fun d _ => ?_).trans ?_
    · have := abs_le.1 (ones_le d); nlinarith
    · rw [nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Int.ofNat_le.2 ((card_le_univ _).trans_eq (Fintype.card_fin 256))) (by norm_num)
  unfold Row.Passes
  simp only [p, p', t, sum_const_zero, mul_zero, add_zero, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
  generalize Rime.times (fun _ => 1) (Rime.conj fun _ => 1) 0 = a at a0
  refine ⟨?_, (mul_le_mul_of_nonneg_left s (by norm_num)).trans ?_, ?_⟩
  · simp only [narrow5of9, V₀]; push_cast; omega
  · simp only [narrow5of9, V₀]; push_cast; nlinarith
  · exact ⟨Finset.sup_le fun _ _ => (by decide : 1 ≤ 4), Finset.sup_le fun _ _ => Nat.zero_le _⟩
theorem piecesPass : PiecesPass := by
  intro r hr
  have ok := (rowsFit r hr).1
  refine pi_pos (ok.size.2.trans_le' (Nat.zero_le _)) fun i => ?_
  have z (b : Fin 256) (k : r.kind = .narrow) (e : r.narrow (fun _ => b, fun _ => 127) = 0) : ∃ x ∈ (r.pieceLaw i).support, r.Passes x :=
    ⟨0, e ▸ narrow_mem k i _, passes_zero ok⟩
  have y (k : r.kind = .stock) : ∃ x ∈ (r.pieceLaw i).support, r.Passes x := ⟨0, stock_mem k i, passes_zero ok⟩
  simp only [rows, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨_, narrow_const narrow5of9 4 1 (by decide +kernel) ▸ narrow_mem rfl i _, passes_ones⟩
  · exact z 17 rfl (narrow_const _ _ 0 (by decide +kernel))
  · exact z 5 rfl (narrow_const _ _ 0 (by decide +kernel))
  · exact z 5 rfl (narrow_const _ _ 0 (by decide +kernel))
  · exact z 8 rfl (narrow_const _ _ 0 (by decide +kernel))
  all_goals exact y rfl
end AllLive.Witness
