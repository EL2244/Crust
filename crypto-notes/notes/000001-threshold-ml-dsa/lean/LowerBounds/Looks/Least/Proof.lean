import LowerBounds.Looks.Least.Statement
import LowerBounds.Looks.Proof.Looks
import LowerBounds.Looks.Witness.Certificates
import LowerBounds.Looks.Witness.Met
/-! # The order of the least factors -/
noncomputable section
namespace LowerBounds.Looks.Least
open Finset Witness
open scoped BigOperators InnerProductSpace

variable {N T : ℕ}

/-- A sharing with no noise that keeps 1 has a mean variance of at least `𝓕`. -/
theorem factor_le {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (X : Sharing E N T) (h0 : ∀ S U, X.noise S U = 0)
    (h : X.Keeps 1) {S : Sets N T} {i : Fin N} (hi : i ∈ S.1) : factor S i ≤ X.mean := by
  let Y : Sharing E N T :=
    { X with
      view := fun U => X.view U ⊔ Submodule.span ℝ (Set.range fun S => X.miss S + X.noise S U)
      value_seen := fun S U i a b => Submodule.mem_sup_left (X.value_seen S U i a b)
      fresh_secrets := fun S U => by simp [h0] }
  have key := exact_of best_holds E N T Y S i hi fun S' U =>
    Submodule.mem_sup_right (Submodule.subset_span ⟨S', by simp only [h0, add_zero]; rfl⟩)
  have : Nonempty (Sets N (T - 1)) :=
    Fintype.card_pos_iff.1 (by rw [card_sets]; exact Nat.choose_pos ((Nat.sub_le _ _).trans (le_parties S)))
  have one : 1 ≤ 𝔼 U, Metric.infDist Y.key (Y.view U) := le_expect univ_nonempty fun U _ =>
    (Metric.le_infDist ⟨0, (Y.view U).zero_mem⟩).2 fun w hw => by rw [dist_eq_norm]; exact h U w hw
  exact (le_mul_of_one_le_right ((best_holds N T S S i i hi hi).2.1 ▸ sq_nonneg _) (one_le_pow₀ one)).trans key

theorem one_le_factor {S : Sets N T} {i : Fin N} (hi : i ∈ S.1) : 1 ≤ factor S i := by
  obtain ⟨X, h1, -, -, h2, h3, -⟩ := attained N T S i hi
  let U : Sets N (T - 1) := ⟨S.1.erase i, by rw [card_erase_of_mem hi, S.2]⟩
  have m : ∑ k ∈ S.1.erase i, X.value S k ∈ X.view U :=
    Submodule.sum_mem _ fun k hk => X.value_seen S U k (mem_of_mem_erase hk) hk
  have := Metric.infDist_le_dist_of_mem (x := X.key) m
  rw [h2, dist_eq_norm, sub_eq_zero.1 (h1 S), ← add_sum_erase _ _ hi, add_sub_cancel_right] at this
  exact h3 S i hi ▸ one_le_pow₀ this

theorem factor_all {S : Sets T T} {i : Fin T} (hi : i ∈ S.1) : factor S i ≤ 1 := by
  obtain ⟨X, h1, -, h2, h3⟩ := control_favoured T T (one_le hi) S
  refine (factor_le X h1 h2 hi).trans (expect_le ⟨(S, i), by simpa using hi⟩ fun p hp => ?_)
  have e : p.1 = S := Subtype.ext ((eq_univ_of_card _ (by rw [p.1.2, Fintype.card_fin])).trans
    (eq_univ_of_card _ (by rw [S.2, Fintype.card_fin])).symm)
  exact (e ▸ h3 p.2 (e ▸ (mem_filter.1 hp).2)).le

/-- A set of parties, among one party more. -/
def lift {k : ℕ} (J : Sets N k) : Sets (N + 1) k := ⟨J.1.map Fin.castSuccEmb, by rw [card_map, J.2]⟩

theorem factor_mono {S : Sets N T} {S' : Sets (N + 1) T} {i : Fin N} {i' : Fin (N + 1)} (hi : i ∈ S.1) (hi' : i' ∈ S'.1) :
    factor S i ≤ factor S' i' := by
  obtain ⟨X, h1, -, h2, -, h3, -⟩ := attained (N + 1) T S' i' hi'
  let Y : Sharing (Vec (N + 1) T) N T :=
    { key := X.key, view := fun U => X.view (lift U), value := fun S i => X.value (lift S) i.castSucc, noise := fun _ _ => 0
      value_seen := fun S U i a b => X.value_seen _ _ _ (mem_map_of_mem _ a) (mem_map_of_mem _ b)
      fresh_secrets := fun _ _ => by simp
      fresh_looks := fun _ _ _ _ => by simp }
  have miss : ∀ S, Y.miss S = 0 := fun S => (congrArg (X.key - ·) (sum_map S.1 Fin.castSuccEmb _).symm).trans (h1 (lift S))
  refine (factor_le Y (fun _ _ => rfl) (fun U w hw => h2 (lift U) w (Submodule.mem_sup_left ?_)) hi).trans
    (expect_le ⟨(S, i), by simpa using hi⟩ fun p hp => (h3 _ _ (mem_map_of_mem _ (mem_filter.1 hp).2)).le)
  refine sup_le (le_refl (Y.view U)) (Submodule.span_le.2 ?_) hw
  rintro _ ⟨S, rfl⟩
  simp [miss, Y]

/-- The plain weights give each level its whole share. -/
theorem plain {m t : ℕ} (h1 : 1 ≤ t) (h2 : t ≤ m) :
    (t : ℝ) * ∑ z ∈ Icc 1 m, (1 / (z * m.choose z : ℝ)) * (m - t).choose (z - 1) = 1 := by
  have step : ∀ d ∈ range m, (t : ℝ) * (1 / ((d + 1 : ℕ) * m.choose (d + 1) : ℝ) * (m - t).choose d) =
      (m - t).choose d / m.choose d - (m - t).choose (d + 1) / m.choose (d + 1) := fun d hd => by
    have hd := mem_range.1 hd
    have a : (m.choose (d + 1) : ℝ) * (d + 1) = m.choose d * (m - d) := by
      rw [← Nat.cast_sub hd.le]; exact_mod_cast Nat.choose_succ_right_eq m d
    have b : ((m - t).choose (d + 1) : ℝ) * (d + 1) = (m - t).choose d * (m - t - d) := by
      by_cases c : d ≤ m - t
      · rw [← Nat.cast_sub h2, ← Nat.cast_sub c]; exact_mod_cast Nat.choose_succ_right_eq (m - t) d
      · simp [Nat.choose_eq_zero_of_lt (not_le.1 c), Nat.choose_eq_zero_of_lt ((not_le.1 c).trans (Nat.lt_succ_self d))]
    have p : (m.choose d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.choose_pos hd.le).ne'
    have q : (m.choose (d + 1) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.choose_pos hd).ne'
    push_cast
    field_simp
    linear_combination (m.choose d : ℝ) * b - ((m - t).choose d : ℝ) * a
  rw [← Ico_add_one_right_eq_Icc, sum_Ico_eq_sum_range, mul_sum]
  simp only [Nat.add_sub_cancel, add_comm 1]
  rw [sum_congr rfl step, sum_range_sub', Nat.choose_eq_zero_of_lt (show m - t < m by omega)]
  simp

theorem roots (m : ℕ) : ∑ z ∈ Icc 1 m, 1 / √(z : ℝ) ≤ 2 * √(m : ℝ) - if m = 0 then 0 else 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_Icc_succ_top (by omega)]
    rcases Nat.eq_zero_or_pos m with rfl | h
    · norm_num
    rw [if_neg h.ne'] at ih
    have p : 0 < √((m + 1 : ℕ) : ℝ) := by positivity
    have : 1 / √((m + 1 : ℕ) : ℝ) ≤ 2 * √((m + 1 : ℕ) : ℝ) - 2 * √(m : ℝ) := by
      have a := Real.mul_self_sqrt (Nat.cast_nonneg (α := ℝ) m)
      have b := Real.mul_self_sqrt (Nat.cast_nonneg (α := ℝ) (m + 1))
      rw [div_le_iff₀ p]
      push_cast at *
      nlinarith [sq_nonneg (√((m : ℝ) + 1) - √(m : ℝ))]
    rw [if_neg (Nat.succ_ne_zero m)]
    linarith

theorem factor_lt {S : Sets N T} {i : Fin N} (hi : i ∈ S.1) : factor S i < 4 := by
  have hT := one_le hi
  have hN := le_parties S
  obtain ⟨m, hm⟩ : ∃ m, m = N - T + 1 := ⟨_, rfl⟩
  have m1 : 1 ≤ m := by omega
  set R := ∑ z ∈ Icc 1 m, 1 / √(z : ℝ) with hR
  have R0 : 0 < R := sum_pos (fun z hz => by have := (mem_Icc.1 hz).1; positivity) ⟨1, mem_Icc.2 ⟨le_rfl, m1⟩⟩
  let K : Numbers := ⟨m, fun z => m.choose z * R * √z, fun z j => if j = 1 then 1 / (z * m.choose z) else 0⟩
  have one : ∀ z ∈ Icc 1 m, 1 ∈ places m z := fun z hz => by
    unfold places
    split_ifs
    exacts [mem_Icc.2 ⟨le_rfl, (mem_Icc.1 hz).1⟩, mem_singleton_self 1]
  have gap : ∀ t ∈ levels N T, K.gap N T m t = 0 := fun t ht => by
    have := mem_Icc.1 ht
    rw [Numbers.gap, sub_eq_zero, ← plain this.1 (show t ≤ m by omega)]
    refine congrArg _ (sum_congr rfl fun z hz => ?_)
    rw [sum_eq_single_of_mem 1 (one z hz) fun j _ ne => by simp [K, ne]]
    simp [K, inner, κ, (mem_Icc.1 hz).2, ← hm]
  have cost : ∀ z ∈ Icc 1 m, (0 : ℝ) < z ∧ (0 : ℝ) < m.choose z := fun z hz =>
    ⟨Nat.cast_pos.2 (mem_Icc.1 hz).1, Nat.cast_pos.2 (Nat.choose_pos (mem_Icc.1 hz).2)⟩
  obtain ⟨X, n, h1, h2, h3, h4⟩ := exists_sharing (K := K) (Λ := fun _ => 0) (v := fun _ => 0) m1 hT hN m1
    ⟨hm.le, fun z hz => mul_pos (mul_pos (cost z hz).2 R0) (Real.sqrt_pos.2 (cost z hz).1), by
      simp only [zero_mul, sum_const_zero, add_zero, ← hm]
      refine le_of_eq ((sum_congr rfl (g := fun z : ℕ => 1 / √(z : ℝ) / R) fun z hz => ?_).trans (by rw [← sum_div, div_self R0.ne']))
      have := (cost z hz).2.ne'
      simp only [K, ω, if_pos (mem_Icc.1 hz).2]
      field_simp
      simp⟩ fun t ht => ⟨le_rfl, .inl (gap t ht)⟩
  refine (factor_le X (fun S U => norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (h3 S U))) h4 hi).trans_lt
    ((expect_le ⟨(S, i), by simpa using hi⟩ (a := R ^ 2 / m) fun p hp => ?_).trans_lt ?_)
  · rw [h2, norm_rest m1 h1 (mem_filter.1 hp).2, one_pow, one_mul, sq, hR, sum_mul, sum_div, ← hR]
    refine le_of_eq (sum_congr rfl fun z hz => ?_)
    obtain ⟨a, b⟩ := cost z hz
    have c : ((N - T).choose (z - 1) : ℝ) * m = m.choose z * z := by
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' (mem_Icc.1 hz).1
      rw [hm, mul_comm]
      exact_mod_cast Nat.add_one_mul_choose_eq (N - T) d
    have s := Real.mul_self_sqrt a.le
    have s0 := (Real.sqrt_pos.2 a).ne'
    rw [sum_eq_single_of_mem 1 (one z hz) fun j _ ne => by simp [K, ne]]
    simp only [K, many, κ, if_pos (mem_Icc.1 hz).2, if_true, Nat.sub_self, Nat.choose_zero_right, one_mul]
    have m0 : (m : ℝ) ≠ 0 := by positivity
    field_simp
    linear_combination (√(z : ℝ)) ^ 2 * c + m.choose z * z * s
  · have := roots m
    rw [if_neg (by omega), ← hR] at this
    have s := Real.mul_self_sqrt (Nat.cast_nonneg (α := ℝ) m)
    rw [div_lt_iff₀ (by positivity)]
    nlinarith [Real.sqrt_nonneg (m : ℝ)]

end LowerBounds.Looks.Least
