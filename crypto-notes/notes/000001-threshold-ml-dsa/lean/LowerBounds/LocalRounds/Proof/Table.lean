import LowerBounds.LocalRounds.Proof.Bytes
/-! # The figures of the table -/
noncomputable section
namespace LowerBounds.LocalRounds
open Common Finset
open scoped Classical ENNReal NNReal

theorem sends_of {n H k kB : ℕ} {M s : ℝ} (l Mn sn pn a b : ℕ) (hn : n = 2 ^ l) (hM : M = Mn / 10000) (hs : s = sn / 100)
    (h : 0 < Mn ∧ 0 < b ∧ sn ≤ 100 ∧ pn ≤ 10 ^ 7 ∧ 320 + l < 8 * H ∧ (2 * 2 ^ l + 1) * 10 ^ 9 ≤ 2 ^ 64 ∧
      10010 ^ k * 10 ^ 7 ≤ pn * Mn ^ k ∧ (8000 * kB + 64) * b ≤ a * (8 * H - (320 + l)) ∧
      ((100 - sn) * 10 ^ 9 + 100) ^ b * (10 ^ 7) ^ a < (10 ^ 7 - pn) ^ a * (10 ^ 11) ^ b) : Sends n H k M s kB := by
  obtain ⟨h0, hb, hsn, hpn, hl, h1, h2, h3, h4⟩ := h
  intro D hD hc
  by_contra hlt
  rw [not_le] at hlt
  have hfin : D.bits ≠ ⊤ := ne_top_of_lt hlt
  have hbits : D.bits.toReal ≤ 8000 * kB :=
    ENNReal.toReal_le_of_le_ofReal (by positivity) (by
      rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_natCast]; simpa using hlt.le)
  have hMn : (0 : ℝ) < Mn := by exact_mod_cast h0
  have hnet : net (8 * H) n = ((8 * H - (320 + l) : ℕ) : ℝ) := by
    rw [net, hn, Nat.cast_sub hl.le]; push_cast
    rw [Real.logb_pow, Real.logb_self_eq_one one_lt_two]; ring
  have hpos : 0 < net (8 * H) n := by rw [hnet]; exact_mod_cast Nat.sub_pos_of_lt hl
  have hπ : (1.001 / M) ^ k ≤ (pn : ℝ) / 10 ^ 7 := by
    have : (10010 : ℝ) ^ k * 10 ^ 7 ≤ pn * Mn ^ k := by exact_mod_cast h2
    rw [show 1.001 / M = 10010 / Mn by rw [hM]; field_simp; norm_num, div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
    exact this
  have hp1 : (pn : ℝ) / 10 ^ 7 ≤ 1 := by rw [div_le_one (by positivity)]; exact_mod_cast hpn
  have hπ0 : 0 ≤ (1.001 / M) ^ k := by rw [hM]; positivity
  have key := bytes_holds n D _ _ _ hD ⟨hπ0, hπ.trans hp1⟩ hpos hfin
  have hx : (D.bits.toReal + 64) / net (8 * H) n ≤ a * (b : ℝ)⁻¹ := by
    have : ((8000 * kB + 64) * b : ℝ) ≤ a * ((8 * H - (320 + l) : ℕ) : ℝ) := by exact_mod_cast h3
    have hb' : (0 : ℝ) < b := by exact_mod_cast hb
    rw [← div_eq_mul_inv, div_le_div_iff₀ hpos hb', hnet]; nlinarith
  have hy : 1 - s + 1 / 10 ^ 9 < (1 - (pn : ℝ) / 10 ^ 7) ^ (a * (b : ℝ)⁻¹) := by
    have e1 : 1 - s + 1 / 10 ^ 9 = (((100 - sn) * 10 ^ 9 + 100 : ℕ) : ℝ) / 10 ^ 11 := by
      rw [hs]; push_cast [Nat.cast_sub hsn]; ring
    have e2 : 1 - (pn : ℝ) / 10 ^ 7 = ((10 ^ 7 - pn : ℕ) : ℝ) / 10 ^ 7 := by rw [Nat.cast_sub hpn]; push_cast; ring
    rw [Real.rpow_mul (by linarith), Real.rpow_natCast, Real.lt_rpow_inv_iff_of_pos (by rw [e1]; positivity)
      (by rw [e2]; positivity) (by exact_mod_cast hb), Real.rpow_natCast, e1, e2, div_pow, div_pow,
      div_lt_div_iff₀ (by positivity) (by positivity)]
    exact_mod_cast h4
  have hz : (1 - (pn : ℝ) / 10 ^ 7) ^ (a * (b : ℝ)⁻¹) ≤ (1 - (1.001 / M) ^ k) ^ ((D.bits.toReal + 64) / net (8 * H) n) :=
    (Real.rpow_le_rpow (by linarith) (by linarith) (by positivity)).trans
      (Real.rpow_le_rpow_of_exponent_ge' (by linarith) (by linarith) (by positivity) hx)
  have he : (n : ℝ) * (1 / 2 ^ 64) + (n + 1) / 2 ^ 64 ≤ 1 / 10 ^ 9 := by
    have : ((2 * 2 ^ l + 1) * 10 ^ 9 : ℝ) ≤ 2 ^ 64 := by exact_mod_cast h1
    rw [hn, mul_one_div, ← add_div, div_le_div_iff₀ (by positivity) (by positivity)]; push_cast; linarith
  unfold bound at key; linarith

theorem table_holds : ClaimTable := by
  refine ⟨?_, sends_of 12 12944 93 211585 373 3 (by norm_num) (by norm_num) (by norm_num) (by decide +kernel),
    sends_of 13 14840 93 18366 1371 1 (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)⟩
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  exact ⟨⟨sends_of 12 12944 50 163625 42 1 (by norm_num) (by norm_num) (by norm_num) (by decide +kernel),
      sends_of 12 12944 93 163625 967 6 (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)⟩,
    ⟨sends_of 12 12051 50 426567 47 3 (by norm_num) (by norm_num) (by norm_num) (by decide +kernel),
      sends_of 12 12051 93 426567 61 1 (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)⟩,
    ⟨sends_of 12 11674 50 627855 21 2 (by norm_num) (by norm_num) (by norm_num) (by decide +kernel),
      sends_of 12 11674 93 627855 41 1 (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)⟩,
    ⟨sends_of 12 11364 50 790783 25 3 (by norm_num) (by norm_num) (by norm_num) (by decide +kernel),
      sends_of 12 11364 93 790783 129 4 (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)⟩,
    ⟨sends_of 12 11061 50 910652 29 4 (by norm_num) (by norm_num) (by norm_num) (by decide +kernel),
      sends_of 12 11061 93 910652 83 3 (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)⟩,
    ⟨sends_of 12 12370 50 338089 20 1 (by norm_num) (by norm_num) (by norm_num) (by decide +kernel),
      sends_of 12 12370 93 338089 77 1 (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)⟩⟩

end LowerBounds.LocalRounds
