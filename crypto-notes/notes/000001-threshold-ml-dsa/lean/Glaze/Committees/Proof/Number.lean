import Glaze.Committees.Statement.Test
import Ogive.Proof.Integers.Kit
import Ogive.Proof.Attempt.Weights
/-! # The masses of the ideal number and of the circuit's number -/
noncomputable section
namespace Glaze.Committees
open Finset Real Ogive.Ints.Kit
open Common hiding P
open Ogive hiding pick
open scoped ENNReal

/-- The chance that a chain of L bits has t leading ones. -/
def link (L t : ℕ) : ℝ := if t < L then (1 / 2) ^ (t + 1) else if t = L then (1 / 2) ^ L else 0
theorem link_nonneg (L t : ℕ) : 0 ≤ link L t := by unfold link; split_ifs <;> positivity
theorem mean_link (L t : ℕ) : mean (unif (Fin L → Bool)) (fun b => ind (ones b = t)) = .ofReal (link L t) := by
  rw [mean_ones L fun s => ind (s = t), link, half]
  simp only [← ENNReal.ofReal_pow (show (0 : ℝ) ≤ 1 / 2 by norm_num)]
  rcases lt_trichotomy t L with c | c | c
  · rw [if_pos c, ind_neg c.ne', zero_mul, add_zero, sum_eq_single t (fun s _ e => by rw [ind_neg e, zero_mul]) fun e => absurd (mem_range.2 c) e,
      ind_pos rfl, one_mul]
  · subst c
    rw [if_neg (lt_irrefl _), if_pos rfl, ind_pos rfl, one_mul, sum_eq_zero fun s hs => by rw [ind_neg (mem_range.1 hs).ne, zero_mul], zero_add]
  · rw [if_neg c.not_gt, if_neg c.ne', ind_neg c.ne, zero_mul, add_zero, sum_eq_zero fun s hs => by
      rw [ind_neg ((mem_range.1 hs).trans c).ne, zero_mul], ENNReal.ofReal_zero]
theorem chain {G L low : ℕ} (h : low < G) (k : ℕ) :
    mean (unif (Fin L → Bool)) (fun b => ind (G * ones b + low = k)) = ind (low = k % G) * .ofReal (link L (k / G)) := by
  rw [← mean_link, ← mean_mul]
  refine mean_congr _ fun b _ => ?_
  have u := Nat.div_mod_unique (a := k) (d := ones b) (c := low) (Nat.zero_lt_of_lt h)
  rw [← ind_and]
  exact ind_congr ⟨fun e => ⟨(u.2 ⟨by omega, h⟩).2.symm, (u.2 ⟨by omega, h⟩).1.symm⟩, fun e => by have := (u.1 ⟨e.2.symm, e.1.symm⟩).1; omega⟩
variable (ρ : Row) (τ : Test)
theorem ϱ_eq : ρ.ϱ = ratio ρ.g := by rw [Row.ϱ, Row.u₁, ratio, Real.rpow_def_of_pos two_pos]; congr 1; ring
theorem ϱ_half : ρ.ϱ ^ 2 ^ ρ.g = 1 / 2 := by rw [ϱ_eq, ratio_half]
theorem lowLaw_apply (i : Fin (2 ^ ρ.g)) : lowLaw ρ i = .ofReal (2 * ((1 - ρ.ϱ) * ρ.ϱ ^ i.val)) := by
  have r0 := ρ.ϱ_pos; have r1 := sub_pos.2 ρ.ϱ_lt_one
  have s : ∑' i : Fin (2 ^ ρ.g), ENNReal.ofReal (ρ.ϱ ^ i.val) = .ofReal (2 * (1 - ρ.ϱ))⁻¹ := by
    rw [tsum_fintype, ← ENNReal.ofReal_sum_of_nonneg fun _ _ => by positivity, ← sum_range fun i => ρ.ϱ ^ i, geom_sum_eq ρ.ϱ_lt_one.ne, ϱ_half]
    congr 1; have := ρ.ϱ_lt_one.ne; field_simp; ring
  rw [lowLaw, dif_pos ⟨by rw [s]; exact (ENNReal.ofReal_pos.2 (by positivity)).ne', by rw [s]; exact ENNReal.ofReal_ne_top⟩, PMF.normalize_apply, s,
    ← ENNReal.ofReal_inv_of_pos (by positivity), inv_inv, ← ENNReal.ofReal_mul (by positivity)]
  congr 1; ring
theorem ideal_link (k : ℕ) : ideal ρ τ k = .ofReal (2 * ((1 - ρ.ϱ) * ρ.ϱ ^ (k % 2 ^ ρ.g))) * .ofReal (link τ.chain (k / 2 ^ ρ.g)) := by
  have hG : 0 < 2 ^ ρ.g := by positivity
  rw [← mean_ind_eq, ideal]
  simp only [mean_bind', mean_pure', chain (Fin.is_lt _), mean_mul_const]
  rw [← lowLaw_apply ρ ⟨k % 2 ^ ρ.g, Nat.mod_lt _ hG⟩, ← mean_ind_eq]
  exact congrArg (· * _) (mean_congr _ fun i _ => ind_congr (by rw [Fin.ext_iff]))
theorem masses : Masses := fun ρ τ k => by
  have hG : 0 < 2 ^ ρ.g := by positivity
  have r0 := ρ.ϱ_pos; have r1 := sub_pos.2 ρ.ϱ_lt_one
  rw [ideal_link, ← ENNReal.ofReal_mul (by positivity), link]
  have e : ρ.ϱ ^ k = ρ.ϱ ^ (k % 2 ^ ρ.g) * (1 / 2) ^ (k / 2 ^ ρ.g) := by
    conv_lhs => rw [← Nat.mod_add_div k (2 ^ ρ.g), pow_add, pow_mul, ϱ_half]
  have a : k / 2 ^ ρ.g < τ.chain ↔ k < 2 ^ ρ.g * τ.chain := by rw [Nat.div_lt_iff_lt_mul hG, mul_comm]
  have b : k / 2 ^ ρ.g < τ.chain + 1 ↔ k < 2 ^ ρ.g * (τ.chain + 1) := by rw [Nat.div_lt_iff_lt_mul hG, mul_comm]
  simp only [← a, ← b, e]
  congr 1
  split_ifs with c d f f
  · ring
  · rw [d]; ring
  · omega
  · omega
  · ring

/-! ## The alias table at g = 5 -/
def root5 : ℕ := 1270259160956978426042664240876631
def low5 : List ℕ := [1657906393809824054834850, 1622380878538862174937643, 1587616601803428926935483, 1553597251831448553228841,
  1520306866378484575138745, 1487729825238083239805310, 1455850842912604862690593, 1424654961441104141023072,
  1394127543380894202585215, 1364254264939501264305090, 1335021109253787340002530, 1306414359813087489469898,
  1278420594023275674237268, 1251026676908739410587927, 1224219754949308118679138, 1197987250049243388347011,
  1172316853635461347044180, 1147196520882217952449507, 1122614465059547370051744, 1098559152002801662285865,
  1075019294700696837837022, 1051983847999325914184249, 1029442003419654059424321, 1007383184086064126426813,
  985797039763572998408330, 964673442001390154525960, 944002479380539761001905, 923774452863316421015276,
  903979871242392498043618, 884609446687441684925406, 865654090387189246584773, 847104908284844139580049]
def thr5 : List ℕ := [0x0, 0xfe11a5c6ddf31a7f05fd, 0xedc1e1e5b6609f00af58, 0xf77e7f5e359810d65656, 0xe23ac5094e975ef11f25,
  0xd8644ad7d53f5fcc25bb, 0xd9bc622c894643b9ad51, 0xe605b442b44764dffd4e, 0xfd043acffa91c7f8fa10, 0xd5cc6c969df0216f1991,
  0xfd98d99a2d20f481360a, 0xe2e535edd7caa428e128, 0xce4058a78db772d8335e, 0xbf8906ebe825d127ba0a, 0xb69ebc284f0e6b32c8f3,
  0xfdaf04da474e99308283, 0xf83f6c89cc8fbd346b54, 0xf2eda5e402b6b24f93e3, 0xedb90d56094ef37d58a0, 0xe8a102ce4ab5838dd829,
  0xe3a4e9a941f4346050de, 0xdec4289eaa159abeba39, 0xd9fe29af14af1d3f7a41, 0xd5525a11e56af256febd, 0xd0c02a23b0680386088a,
  0xcc470d54f9518ac7ad08, 0xc7e67a19511bdd7885b1, 0xc39de9d6d05f364c76ec, 0xbf6cd8d5ec546fe77ae2, 0xbb52c631a48284a60bde,
  0xb74f33c807364f61e7c5, 0xb361a62b0ae875cf8a91]
def alias5 : List ℕ := [0, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 0, 0, 0, 0, 0, 0, 1, 1, 2, 2, 3, 4, 5, 6, 7, 9, 14]
theorem root_five : Root 5 root5 := by decide +kernel
theorem low_five : lowMasses 5 = low5 := (root_five.low (by decide +kernel)).trans (by decide +kernel)
theorem table_five : (Alias.of (lowMasses 5)).thr = thr5 ∧ (Alias.of (lowMasses 5)).alias = alias5 := by rw [low_five]; decide +kernel
theorem counts : ∀ i < 2 ^ 5, alias5.getD i 0 < 2 ^ 5 ∧ ∑ idx ∈ range (2 ^ 5), tally (fun j => pick thr5 alias5 idx j == i) 80 0 = low5.getD i 0 ∧
    100 * 2 ^ 77 * low5.getD i 0 * P ^ (i + 1) ≤ (100 * 2 ^ 77 + 160) * below 5 root5 i ∧ 0 < low5.getD i 0 := by decide +kernel
theorem first_large : (100 * 2 ^ 77 + 152) * above 5 root5 0 < 100 * 2 ^ 77 * low5.getD 0 0 * P ^ (0 + 1) := by decide +kernel
theorem pick_lt (idx : Fin (2 ^ 5)) (j : ℕ) : pick thr5 alias5 idx j < 2 ^ 5 := by
  unfold pick; split
  exacts [idx.2, (counts idx idx.2).1]
theorem pick_mass {i : ℕ} (hi : i < 2 ^ 5) :
    mean (unif (Fin (2 ^ 5))) (fun idx => mean (unif (Fin 80 → Bool)) fun b => ind (pick thr5 alias5 idx (ones b) = i)) =
      .ofReal (low5.getD i 0 / 2 ^ (80 + 5)) := by
  have e (idx : ℕ) := mean_tally (fun j => pick thr5 alias5 idx j == i) 80 0
  simp only [beq_iff_eq, add_zero] at e
  simp only [e]
  rw [mean_unif, ← sum_mul, ← Nat.cast_sum, ← sum_range fun idx => tally (fun j => pick thr5 alias5 idx j == i) 80 0, (counts i hi).2.1,
    Fintype.card_fin, half, ← ENNReal.ofReal_pow (by norm_num), ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← ENNReal.ofReal_div_of_pos (by positivity)]
  congr 1; push_cast; field_simp; ring
theorem number_link (g5 : ρ.g = 5) (k : ℕ) :
    numberLaw ρ τ k = .ofReal (low5.getD (k % 2 ^ 5) 0 / 2 ^ (80 + 5)) * .ofReal (link τ.chain (k / 2 ^ 5)) := by
  obtain ⟨_, _, _, _, _, g, _⟩ := ρ
  subst g5
  rw [← mean_ind_eq, numberLaw, mean_map', mean_unif_prod, ← pick_mass (Nat.mod_lt _ (by norm_num)), ← mean_mul_const]
  refine mean_congr _ fun idx _ => ?_
  rw [mean_unif_prod, ← mean_mul_const]
  refine mean_congr _ fun coin _ => ?_
  rw [← chain (pick_lt idx (ones coin))]
  simp only [number, table_five.1, table_five.2]; rfl
theorem low_le {i : ℕ} (hi : i < 2 ^ 5) : (low5.getD i 0 : ℝ) / 2 ^ (80 + 5) ≤ (1 + 2 ^ (-76.3 : ℝ)) * (2 * ((1 - ratio 5) * ratio 5 ^ i)) := by
  have p : (0 : ℝ) < P ^ (i + 1) := pow_pos P_pos _
  have hn' : (100 * 2 ^ 77 * low5.getD i 0 * P ^ (i + 1) : ℝ) ≤ (100 * 2 ^ 77 + 160) * below 5 root5 i := by exact_mod_cast (counts i hi).2.2.1
  have ε : (1.6 : ℝ) / 2 ^ 77 ≤ 2 ^ (-76.3 : ℝ) := by
    rw [show (-76.3 : ℝ) = 0.7 - (77 : ℕ) by norm_num, Real.rpow_sub two_pos, Real.rpow_natCast]
    gcongr
    rw [← pow_le_pow_iff_left₀ (by positivity) (by positivity) (show 10 ≠ 0 by norm_num), ← rpow_natCast, ← rpow_natCast, ← rpow_mul (by norm_num)]
    norm_num
  generalize (low5.getD i 0 : ℝ) = n at *
  have m : n ≤ (1 + 1.6 / 2 ^ 77) * exactMass 5 i := by
    refine le_of_mul_le_mul_right ?_ p
    have := mul_le_mul_of_nonneg_left (root_five.mass i).1 (show (0 : ℝ) ≤ 100 * 2 ^ 77 + 160 by norm_num)
    linarith
  have q : 0 ≤ (1 - ratio 5) * ratio 5 ^ i := mul_nonneg (sub_nonneg.2 (ratio_le_one 5)) (pow_pos (ratio_pos 5) _).le
  rw [div_le_iff₀ (by positivity)]
  calc _ ≤ _ := m
    _ = (1 + 1.6 / 2 ^ 77) * (2 * ((1 - ratio 5) * ratio 5 ^ i)) * 2 ^ (80 + 5) := by rw [exactMass_eq]; ring
    _ ≤ _ := by gcongr
theorem excess : Excess := fun ρ τ g5 k => by
  rw [number_link ρ τ g5, ideal_link, ϱ_eq, g5, ← mul_assoc, ← ENNReal.ofReal_mul (p := 1 + _) (by positivity)]
  exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (low_le (Nat.mod_lt _ (by norm_num)))) _
/-- The mass at zero exceeds the ideal one by more than 2^-76.4. -/
theorem excess_tight (g5 : ρ.g = 5) : ¬ RatioLe (.ofReal (1 + 2 ^ (-76.4 : ℝ))) (numberLaw ρ τ) (ideal ρ τ) := fun h => by
  have := h 0
  have l : ENNReal.ofReal (link τ.chain (0 / 2 ^ 5)) ≠ 0 := (ENNReal.ofReal_pos.2 (by unfold link; split_ifs <;> first | positivity | omega)).ne'
  have q : 0 ≤ (1 - ratio 5) * ratio 5 ^ 0 := mul_nonneg (sub_nonneg.2 (ratio_le_one 5)) (pow_pos (ratio_pos 5) _).le
  rw [number_link ρ τ g5, ideal_link, ϱ_eq, g5, ← mul_assoc, ← ENNReal.ofReal_mul (p := 1 + _) (by positivity), ENNReal.mul_le_mul_iff_left l ENNReal.ofReal_ne_top,
    ENNReal.ofReal_le_ofReal_iff (by positivity), Nat.zero_mod, div_le_iff₀ (by positivity)] at this
  have hn : ((100 * 2 ^ 77 + 152) * above 5 root5 0 : ℝ) < 100 * 2 ^ 77 * low5.getD 0 0 * P ^ (0 + 1) := by exact_mod_cast first_large
  have ε : (2 : ℝ) ^ (-76.4 : ℝ) ≤ 1.52 / 2 ^ 77 := by
    rw [show (-76.4 : ℝ) = 0.6 - (77 : ℕ) by norm_num, Real.rpow_sub two_pos, Real.rpow_natCast]
    gcongr
    rw [← pow_le_pow_iff_left₀ (by positivity) (by positivity) (show 5 ≠ 0 by norm_num), ← rpow_natCast, ← rpow_mul (by norm_num)]
    norm_num
  have m : (low5.getD 0 0 : ℝ) ≤ (1 + 1.52 / 2 ^ 77) * exactMass 5 0 :=
    this.trans (le_of_le_of_eq (b := (1 + 1.52 / 2 ^ 77) * (2 * ((1 - ratio 5) * ratio 5 ^ 0)) * 2 ^ (80 + 5)) (by gcongr) (by rw [exactMass_eq]; ring))
  have a := mul_le_mul_of_nonneg_left (root_five.mass 0).2 (show (0 : ℝ) ≤ 100 * 2 ^ 77 + 152 by norm_num)
  have b := mul_le_mul_of_nonneg_right m (pow_pos P_pos (0 + 1)).le
  rw [mul_assoc] at b hn
  generalize exactMass 5 0 * (P : ℝ) ^ (0 + 1) = X, (low5.getD 0 0 : ℝ) * (P : ℝ) ^ (0 + 1) = Y at *
  linarith
/-- Each value below 32 (n_c + 1) occurs. -/
theorem number_pos (g5 : ρ.g = 5) {k : ℕ} (h : k < 2 ^ 5 * (τ.chain + 1)) : k ∈ (numberLaw ρ τ).support := by
  rw [PMF.mem_support_iff, number_link ρ τ g5]
  have a : (0 : ℝ) < low5.getD (k % 2 ^ 5) 0 := by exact_mod_cast (counts _ (Nat.mod_lt _ (by norm_num))).2.2.2
  refine mul_ne_zero (ENNReal.ofReal_pos.2 (by positivity)).ne' (ENNReal.ofReal_pos.2 ?_).ne'
  unfold link; split_ifs <;> first | positivity | omega
end Glaze.Committees
