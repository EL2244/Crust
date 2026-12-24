import Ogive.Proof.Plan.Score
/-! # The integers of the low part of a kit, and their alias tables, as numerals -/
noncomputable section
namespace Ogive.Ints.Kit
open Real

/-- The real value that n_i rounds down, and bounds on it times 2^(110 (i + 1)) from a / 2^110 ≤ 2^(-1/2^g) ≤ (a + 1) / 2^110. -/
def exactMass (g i : ℕ) : ℝ := (2 : ℝ) ^ (81 + g) * 2 ^ (-(i / 2 ^ g : ℝ)) * (1 - 2 ^ (-(1 / 2 ^ g : ℝ)))
def P : ℕ := 2 ^ 110
def below (g a i : ℕ) : ℕ := 2 ^ (81 + g) * a ^ i * (P - (a + 1))
def above (g a i : ℕ) : ℕ := 2 ^ (81 + g) * (a + 1) ^ i * (P - a)
def Root (g a : ℕ) : Prop := 2 * a ^ 2 ^ g ≤ P ^ 2 ^ g ∧ P ^ 2 ^ g ≤ 2 * (a + 1) ^ 2 ^ g ∧ a + 1 ≤ P
instance (g a : ℕ) : Decidable (Root g a) := by unfold Root; infer_instance

/-- The ratio 2^(-1/2^g). -/
def ratio (g : ℕ) : ℝ := 2 ^ (-(1 / 2 ^ g : ℝ))
theorem ratio_pos (g : ℕ) : 0 < ratio g := by unfold ratio; positivity
theorem ratio_pow (g i : ℕ) : ratio g ^ i = 2 ^ (-(i / 2 ^ g : ℝ)) := by
  rw [ratio, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; congr 1; ring
theorem ratio_half (g : ℕ) : ratio g ^ 2 ^ g = 1 / 2 := by
  rw [ratio_pow, Nat.cast_pow, Nat.cast_ofNat, div_self (by positivity), Real.rpow_neg_one, one_div]
theorem ratio_le_one (g : ℕ) : ratio g ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (neg_nonpos.2 (by positivity))
theorem exactMass_eq (g i : ℕ) : exactMass g i = 2 ^ (81 + g) * ratio g ^ i * (1 - ratio g) := by rw [ratio_pow]; rfl
theorem P_pos : (0 : ℝ) < P := by unfold P; positivity

variable {g a : ℕ}
theorem Root.mem (h : Root g a) : a ≤ ratio g * P ∧ ratio g * P ≤ a + 1 := by
  have p := mul_pos (ratio_pos g) P_pos
  have e : (ratio g * P) ^ 2 ^ g = P ^ 2 ^ g / 2 := by rw [mul_pow, ratio_half]; ring
  have h1 : (2 * a ^ 2 ^ g : ℝ) ≤ P ^ 2 ^ g := by exact_mod_cast h.1
  have h2 : (P ^ 2 ^ g : ℝ) ≤ 2 * (a + 1) ^ 2 ^ g := by exact_mod_cast h.2.1
  exact ⟨le_of_pow_le_pow_left₀ (n := 2 ^ g) (by positivity) p.le (by rw [e]; linarith),
    le_of_pow_le_pow_left₀ (n := 2 ^ g) (by positivity) (by positivity) (by rw [e]; linarith)⟩
theorem Root.mass (h : Root g a) (i : ℕ) :
    below g a i ≤ exactMass g i * P ^ (i + 1) ∧ exactMass g i * P ^ (i + 1) ≤ above g a i := by
  obtain ⟨h1, h2⟩ := h.mem
  have p := mul_pos (ratio_pos g) P_pos
  have le : (a + 1 : ℝ) ≤ P := by exact_mod_cast h.2.2
  have e : exactMass g i * P ^ (i + 1) = 2 ^ (81 + g) * (ratio g * P) ^ i * (P - ratio g * P) := by rw [exactMass_eq]; ring
  rw [e, below, above]
  push_cast [Nat.cast_sub h.2.2, Nat.cast_sub (Nat.le_of_succ_le h.2.2)]
  constructor
  · gcongr
  · gcongr; linarith
theorem Root.floor (h : Root g a) {i : ℕ} (hi : above g a i < (below g a i / P ^ (i + 1) + 1) * P ^ (i + 1)) :
    ⌊exactMass g i⌋₊ = below g a i / P ^ (i + 1) := by
  obtain ⟨h1, h2⟩ := h.mass i
  have p : (0 : ℝ) < P ^ (i + 1) := pow_pos P_pos _
  have lo : ((below g a i / P ^ (i + 1) : ℕ) : ℝ) ≤ exactMass g i :=
    Nat.cast_div_le.trans (by rw [Nat.cast_pow, div_le_iff₀ p]; exact h1)
  refine (Nat.floor_eq_iff ((Nat.cast_nonneg _).trans lo)).2 ⟨lo, lt_of_mul_lt_mul_right (h2.trans_lt ?_) p.le⟩
  exact_mod_cast hi
theorem Root.low (h : Root g a) (hi : ∀ i < 2 ^ g, above g a i < (below g a i / P ^ (i + 1) + 1) * P ^ (i + 1)) :
    lowMasses g = let n := (List.range (2 ^ g)).map fun i => below g a i / P ^ (i + 1); n.set 0 (n.getD 0 0 + (2 ^ (80 + g) - n.sum)) := by
  rw [← List.map_congr_left fun i m => h.floor (hi i (List.mem_range.1 m))]; rfl
/-- A mass n over 2^(80 + g) against twice the ideal mass. -/
theorem Root.excess (h : Root g a) {i n : ℕ} (hn : 100 * 2 ^ 78 * n * P ^ (i + 1) ≤ (100 * 2 ^ 78 + 105) * below g a i) :
    (n : ℝ) / 2 ^ (80 + g) ≤ (1 + 2 ^ (-77.9 : ℝ)) * (2 * ((1 - ratio g) * ratio g ^ i)) := by
  have p : (0 : ℝ) < P ^ (i + 1) := pow_pos P_pos _
  have hn' : (100 * 2 ^ 78 * n * P ^ (i + 1) : ℝ) ≤ (100 * 2 ^ 78 + 105) * below g a i := by exact_mod_cast hn
  have ε : (1.05 : ℝ) / 2 ^ 78 ≤ 2 ^ (-77.9 : ℝ) := by
    rw [show (-77.9 : ℝ) = 0.1 - (78 : ℕ) by norm_num, Real.rpow_sub two_pos, Real.rpow_natCast, Real.rpow_def_of_pos two_pos]
    gcongr
    linarith [add_one_le_exp (log 2 * 0.1), Real.log_two_gt_d9]
  have m : (n : ℝ) ≤ (1 + 1.05 / 2 ^ 78) * exactMass g i := by
    refine le_of_mul_le_mul_right ?_ p
    have := mul_le_mul_of_nonneg_left (h.mass i).1 (show (0 : ℝ) ≤ 100 * 2 ^ 78 + 105 by norm_num)
    linarith
  have q : 0 ≤ (1 - ratio g) * ratio g ^ i := mul_nonneg (sub_nonneg.2 (ratio_le_one g)) (pow_pos (ratio_pos g) _).le
  rw [div_le_iff₀ (by positivity)]
  calc _ ≤ _ := m
    _ = (1 + 1.05 / 2 ^ 78) * (2 * ((1 - ratio g) * ratio g ^ i)) * 2 ^ (80 + g) := by rw [exactMass_eq]; ring
    _ ≤ _ := by gcongr

def root3 : ℕ := 1190339303198837446321252999158811
def root4 : ℕ := 1243040126523462170939505606835046
def low3 : List ℕ := [1605375281495890927484204, 1472135623992569204664430, 1349954319346817574090683, 1237913568982641647962836,
  1135171747895007082957824, 1040957082551435234468101, 954561853502204833737868, 875337079150466892283462]
def low4 : List ℕ := [1640143636174343114886244, 1570606926817438740082162, 1504018345808283907472028, 1440252902176854501856833,
  1379190904160197733445153, 1320717734533437414736214, 1264723635466007542412598, 1211103502499275753513074,
  1159756687258839649746844, 1110586808531174516168805, 1063501571350011376010636, 1018412593752859092925567,
  975235240882481576467145, 933888466121928091008590, 894294658964917091484512, 856379499336016693082411]
def thr3 : List ℕ := [0x0, 0xdf3c40570fe7e19bd5cf, 0xdd5cb7ac74add56dc0d5, 0xbf7f8c145b44d3fe091a,
  0xf061c8a488d2b9a3cc00, 0xdc6e65823988f7ad6105, 0xca22e6da32cd2884ac8c, 0xb95c1e3ea8bd6e6fbe46]
def thr4 : List ℕ := [0x0, 0xe2b78837892f2ab8560f, 0xeff4e4f1caf2fc10d0d5, 0xebb5b383684a6e7517eb,
  0xfd599fd520f03094be4a, 0xd94b891e3dd2ee89d029, 0xc19f48a4ee1e2db54ed3, 0xb5ce7a654ec9a9e2999d,
  0xf5968936e7a337c1ff9c, 0xeb2d08122a023b859865, 0xe1348923f604e78f858c, 0xd7a841e07d0d07cb3c7f,
  0xce839bbc54dcc726dac9, 0xc5c231f810bd89e27e4e, 0xbd5fcf83c86b7a46c360, 0xb5586cf9890f6298b92b]
def alias3 : List ℕ := [0, 0, 1, 2, 0, 0, 1, 3]
def alias4 : List ℕ := [0, 0, 1, 2, 3, 4, 5, 6, 0, 0, 0, 1, 1, 2, 3, 7]
theorem root_three : Root 3 root3 := by decide +kernel
theorem root_four : Root 4 root4 := by decide +kernel
theorem low_three : lowMasses 3 = low3 := (root_three.low (by decide +kernel)).trans (by decide +kernel)
theorem low_four : lowMasses 4 = low4 := (root_four.low (by decide +kernel)).trans (by decide +kernel)
theorem table_three : (Alias.of (lowMasses 3)).thr = thr3 ∧ (Alias.of (lowMasses 3)).alias = alias3 := by
  rw [low_three]; decide +kernel
theorem table_four : (Alias.of (lowMasses 4)).thr = thr4 ∧ (Alias.of (lowMasses 4)).alias = alias4 := by
  rw [low_four]; decide +kernel
end Ogive.Ints.Kit
