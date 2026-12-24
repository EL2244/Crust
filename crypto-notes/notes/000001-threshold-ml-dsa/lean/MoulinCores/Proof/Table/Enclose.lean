import Common.Tools.GaussTail

/-! # The masses of the discrete Gaussian of deviation 3, in fixed point -/
noncomputable section
namespace MoulinCores.Table
open Common Common.Gauss Finset Real
set_option exponentiation.threshold 400

def baseLo : ℕ := 1926953470317344918231767095760192068829401720745297869903715681503561654380049626202865902
def baseHi : ℕ := 1926953470317344918231767095760192068829401720745297869903715681503561654380049626202865905
def termLo (m : ℕ) : ℕ := baseLo ^ (m * m) * 2 ^ 320 / 2 ^ (300 * (m * m))
def termHi (m : ℕ) : ℕ := baseHi ^ (m * m) * 2 ^ 320 / 2 ^ (300 * (m * m)) + 1
def totalLo : ℕ := 16062376495453847199488059794476391465561177321061677115073318213325244961463680643371815134182762
def totalHi : ℕ := 16062376495453847199488059794476391465561177321061677115073318213325244961463680643371815359244977
/-- `⌊2^200 g(m)⌋` for the masses `g` of the discrete Gaussian of deviation 3, at 0 to 63. -/
def fixList : List ℕ := [
  213691842613499977804334874559943557398874739723817173447402, 202143821948374551205818039189758789011301656532338972265506,
  171111051078841261910879384238285199340835348355903829450505, 129610654275574373232011394918091892933627670750509665948926,
  87851342879537378523463564571190651134179755247726099382538, 53284532953366567055404801474491265042072458552964998900135,
  28920046045451681233212480928272009742532773377846495745977, 14045650392340561434552753411996351657084457250117577823312,
  6104214497827948369263045624536151295728156809613478606554, 2373901939843991047129480254312277297072022569838348348442,
  826115598000582902093051977960806026787176677907874972727, 257255060543517284080956711408249228087759667771461488892,
  71685627084454666036924613379547696741169990286035597499, 17874969451094338894859513912177193505698956054364961016,
  3988444796270970670517773554893697966804284131495744303, 796355383122935811744799287514542399932540437246570655,
  142283753128054052021297098204941193673707468336870125, 22748290321379135516136754610427242977788833670119980,
  3254522434613923566521282929274669354114072513221208, 416649470862467058720909248526796564379850061633050,
  47730881732169251359067623959067183696736132823943, 4892976582623361540268614104015336488766730684817,
  448840332006473508008547124864711053894989441291, 36843058035101656254264635105838334512173606376,
  2706228871348341125025087183099292354948311211, 177876441813300430877183081524288083134416337,
  10462064695768315304428431909889459680152124, 550631974622763371553353231963825498490462,
  25932865637059974485174771975877647899106, 1092910631155347011138621882009674151278,
  41215810895191752950551012813972418614, 1390875011051918417384100730928238681,
  42000786001256262718381423601754815, 1134937089124204769725281688164339,
  27442976721346986411838759685813, 593793860966203833974429520313,
  11497018941385679163419247874, 199195649032101485703994876,
  3088300180153343766450089, 42845402107363505225525,
  531904907111986487431, 5908929771781153481,
  58739293328869794, 522508865921337,
  4159141233185, 29625025291,
  188824719, 1076971,
  5496, 25,
  0, 0,
  0, 0,
  0, 0,
  0, 0,
  0, 0,
  0, 0,
  0, 0]
def fix (m : ℕ) : ℕ := fixList.getD m 0

theorem base_mem : (baseLo : ℝ) / 2 ^ 300 ≤ exp (-(1 / 18)) ∧ exp (-(1 / 18)) ≤ (baseHi : ℝ) / 2 ^ 300 := by
  have h1 := Real.sum_le_exp_of_nonneg (x := 1 / 18) (by norm_num) 40
  have h2 := Real.exp_bound' (x := 1 / 18) (by norm_num) (by norm_num) (n := 40) (by norm_num)
  have hp := exp_pos (1 / 18 : ℝ)
  rw [exp_neg]
  constructor
  · rw [le_inv_comm₀ (by norm_num [baseLo]) hp]
    refine h2.trans ?_
    norm_num [baseLo, sum_range_succ, Nat.factorial]
  · rw [inv_le_comm₀ hp (by norm_num [baseHi])]
    refine le_trans ?_ h1
    norm_num [baseHi, sum_range_succ, Nat.factorial]

theorem rho_nat (m : ℕ) : rho 3 m = exp (-(1 / 18)) ^ (m * m) := by
  rw [← Real.exp_nat_mul]; unfold rho; congr 1; push_cast; ring

theorem term_mem (m : ℕ) : (termLo m : ℝ) ≤ 2 ^ 320 * rho 3 m ∧ 2 ^ 320 * rho 3 m ≤ termHi m := by
  rw [rho_nat]
  have e (b : ℕ) : ((b ^ (m * m) * 2 ^ 320 : ℕ) : ℝ) / (2 ^ (300 * (m * m)) : ℕ) = 2 ^ 320 * ((b : ℝ) / 2 ^ 300) ^ (m * m) := by
    push_cast; rw [div_pow, ← pow_mul]; ring
  constructor
  · refine Nat.cast_div_le.trans ?_
    rw [e]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) base_mem.1 _) (by positivity)
  · have := Nat.lt_floor_add_one (((baseHi ^ (m * m) * 2 ^ 320 : ℕ) : ℝ) / (2 ^ (300 * (m * m)) : ℕ))
    rw [Nat.floor_div_eq_div, e] at this
    refine le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (exp_pos _).le base_mem.2 _) (by positivity)) ?_
    simpa only [termHi, Nat.cast_add, Nat.cast_one] using this.le

theorem totalLo_le : totalLo ≤ termLo 0 + 2 * ∑ m ∈ range 63, termLo (m + 1) := by decide +kernel
theorem le_totalHi : termHi 0 + 2 * ∑ m ∈ range 63, termHi (m + 1) + 4 * termHi 64 ≤ totalHi := by decide +kernel
theorem fix_checks : ∀ m < 64, fix m * totalHi ≤ 2 ^ 200 * termLo m ∧ 2 ^ 200 * termHi m ≤ (fix m + 1) * totalLo := by
  decide +kernel

theorem theta_split : theta 3 0 = rho 3 0 + 2 * ∑ m ∈ range 63, rho 3 (m + 1 : ℕ) + 2 * ∑' n : ℕ, rho 3 (n + 64 : ℕ) := by
  have hs : Summable fun j : ℤ => rho 3 j := by simpa using summable_rho (s := 3) (by norm_num) 0
  have h1 : Summable fun n : ℕ => rho 3 n := by simpa [Function.comp_def] using hs.comp_injective Nat.cast_injective
  have h2 : Summable fun n : ℕ => rho 3 (n + 1 : ℕ) := (summable_nat_add_iff 1).2 h1
  have e (n : ℕ) : rho 3 ((-(n + 1) : ℤ) : ℝ) = rho 3 (n + 1 : ℕ) := by rw [← rho_neg]; push_cast; ring_nf
  have e0 : theta 3 0 = ∑' j : ℤ, rho 3 j := by unfold theta; simp
  rw [e0, tsum_of_nat_of_neg_add_one (f := fun j : ℤ => rho 3 j) (by simpa using h1) (by simpa only [e] using h2)]
  simp only [e, Int.cast_natCast]
  rw [h1.tsum_eq_zero_add, ← h2.sum_add_tsum_nat_add 63]
  simp only [Nat.cast_zero, add_assoc]; ring

theorem far_le : ∑' n : ℕ, rho 3 (n + 64 : ℕ) ≤ 2 * rho 3 (64 : ℕ) := by
  set a := exp (-(1 / 18 : ℝ)) with ha
  have a0 : 0 < a := exp_pos _
  have a1 : a ≤ 1 := exp_le_one_iff.2 (by norm_num)
  have h : a ^ 128 ≤ 1 / 2 := by
    rw [ha, ← Real.exp_nat_mul, show ((128 : ℕ) : ℝ) * -(1 / 18) = -(64 / 9) by norm_num, exp_neg]
    have := Real.add_one_le_exp (64 / 9 : ℝ)
    rw [inv_le_comm₀ (exp_pos _) (by norm_num)]; linarith
  have le (n : ℕ) : rho 3 (n + 64 : ℕ) ≤ rho 3 (64 : ℕ) * (1 / 2) ^ n := by
    rw [rho_nat, rho_nat, ← ha]
    calc a ^ ((n + 64) * (n + 64)) ≤ a ^ (64 * 64 + 128 * n) := pow_le_pow_of_le_one a0.le a1 (by nlinarith)
      _ = a ^ (64 * 64) * (a ^ 128) ^ n := by rw [pow_add, pow_mul a 128]
      _ ≤ _ := by gcongr
  have hg := (hasSum_geometric_two).mul_left (rho 3 (64 : ℕ))
  have := Summable.tsum_le_tsum le (.of_nonneg_of_le (fun _ => (rho_pos _ _).le) le hg.summable) hg.summable
  rw [hg.tsum_eq] at this; linarith

theorem theta_mem' : (totalLo : ℝ) ≤ 2 ^ 320 * theta 3 0 ∧ 2 ^ 320 * theta 3 0 ≤ totalHi := by
  have l : (totalLo : ℝ) ≤ termLo 0 + 2 * ∑ m ∈ range 63, (termLo (m + 1) : ℝ) := by exact_mod_cast totalLo_le
  have u : (termHi 0 + 2 * ∑ m ∈ range 63, (termHi (m + 1) : ℝ) + 4 * termHi 64 : ℝ) ≤ totalHi := by exact_mod_cast le_totalHi
  have s1 : ∑ m ∈ range 63, (termLo (m + 1) : ℝ) ≤ 2 ^ 320 * ∑ m ∈ range 63, rho 3 (m + 1 : ℕ) := by
    rw [mul_sum]; exact sum_le_sum fun m _ => (term_mem _).1
  have s2 : 2 ^ 320 * ∑ m ∈ range 63, rho 3 (m + 1 : ℕ) ≤ ∑ m ∈ range 63, (termHi (m + 1) : ℝ) := by
    rw [mul_sum]; exact sum_le_sum fun m _ => (term_mem _).2
  have t0 := term_mem 0
  have t64 := (term_mem 64).2
  have f0 : 0 ≤ ∑' n : ℕ, rho 3 (n + 64 : ℕ) := tsum_nonneg fun _ => (rho_pos _ _).le
  have f1 := far_le
  rw [Nat.cast_zero] at t0
  rw [theta_split]
  constructor <;> nlinarith [t0.1, t0.2]

theorem gauss_nat (m : ℕ) : (gauss 3 0 (m : ℤ)).toReal = rho 3 m / theta 3 0 := by
  rw [gauss_apply_real (by norm_num)]; simp

/-- The mass at `m`, within `2^-200`. -/
theorem gauss_fix {m : ℕ} (hm : m < 64) :
    (fix m : ℝ) ≤ 2 ^ 200 * (gauss 3 0 (m : ℤ)).toReal ∧ 2 ^ 200 * (gauss 3 0 (m : ℤ)).toReal ≤ fix m + 1 := by
  obtain ⟨c1, c2⟩ := fix_checks m hm
  have c1 : (fix m : ℝ) * totalHi ≤ 2 ^ 200 * termLo m := by exact_mod_cast c1
  have c2 : 2 ^ 200 * (termHi m : ℝ) ≤ (fix m + 1) * totalLo := by exact_mod_cast c2
  have θ := theta_pos (s := 3) (by norm_num) 0
  obtain ⟨z1, z2⟩ := theta_mem'
  obtain ⟨t1, t2⟩ := term_mem m
  have f0 : (0 : ℝ) ≤ fix m := Nat.cast_nonneg _
  rw [gauss_nat, ← mul_div_assoc, le_div_iff₀ θ, div_le_iff₀ θ]
  constructor
  · refine le_of_mul_le_mul_left ?_ (by positivity : (0 : ℝ) < 2 ^ 320)
    calc 2 ^ 320 * (fix m * theta 3 0) = fix m * (2 ^ 320 * theta 3 0) := mul_left_comm ..
      _ ≤ fix m * totalHi := mul_le_mul_of_nonneg_left z2 f0
      _ ≤ 2 ^ 200 * termLo m := c1
      _ ≤ 2 ^ 200 * (2 ^ 320 * rho 3 m) := mul_le_mul_of_nonneg_left t1 (by positivity)
      _ = _ := mul_left_comm ..
  · refine le_of_mul_le_mul_left ?_ (by positivity : (0 : ℝ) < 2 ^ 320)
    calc 2 ^ 320 * (2 ^ 200 * rho 3 m) = 2 ^ 200 * (2 ^ 320 * rho 3 m) := mul_left_comm ..
      _ ≤ 2 ^ 200 * termHi m := mul_le_mul_of_nonneg_left t2 (by positivity)
      _ ≤ (fix m + 1) * totalLo := c2
      _ ≤ (fix m + 1) * (2 ^ 320 * theta 3 0) := mul_le_mul_of_nonneg_left z1 (add_nonneg f0 zero_le_one)
      _ = _ := mul_left_comm ..

/-- The mass reads the size of the point alone. -/
theorem gauss_natAbs (x : ℤ) : gauss 3 0 (x.natAbs : ℤ) = gauss 3 0 x := by
  rcases Int.natAbs_eq x with h | h
  · rw [← h]
  · conv_rhs => rw [h]
    simpa using (gauss_neg (s := 3) (by norm_num) 0 (x.natAbs : ℤ)).symm

end MoulinCores.Table
