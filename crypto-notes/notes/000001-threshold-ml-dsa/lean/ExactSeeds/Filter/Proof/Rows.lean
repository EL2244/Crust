import ExactSeeds.Filter.Proof.Room
import ExactSeeds.Filter.Proof.ShareRows
/-! # The certificates of the seven rows -/
noncomputable section
namespace ExactSeeds.Filter.Proof
open Classical Finset Common ExactSeeds.Proof Real

def r32 : RateCert := ⟨32, true, 0.82869, 0.82872, 0.38089538, 0.38089541, 0.66918221, 0.66918224, 0.7664⟩
theorem r32_ok : r32.Ok := by decide +kernel
def r40 : RateCert := ⟨40, true, 0.7907, 0.79073, 0.39919579, 0.39919582, 0.68238156, 0.68238159, 0.7171⟩
theorem r40_ok : r40.Ok := by decide +kernel
def r44 : RateCert := ⟨44, true, 0.77236, 0.7724, 0.40867335, 0.40867338, 0.68907863, 0.68907866, 0.6936⟩
theorem r44_ok : r44.Ok := by decide +kernel
def r48 : RateCert := ⟨48, true, 0.75447, 0.75448, 0.41837607, 0.41837610, 0.69584148, 0.69584151, 0.67103⟩
theorem r48_ok : r48.Ok := by decide +kernel
def n40 : RateCert := ⟨40, false, 0.99999, 1, 0.31565400, 0.31565403, 0.68238156, 0.68238159, 0.9069⟩
theorem n40_ok : n40.Ok := by decide +kernel
def n44 : RateCert := ⟨44, false, 0.99999, 1, 0.31565400, 0.31565403, 0.68907863, 0.68907866, 0.8981⟩
theorem n44_ok : n44.Ok := by decide +kernel
def k32 : KeyCert := ⟨0.94, 0.0302, 2.559981418329, 2.559981418330, 2.6989939, [44, 65, 143, 335, 739]⟩
theorem k32_ok : k32.Ok := by decide +kernel
def k40 : KeyCert := ⟨0.78, 0.0498, 2.181472265498, 2.181472265499, 3.4011680, [72, 95, 173, 343, 662]⟩
theorem k40_ok : k40.Ok := by decide +kernel
def k44 : KeyCert := ⟨0.74, 0.0550, 2.095935514494, 2.095935514495, 3.5567133, [80, 102, 177, 337, 631]⟩
theorem k44_ok : k44.Ok := by decide +kernel
def k48 : KeyCert := ⟨0.68, 0.0672, 1.973877732230, 1.973877732231, 3.8865011, [97, 119, 193, 345, 612]⟩
theorem k48_ok : k48.Ok := by decide +kernel
def t1 : TailCert := ⟨r32, k32, 87492, 774, 783, 1.587602227, 1.882057998, 5126376e-74, 3602276e-74, 5851245e-74, 5253228e19, 5015084e-30, 2687516e-30⟩
theorem t1_ok : t1.Ok := by decide +kernel
def t2 : TailCert := ⟨r40, k40, 85638, 676, 683, 1.647383948, 1.957438558, 9008850e-60, 7137058e-60, 1284564e-59, 1497606e19, 4470665e-27, 2752017e-27⟩
theorem t2_ok : t2.Ok := by decide +kernel
def t3 : TailCert := ⟨r44, k44, 83632, 632, 638, 1.680734418, 1.999379803, 9658778e-56, 8560327e-56, 1610383e-55, 3851983e18, 9438527e-26, 6227105e-26⟩
theorem t3_ok : t3.Ok := by decide +kernel
def t4 : TailCert := ⟨r48, k48, 84654, 593, 584, 1.716737947, 2.044581108, 1510374e-50, 1532082e-50, 1581844e-49, 7693542e18, 1409032e-24, 2629348e-24⟩
theorem t4_ok : t4.Ok := by decide +kernel
def t5 : TailCert := ⟨r48, k48, 82209, 617, 608, 1.716737947, 2.044581108, 1510374e-50, 1532082e-50, 1581844e-49, 1470140e18, 2669617e-25, 4981684e-25⟩
theorem t5_ok : t5.Ok := by decide +kernel
def t6 : TailCert := ⟨n40, k40, 84759, 702, 713, 1.414159090, 1.957438558, 9008850e-60, 4246187e-60, 1284564e-59, 8260258e18, 7373849e-28, 3440021e-28⟩
theorem t6_ok : t6.Ok := by decide +kernel
def t7 : TailCert := ⟨n44, k44, 82813, 658, 667, 1.414159090, 1.999379803, 9658778e-56, 4552521e-56, 1610383e-55, 2212683e18, 1556775e-26, 8342558e-27⟩
theorem t7_ok : t7.Ok := by decide +kernel

/-- All claims on one printed row, from its certificate. -/
theorem row_of {c : TailCert} (h1 : c.rate.Ok) (h2 : c.key.Ok) (h3 : c.Ok) {P : Printed} {m : ℕ} (sh : ShareOk c.key.ws c.cap m c.rate.both)
    (e : P.row.r = c.rate.r ∧ P.row.both = c.rate.both ∧ P.row.cap = c.cap ∧ P.weights = c.key.ws)
    (e' : P.row.t = c.key.t ∧ P.row.υ = c.key.υ ∧ P.share = m / 100 ∧ P.logDelta = -(c.nd / 10) ∧ P.logLambda = -(c.nl / 10))
    (bit : 10 * P.oneBit + 6 ≤ c.nl) (k : (if c.rate.both then 0.671 else 0.898) ≤ c.rate.k) :
    ((List.range 5).map P.row.weight = P.weights ∧ P.share ≤ P.row.share ∧ 7 ≤ P.row.variance) ∧
    Room design P.row (2 ^ P.logLambda) (2 ^ P.logDelta) ∧ exp (2 ^ P.oneBit * 2 ^ P.logLambda) ≤ 2 ∧
      (if P.row.both then 0.671 else 0.898) ≤ stays design P.row ∧ a0 / (stays design P.row - a0) < 1 / 2 ∧
      0.21 < stays design P.row * (2 - a0) - 1 := by
  obtain ⟨a, b, d, w⟩ := e
  obtain ⟨t, υ, s, ld, ll⟩ := e'
  have R := RateCert.holds h1 a b
  have K := KeyCert.holds h2 t υ
  have k1 : (if P.row.both then 0.671 else 0.898 : ℝ) ≤ stays design P.row := by
    refine le_trans ?_ R.k
    rw [b]; split_ifs at k ⊢ <;> exact Rat.cast_ofScientific (K := ℝ) .. ▸ Rat.cast_le.2 k
  have k2 : 0.671 ≤ stays design P.row := le_trans (by split_ifs <;> norm_num) k1
  have := a0_lt
  refine ⟨⟨w ▸ K.weights, s ▸ le_share K.weights (d ▸ b ▸ sh), K.seven⟩, ld ▸ ll ▸ c.room h3 R K a (a ▸ h1.1) b υ d, ?_, k1, ?_, by nlinarith⟩
  · rw [← le_log_iff_exp_le two_pos, ll, ← rpow_natCast, ← rpow_add two_pos]
    have : (10 * P.oneBit + 6 : ℝ) ≤ c.nl := by exact_mod_cast bit
    refine (rpow_le_rpow_of_exponent_le one_le_two (show _ ≤ (-(6 / 10) : ℝ) by linarith)).trans (le_trans ?_ log_two_gt_d9.le)
    refine (pow_le_pow_iff_left₀ (by positivity) (by norm_num) (by norm_num : 10 ≠ 0)).1 ?_
    rw [← rpow_natCast (2 ^ _), ← rpow_mul zero_le_two, show -(6 / 10 : ℝ) * (10 : ℕ) = -(6 : ℕ) by norm_num, rpow_neg zero_le_two, rpow_natCast]
    norm_num
  · rw [div_lt_iff₀ (by linarith)]; linarith
attribute [local irreducible] ShareOk in
theorem all_rows : ∀ P ∈ table, ((List.range 5).map P.row.weight = P.weights ∧ P.share ≤ P.row.share ∧ 7 ≤ P.row.variance) ∧
    Room design P.row (2 ^ P.logLambda) (2 ^ P.logDelta) ∧ exp (2 ^ P.oneBit * 2 ^ P.logLambda) ≤ 2 ∧
      (if P.row.both then 0.671 else 0.898) ≤ stays design P.row ∧ a0 / (stays design P.row - a0) < 1 / 2 ∧
      0.21 < stays design P.row * (2 - a0) - 1 := by
  intro P hP
  simp only [table, List.mem_cons, List.not_mem_nil, or_false] at hP
  rcases hP with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [row_of (c := t1) r32_ok k32_ok t1_ok share1 ⟨rfl, rfl, rfl, rfl⟩ (by norm_num [t1, k32]) (by decide) (by decide +kernel),
    row_of (c := t2) r40_ok k40_ok t2_ok share2 ⟨rfl, rfl, rfl, rfl⟩ (by norm_num [t2, k40]) (by decide) (by decide +kernel),
    row_of (c := t3) r44_ok k44_ok t3_ok share3 ⟨rfl, rfl, rfl, rfl⟩ (by norm_num [t3, k44]) (by decide) (by decide +kernel),
    row_of (c := t4) r48_ok k48_ok t4_ok share4 ⟨rfl, rfl, rfl, rfl⟩ (by norm_num [t4, k48]) (by decide) (by decide +kernel),
    row_of (c := t5) r48_ok k48_ok t5_ok share5 ⟨rfl, rfl, rfl, rfl⟩ (by norm_num [t5, k48]) (by decide) (by decide +kernel),
    row_of (c := t6) n40_ok k40_ok t6_ok share6 ⟨rfl, rfl, rfl, rfl⟩ (by norm_num [t6, k40]) (by decide) (by decide +kernel),
    row_of (c := t7) n44_ok k44_ok t7_ok share7 ⟨rfl, rfl, rfl, rfl⟩ (by norm_num [t7, k44]) (by decide) (by decide +kernel)]
theorem keyRows : KeyRows := fun P h => (all_rows P h).1
theorem tailRows : TailRows := fun P h => (all_rows P h).2

theorem near_of {c : RateCert} (h : c.Ok) {ρ : Row} (hr : ρ.r = c.r) (hb : ρ.both = c.both) {z : ℝ}
    (n : z - 0.0005 ≤ c.a * c.b ∧ c.a' * c.b' ≤ z + 0.0005) : |aW design ρ * aY design ρ - z| ≤ 0.0005 := by
  have R := c.holds h hr hb
  have a := mul_le_mul R.a R.b R.b0.le (R.a0.trans_le R.a).le
  have b := mul_le_mul R.a' R.b' (R.b0.trans_le R.b).le ((R.a0.trans_le R.a).le.trans R.a')
  rw [abs_le]; constructor <;> linarith [n.1, n.2]
theorem near_all {c : RateCert} (h : c.Ok) {ρ : Row} (hr : ρ.r = c.r) (hb : ρ.both = true) (hc : c.both = true) {u v w z : ℝ}
    (n : (u - 0.0005 ≤ c.w ∧ c.w' ≤ u + 0.0005) ∧ (v - 0.0005 ≤ c.a ∧ c.a' ≤ v + 0.0005) ∧ (w - 0.0005 ≤ c.b ∧ c.b' ≤ w + 0.0005) ∧
      z - 0.0005 ≤ c.a * c.b ∧ c.a' * c.b' ≤ z + 0.0005) :
    |odds (fun d => Kept design.low ρ.r d.2) - u| ≤ 0.0005 ∧ |aW design ρ - v| ≤ 0.0005 ∧ |aY design ρ - w| ≤ 0.0005 ∧
      |aW design ρ * aY design ρ - z| ≤ 0.0005 := by
  have R := c.holds h hr (hb.trans hc.symm)
  have e : odds (fun d => Kept design.low ρ.r d.2) = kW design ρ := by
    have := odds_both (Kept design.low ρ.r) fun _ => True
    simp only [and_true] at this
    rw [this, pr_of_eq (nonce 5) zero_le_one (by simp), mul_one, kW]
    exact pr_congr _ fun _ _ => (imp_iff_right hb).symm
  obtain ⟨⟨a, a'⟩, ⟨b, b'⟩, ⟨d, d'⟩, n⟩ := n
  rw [e]
  exact ⟨abs_le.2 ⟨by linarith [R.w], by linarith [R.w']⟩, abs_le.2 ⟨by linarith [R.a], by linarith [R.a']⟩,
    abs_le.2 ⟨by linarith [R.b], by linarith [R.b']⟩, near_of h hr (hb.trans hc.symm) n⟩
theorem rateRows : RateRows := by
  simp only [RateRows, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  exact ⟨⟨fun _ a b => near_all r32_ok a b rfl (by norm_num [r32]), fun _ a b => near_all r40_ok a b rfl (by norm_num [r40]),
    fun _ a b => near_all r44_ok a b rfl (by norm_num [r44]), fun _ a b => near_all r48_ok a b rfl (by norm_num [r48])⟩,
    fun _ a b => near_of n40_ok a b (by norm_num [n40]), fun _ a b => near_of n44_ok a b (by norm_num [n44])⟩
end ExactSeeds.Filter.Proof
