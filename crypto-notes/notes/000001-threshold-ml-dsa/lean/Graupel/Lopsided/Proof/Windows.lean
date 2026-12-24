import Graupel.Lopsided.Proof.Average
import Graupel.Lopsided.Proof.Run
import Graupel.Proof.HeadWinSums
/-! # The sums of the noise's distribution over the window -/
noncomputable section
namespace Graupel.Lopsided.Win
open Finset Real Graupel.Rejection Mldsa.LawG.VG Graupel.Proof.Head
open Graupel.Proof.Gate (Scale)
open Graupel.Proof.Head.Win (nat_eq nat_lo nat_hi nat_pos tt_int base_lo base_pos lift_lo lift_hi point offset weight curved
  rebase weight_eq weight_nonneg curved_sub got main front_pos main_nonneg main_shift nats)

theorem entry (c : ℝ) (k : Fin 17) (r : ℚ) (h : consts k = r) (h6 : k.val ≠ 6) (h7 : k.val ≠ 7) : bounds c k = r := by
  simp only [bounds, Cof, if_neg h6, if_neg h7, dif_pos k.2, h]
theorem entry3 (c : ℝ) : bounds c 3 = 1306 / 10 ^ 17 :=
  (entry c 3 (1306 / 10 ^ 17) rfl (by decide) (by decide)).trans (by norm_num)
theorem entry4 (c : ℝ) : bounds c 4 = 3810 / 10 ^ 15 :=
  (entry c 4 (3810 / 10 ^ 15) rfl (by decide) (by decide)).trans (by norm_num)
theorem entry5 (c : ℝ) : bounds c 5 = 7864701 / 10 ^ 7 :=
  (entry c 5 (7864701 / 10 ^ 7) rfl (by decide) (by decide)).trans (by norm_num)
theorem entry6 (c : ℝ) : bounds c 6 = 27083656253 / natScale := by simp only [bounds, Cof, if_true]; norm_num
theorem entry8 (c : ℝ) : bounds c 8 = 1717 / 10 ^ 15 :=
  (entry c 8 (1717 / 10 ^ 15) rfl (by decide) (by decide)).trans (by norm_num)
theorem entry9 (c : ℝ) : bounds c 9 = 1716 / 10 ^ 15 :=
  (entry c 9 (1716 / 10 ^ 15) rfl (by decide) (by decide)).trans (by norm_num)
theorem entry10 (c : ℝ) : bounds c 10 = 3682 / 10 ^ 15 :=
  (entry c 10 (3682 / 10 ^ 15) rfl (by decide) (by decide)).trans (by norm_num)
theorem entry11 (c : ℝ) : bounds c 11 = 49627480158 :=
  (entry c 11 (49627480158) rfl (by decide) (by decide)).trans (by norm_num)
theorem entry12 (c : ℝ) : bounds c 12 = 2731 / 10 ^ 15 :=
  (entry c 12 (2731 / 10 ^ 15) rfl (by decide) (by decide)).trans (by norm_num)

theorem scale_ok (T : Tails) : Scale scale := by
  have a := lift_lo T
  have b := lift_hi T
  have c := base_pos
  refine ⟨mul_pos (mul_pos c (lt_of_lt_of_le one_pos a)) (by norm_num), ?_⟩
  have e : (1 + 1 / 2 ^ 15) / (natScale * (1 - exp (-(769 ^ 4 / natScale)))) = (1 + 1 / 2 ^ 15) * base := div_eq_mul_one_div _ _
  rw [e, scale]
  generalize lift = x at a b ⊢
  nlinarith

structure Even (O : ℕ → ℤ) (n : ℕ) : Prop where
  short : n ≤ 2944
  zero : O 0 = 0
  step : ∀ j < n, |4096 * O j - j * P4| ≤ 32768

variable {O : ℕ → ℤ} {n : ℕ} {b : ℤ}
theorem Even.range (E : Even O n) {j : ℕ} (h : j < n) : 0 ≤ O j ∧ O j ≤ 251267126600 := by
  have a := abs_le.1 (E.step j h)
  have s := E.short
  have z := E.zero
  rw [tt_int] at a
  rcases j with _ | j <;> omega
theorem Even.apart (E : Even O n) : ∀ i ∈ Finset.range n, ∀ j ∈ Finset.range n, b + O i ≡ b + O j [ZMOD P4] → i = j := by
  intro i hi j hj h
  obtain ⟨k, hk⟩ := h.dvd
  have a := abs_le.1 (E.step i (mem_range.1 hi))
  have c := abs_le.1 (E.step j (mem_range.1 hj))
  have s := E.short
  have hi := mem_range.1 hi
  have hj := mem_range.1 hj
  rw [tt_int] at a c hk
  have d : -65536 ≤ 349707832321 * (4096 * k + i - j) ∧ 349707832321 * (4096 * k + i - j) ≤ 65536 := by
    constructor <;> linarith [a.1, a.2, c.1, c.2]
  omega
theorem Even.near (E : Even O n) : ∀ j < 2944, |offset O n j - j * tau| ≤ 2 / 10 ^ 10 := by
  intro j _
  unfold offset
  split_ifs with h
  · have a : ((|4096 * O j - j * P4| : ℤ) : ℝ) ≤ (32768 : ℤ) := Int.cast_le.2 (E.step j h)
    simp only [Int.cast_abs, Int.cast_sub, Int.cast_mul, Int.cast_natCast, Int.cast_ofNat] at a
    have p := nat_pos
    have e : (O j : ℝ) / natScale - j * tau = (4096 * (O j : ℝ) - j * P4) / (4096 * natScale) := by rw [tau]; field_simp
    rw [e, abs_div, abs_of_pos (by positivity : 0 < 4096 * natScale), div_le_iff₀ (by positivity)]
    exact a.trans (by linarith [nat_lo])
  · rw [sub_self, abs_zero]; positivity
theorem weight_lo (T : Tails) (E : Even O n) (hn : 2680 ≤ n) (hb : b ≤ 41394750467) :
    192 / 10 ^ 25 ≤ 4 / 10 ^ 15 * (base * lift * weight b O n) := by
  have a := weights_lo E.near hn
  have v : (b : ℝ) / natScale ≤ 2 / 3 := by
    have : (b : ℝ) ≤ 41394750467 := by exact_mod_cast hb
    rw [div_le_iff₀ nat_pos]; linarith [nat_lo]
  have c : 0.47 ≤ exp (-((b : ℝ) / natScale)) := by
    have h := pow_le_pow_left₀ (by norm_num) (by linarith [add_one_le_exp (-(1 / 6))] : (5 / 6 : ℝ) ≤ exp (-(1 / 6))) 4
    rw [← exp_nat_mul] at h
    exact le_trans (by norm_num) (h.trans (exp_le_exp.2 (by push_cast; linarith)))
  have d : 158 / 10 ^ 13 ≤ base := le_trans (by rw [nat_eq]; norm_num) base_lo
  have e : 0.47 * 700 ≤ weight b O n := by rw [weight_eq]; exact mul_le_mul c a (by norm_num) (exp_pos _).le
  have f := mul_le_mul d (lift_lo T) (by norm_num) base_pos.le
  have g := mul_le_mul f e (by norm_num) (le_trans (by norm_num) f)
  linarith

theorem curved_full (A : Average) (E : Even O 2944) (hb : (b : ℝ) / natScale ∈ Set.Icc (-0.32 : ℝ) 1.45) :
    |curved b O 2944 - (1 + poly avg (b / natScale)) * weight b O 2944| ≤ 1 / 10 ^ 17 * weight b O 2944 := by
  have h := mul_le_mul_of_nonneg_left ((A _ _ E.near).1 hb) (exp_pos (-(b / natScale))).le
  rw [← curved_sub, rebase fun x => plain x - (1 + poly avg (b / natScale)), abs_mul, abs_of_pos (exp_pos _), weight_eq,
    mul_left_comm]
  simpa only [sub_sub] using h
theorem curved_short (A : Average) (E : Even O n) (hn : 2680 ≤ n) (hb : (b : ℝ) / natScale ∈ Set.Icc (0.0439 : ℝ) 0.6561) :
    (1 - 5 / 10 ^ 13) * weight b O n ≤ curved b O n := by
  have h := mul_le_mul_of_nonneg_left ((A _ _ E.near).2 n hn E.short hb) (exp_pos (-(b / natScale))).le
  rw [← rebase fun x => plain x - 1, mul_left_comm, ← weight_eq, curved_sub] at h
  linarith
theorem near_run (N : Near) (E : Even O n) :
    |∑ j ∈ range n, noiseChance (b + O j) - ∑ j ∈ range n, blur model (b + O j)| ≤ 192 / 10 ^ 25 := by
  rw [← sum_sub_distrib]
  exact N ℕ (range n) (fun j => b + O j) (by rw [card_range]; exact E.short) E.apart

theorem got_both (T : Tails) (N : Near) (S : Smooth) (A : Average) (E : Even O 2944) (h : 2940000000 ≤ b)
    (h' : b ≤ 91022289016) :
    |got b O 2944 - main b O 2944 * (1 + poly avg (b / natScale))| ≤ 251 / 10 ^ 17 * main b O 2944 + 192 / 10 ^ 25 := by
  have a := near_run (b := b) N E
  have c := mul_le_mul_of_nonneg_left (curved_full A E (nats h h' (by push_cast; linarith [nat_pos])
    (by push_cast; linarith [nat_lo]))) (front_pos T).le
  rw [← abs_of_pos (front_pos T), ← abs_mul, abs_of_pos (front_pos T)] at c
  have d : |∑ j ∈ range 2944, blur model (b + O j) - base * lift * curved b O 2944| ≤ 25 / 10 ^ 16 * main b O 2944 := by
    rw [curved, main, weight, mul_sum, mul_sum, mul_sum, ← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j hj => ?_)
    have r := E.range (mem_range.1 hj)
    rw [← mul_assoc]
    exact (S (b + O j) (by omega)).1 (by omega)
  rw [abs_le] at a c d ⊢
  unfold got main at *
  constructor <;> linarith [a.1, a.2, c.1, c.2, d.1, d.2]

theorem got_upper (T : Tails) (N : Near) (S : Smooth) (A : Average) (H : Shape) (E : Even O 2944)
    (h : -19610000000 ≤ b) (h' : b ≤ 41394750467) : got b O 2944 ≤ main b O 2944 * (1 + 2 / 10 ^ 12) := by
  have a := (abs_le.1 (near_run (b := b) N E)).2
  have v : (b : ℝ) / natScale ∈ Set.Icc (-0.32 : ℝ) 0.6561 :=
    nats h h' (by push_cast; linarith [nat_lo]) (by push_cast; linarith [nat_lo])
  have c := (abs_le.1 (curved_full A E ⟨v.1, v.2.trans (by norm_num)⟩)).2
  have e := mul_le_mul_of_nonneg_right (H.2.2.1 _ v) (weight_nonneg (b := b) (O := O) (n := 2944))
  have f : curved b O 2944 ≤ (1 + 18 / 10 ^ 13) * weight b O 2944 := by
    linarith [weight_nonneg (b := b) (O := O) (n := 2944)]
  have g := mul_le_mul_of_nonneg_left f (front_pos T).le
  have d : ∑ j ∈ range 2944, blur model (b + O j) ≤
      base * lift * (curved b O 2944 - -(1 / 10 ^ 13) * weight b O 2944) := by
    rw [← curved_sub, mul_sum]
    refine sum_le_sum fun j hj => ?_
    have r := E.range (mem_range.1 hj)
    rw [← mul_assoc, sub_neg_eq_add]
    exact (S (b + O j) (by omega)).2.2 (by omega)
  have w := weight_lo T E (by norm_num) h'
  have p := main_nonneg (b := b) (O := O) (n := 2944) T
  unfold got main at *
  linarith

theorem got_lower (T : Tails) (N : Near) (S : Smooth) (A : Average) (E : Even O n) (hn : 2680 ≤ n)
    (h : 2771423214 ≤ b) (h' : b ≤ 41394750467) : main b O n * (1 - 1 / 10 ^ 12) ≤ got b O n := by
  have a := (abs_le.1 (near_run (b := b) N E)).1
  have g := mul_le_mul_of_nonneg_left (curved_short A E hn
    (nats h h' (by push_cast; linarith [nat_hi]) (by push_cast; linarith [nat_lo]))) (front_pos T).le
  have d : base * lift * (curved b O n - 1 / 10 ^ 13 * weight b O n) ≤ ∑ j ∈ range n, blur model (b + O j) := by
    rw [← curved_sub, mul_sum]
    refine sum_le_sum fun j hj => ?_
    have r := E.range (mem_range.1 hj)
    rw [← mul_assoc]
    exact (S (b + O j) (by omega)).2.1 (by omega)
  have w := weight_lo T E hn h'
  have p := main_nonneg (b := b) (O := O) (n := n) T
  unfold got main at *
  linarith

theorem got_start (T : Tails) (N : Near) (S : Smooth) (A : Average) (H : Shape) (E : Even O 2944)
    (h : 30025835243 ≤ b) (h' : b ≤ 41394750467) : main b O 2944 ≤ got b O 2944 := by
  have a := (abs_le.1 (got_both T N S A E (b := b) (by omega) (by omega))).1
  have p := main_nonneg (b := b) (O := O) (n := 2944) T
  have c := mul_le_mul_of_nonneg_left
    (H.2.1 _ (nats h h' (by push_cast; linarith [nat_hi]) (by push_cast; linarith [nat_lo]))) p
  have w : _ ≤ _ * main b O 2944 := weight_lo T E (by norm_num) h'
  linarith

theorem got_shift (T : Tails) (N : Near) (S : Smooth) (A : Average) (H : Shape) (E : Even O 2944)
    (h : 30025835243 ≤ b) (h' : b ≤ 41394750467) {s : ℤ} (lo : -49627538549 ≤ s) (hi : s ≤ 27083656253) :
    |got (b - s) O 2944 - exp (s / natScale) * got b O 2944| ≤
      (1306 / 10 ^ 17 + 3810 / 10 ^ 15 * |s / natScale|) * (exp (s / natScale) * got b O 2944) := by
  have a := got_both T N S A E (b := b - s) (by omega) (by omega)
  have c := mul_le_mul_of_nonneg_left (got_both T N S A E (b := b) (by omega) (by omega)) (exp_pos (s / natScale)).le
  have d := H.1 _ (nats (b := b - s) (lo := 2942178990) (hi := 91022289016) (by omega) (by omega)
      (by push_cast; linarith [nat_hi]) (by push_cast; linarith [nat_lo]))
    _ (nats h h' (by push_cast; linarith [nat_hi]) (by push_cast; linarith [nat_lo]))
  have e : ((b - s : ℤ) : ℝ) / natScale - b / natScale = -(s / natScale) := by push_cast; ring
  have small : |(s : ℝ) / natScale| ≤ 1 := abs_le.2
    (nats lo hi (by push_cast; linarith [nat_lo]) (by push_cast; linarith [nat_lo]))
  have back := (abs_le.1 (abs_exp_sub_one_le (x := -(s / natScale)) (by rwa [abs_neg]))).2
  have one : exp (s / natScale) * exp (-(s / natScale)) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
  have w := mul_le_mul_of_nonneg_left (weight_lo T E (by norm_num) h') (exp_pos (s / natScale)).le
  have start := mul_le_mul_of_nonneg_left (got_start T N S A H E h h') (exp_pos (s / natScale)).le
  have p := mul_nonneg (exp_pos (s / natScale)).le (main_nonneg (b := b) (O := O) (n := 2944) T)
  rw [e, abs_neg] at d
  rw [abs_neg] at back
  rw [main_shift] at a
  rw [← abs_of_pos (exp_pos (s / natScale)), ← abs_mul, abs_of_pos (exp_pos (s / natScale)), mul_sub, ← mul_assoc, mul_add (exp _),
    mul_left_comm] at c
  rw [mul_left_comm (exp _) (4 / 10 ^ 15), ← main] at w
  have t0 := abs_nonneg ((s : ℝ) / natScale)
  have u := mul_le_mul_of_nonneg_left (by linarith : exp (-(s / natScale)) ≤ 1 + 2 * |s / natScale|) (exp_pos (s / natScale)).le
  have x := mul_le_mul_of_nonneg_right w t0
  have y := mul_le_mul_of_nonneg_left d p
  rw [← abs_of_nonneg p, ← abs_mul, abs_of_nonneg p] at y
  have z := mul_le_mul_of_nonneg_left start (by positivity : 0 ≤ 1306 / 10 ^ 17 + 3810 / 10 ^ 15 * |(s : ℝ) / natScale|)
  have q := mul_nonneg p t0
  refine le_trans ?_ z
  rw [one] at u
  generalize exp (s / natScale) * main b O 2944 = M at *
  rw [abs_le] at a c y ⊢
  constructor <;> linarith [a.1, a.2, c.1, c.2, y.1, y.2]

def Covers (l : ℕ) (a : ℤ) (O : ℕ → ℤ) : Prop := ∀ f : ℤ → ℝ,
  ∑ i, (if signingPlan.accepts l i = true then f (signingPlan.arg l i) else 0) = ∑ j ∈ range 2944, f (a + O j)
def share : ℝ := 1 / 2 ^ signingPlan.maskBits
theorem share_pos : 0 < share := one_div_pos.2 (pow_pos two_pos _)

variable {l : ℕ} {a : ℤ}
theorem acc_run (R : Covers l a O) (s : ℤ) : TestPlan.acceptedSum signingPlan noiseChance (TestPlan.uniformWeight _) l s = share * got (a - s) O 2944 := by
  rw [got, mul_sum]
  exact (R fun x => share * noiseChance (x - s)).trans (sum_congr rfl fun j _ => by rw [add_sub_right_comm])
theorem start_run (R : Covers l a O) : TestPlan.acceptedMass signingPlan noiseChance l = share * got a O 2944 := by
  rw [TestPlan.acceptedMass, acc_run R, sub_zero]
theorem cut_run (R : Covers l a O) (s k : ℤ) (g : ℤ → ℝ) :
    ∑ i, (if signingPlan.accepts l i = true ∧ k ≤ signingPlan.arg l i - s then g (signingPlan.arg l i - s) else 0) =
      ∑ j ∈ range 2944, if k ≤ a - s + O j then g (a - s + O j) else 0 := by
  simp only [ite_and]
  exact (R fun x => if k ≤ x - s then g (x - s) else 0).trans (sum_congr rfl fun j _ => by rw [add_sub_right_comm])
theorem ref_run (R : Covers l a O) (s k : ℤ) : refSum signingPlan (1 / natScale) l s k =
    ∑ j ∈ range 2944, if k ≤ a - s + O j then share * exp (-(((a - s + O j : ℤ) : ℝ) / natScale)) else 0 := by
  rw [← cut_run R s k fun x => share * exp (-((x : ℝ) / natScale))]
  simp only [refSum, Int.cast_sub, one_div_mul_eq_div, share]
theorem ref_start (R : Covers l a O) (E : Even O 2944) (h : 30025835243 ≤ a) :
    refSum signingPlan (1 / natScale) l 0 signingPlan.low = share * weight a O 2944 := by
  rw [ref_run R, weight, mul_sum, sub_zero]
  refine sum_congr rfl fun j hj => if_pos ?_
  have r := E.range (mem_range.1 hj)
  show ((29940457355 : ℕ) : ℤ) ≤ _
  omega

theorem tail_run (z : ∀ j < 2944, |4096 * O j - j * P4| ≤ 16384) (z0 : O 0 = 0) (h : -19601644915 ≤ b)
    (h' : b ≤ 41394750467) : ∃ (c : ℤ) (P : ℕ → ℤ) (n : ℕ), Even P n ∧ 2680 ≤ n ∧ 2771423214 ≤ c ∧ c ≤ 41394750467 ∧
      ∀ g : ℤ → ℝ, ∑ j ∈ range 2944, (if 2771423214 ≤ b + O j then g (b + O j) else 0) = ∑ j ∈ range n, g (c + P j) := by
  simp only [tt_int, abs_le] at z
  have w : 2771423214 ≤ b + O 263 := by have := z 263 (by norm_num); omega
  have ex : ∃ j, 2771423214 ≤ b + O j := ⟨263, w⟩
  have le := Nat.find_min' ex w
  have top := Nat.find_spec ex
  have less := fun j => Nat.find_min ex (m := j)
  generalize Nat.find ex = k at le top less
  have zk := z k (by omega)
  refine ⟨b + O k, fun j => O (k + j) - O k, 2944 - k, ⟨by omega, by simp, fun j hj => ?_⟩, by omega, top, ?_, fun g => ?_⟩
  · have := z (k + j) (by omega)
    rw [tt_int, abs_le]; push_cast at this; omega
  · rcases k with _ | k
    · omega
    · have := less k (by omega)
      have := z k (by omega)
      push_cast at zk; omega
  · rw [show range 2944 = range (k + (2944 - k)) by congr 1; omega, sum_range_add,
      sum_eq_zero fun j hj => if_neg (less j (mem_range.1 hj)), zero_add]
    refine sum_congr rfl fun j hj => ?_
    have := z (k + j) (by have := mem_range.1 hj; omega)
    rw [if_pos (by push_cast at this; rcases j with _ | j <;> [exact top; (push_cast at this; omega)]), add_add_sub_cancel]

theorem kept_run (T : Tails) (N : Near) (S : Smooth) (A : Average) (R : Covers l a O)
    (z : ∀ j < 2944, |4096 * O j - j * P4| ≤ 16384) (z0 : O 0 = 0) (h : 30025835243 ≤ a) (h' : a ≤ 41394750467)
    {s : ℤ} (lo : 0 ≤ s) (hi : s ≤ 49627480158) :
    scale * (1 - 3682 / 10 ^ 15) * refSum signingPlan (1 / natScale) l s signingPlan.floor ≤
      keptSum signingPlan noiseChance (TestPlan.uniformWeight _) l s signingPlan.floor := by
  obtain ⟨c, P, n, E, hn, c1, c2, e⟩ := tail_run (b := a - s) z z0 (by omega) (by omega)
  have e1 : refSum signingPlan (1 / natScale) l s signingPlan.floor = share * weight c P n := by
    rw [ref_run R, weight, mul_sum]
    exact e fun x => share * exp (-((x : ℝ) / natScale))
  have e2 : keptSum signingPlan noiseChance (TestPlan.uniformWeight _) l s signingPlan.floor = share * got c P n := by
    rw [got, mul_sum]
    exact (cut_run R s _ fun x => share * noiseChance x).trans (e fun x => share * noiseChance x)
  have g := mul_le_mul_of_nonneg_left (got_lower T N S A E hn c1 c2) share_pos.le
  have p := mul_nonneg share_pos.le (main_nonneg (b := c) (O := P) (n := n) T)
  rw [e1, e2, scale]
  unfold main at g p
  linarith

theorem windows_of : Tails → Near → Smooth → Run → Average → Shape → Windows noiseChance scale := by
  intro T N S R A H
  have even {O : ℕ → ℤ} (z0 : O 0 = 0) (z : ∀ j < 2944, |4096 * O j - j * P4| ≤ 16384) : Win.Even O 2944 :=
    ⟨le_rfl, z0, fun j hj => (z j hj).trans (by norm_num)⟩
  refine ⟨scale_ok T, fun l hl s lo hi => ?_, fun l hl => ?_, fun l hl => ?_, fun l hl s lo hi => ?_,
    fun l hl s lo hi => ?_⟩ <;> obtain ⟨a, O, h, h', z0, z, C⟩ := R l hl <;> have E := even z0 z
  · rw [entry5, le_div_iff₀ nat_pos] at lo
    rw [entry6, div_le_div_iff_of_pos_right nat_pos] at hi
    have lo' : ((-49627538549 : ℤ) : ℝ) ≤ s := by push_cast; linarith [nat_hi]
    have g := mul_le_mul_of_nonneg_left
      (got_shift T N S A H E h h' (Int.cast_le.1 lo') (by exact_mod_cast hi)) share_pos.le
    rw [← abs_of_pos share_pos, ← abs_mul, abs_of_pos share_pos] at g
    rw [entry3, entry4, acc_run C, start_run C]
    rw [mul_left_comm (exp _) share, ← mul_sub, mul_left_comm _ share]
    exact g
  · have g := mul_le_mul_of_nonneg_left (got_start T N S A H E h h') share_pos.le
    have p := mul_nonneg share_pos.le (main_nonneg (b := a) (O := O) (n := 2944) T)
    rw [entry8, start_run C, ref_start C E h, scale]
    unfold main at g p
    linarith
  · have g := mul_le_mul_of_nonneg_left (got_upper T N S A H E (b := a) (by omega) h') share_pos.le
    have p := mul_nonneg share_pos.le (main_nonneg (b := a) (O := O) (n := 2944) T)
    rw [entry9, start_run C, ref_start C E h, scale]
    unfold main at g p
    linarith
  · rw [entry11] at hi
    rw [entry10]
    exact kept_run T N S A C z z0 h h' lo (by exact_mod_cast hi)
  · rw [entry11] at hi
    have hi' : s ≤ 49627480158 := by exact_mod_cast hi
    have g := mul_le_mul_of_nonneg_left (got_upper T N S A H E (b := a - s) (by omega) (by omega)) share_pos.le
    have p := mul_nonneg share_pos.le (main_nonneg (b := a - s) (O := O) (n := 2944) T)
    rw [main_shift] at g p
    rw [entry12, acc_run C, ref_start C E h, scale]
    unfold main at g p
    linarith
end Graupel.Lopsided.Win
