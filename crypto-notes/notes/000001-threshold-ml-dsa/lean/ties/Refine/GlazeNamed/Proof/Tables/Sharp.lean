import Refine.GlazeNamed.Proof.Tables.Invert
import Refine.GlazeNamed.Proof.Tables.Laws
import Refine.GlazeNamed.Proof.Tables.CheckNormal
import Refine.GlazeNamed.Proof.Tables.CheckHigh
import Refine.GlazeNamed.Proof.Tables.CheckLow
import Refine.Glaze.Proof.Pins.Shells
/-! # The normal value and the radius invert their laws -/
noncomputable section
namespace Refine.Glaze
open Aeneas Aeneas.Std Rust glaze Real Set ProbabilityTheory _root_.Glaze _root_.Glaze.Game
open _root_.Refine.Mldsa (read)
open _root_.Pingo.Scores.Proof (chiTotal chiTotal_pos)
namespace Tb

theorem at_marks : at' (fineNormal.getD 0 []) (-2) = 0 ∧ 17 ≤ at' (fineNormal.getD 7 []) 2 ∧
    at' (fineHigh.getD 0 []) (-2) = at' (fineLow.getD 0 []) (-2) ∧ 17 ≤ at' (fineHigh.getD 7 []) 2 ∧ at' (fineLow.getD 7 []) 2 ≤ 16 ∧
    |slope 1 (fineHigh.getD 0 []) (-2) - slope (-1) (fineLow.getD 0 []) (-2)| ≤ 1 / 2 ^ 100 * slope 1 (fineHigh.getD 0 []) (-2) := by
  have m := marks
  simp only [monos_eq, ders_eq, decide_eq_true_eq] at m
  obtain ⟨a, b, c, d, e, f⟩ := m
  have lo (σ r) := at_ends (σ := σ) r (-2)
  have hi (r) := (at_ends (σ := 1) r 2).1
  have b := (Int.cast_le (R := ℝ)).2 b; have d := (Int.cast_le (R := ℝ)).2 d
  have e := (Int.cast_le (R := ℝ)).2 e; have f := (Int.cast_le (R := ℝ)).2 f
  push_cast at lo hi b d e f
  rw [(lo 1 _).1, (lo 1 _).1, (lo 1 _).1, (lo 1 _).2, (lo (-1) _).2, hi, hi, hi, a, c]
  generalize (value (-2) (der (mono (fineHigh.getD 0 []))) : ℝ) = x at *
  generalize (value (-2) (der (mono (fineLow.getD 0 []))) : ℝ) = y at *
  have := le_abs_self (x + y); have := neg_abs_le (x + y)
  push_cast
  refine ⟨by simp, by linarith, rfl, by linarith, by linarith, ?_⟩
  rw [abs_le]; constructor <;> linarith

variable {radial : Bool} {σ : ℤ} {N : ℝ}
/-- The program's value has the tail c' within 2^-82 + 2^-85, for each c' near the chance p / 2^192. -/
theorem inverts (hσ : σ * σ = 1) (hN : 0 < N) {r Q rows} (h : Fine radial σ r) (t : Tail radial σ N Q) (f : Fits rows r)
    (last : 0 ≤ Q (at' (r.getD 7 []) 2) ∧ Q (at' (r.getD 7 []) 2) ≤ 32 * dens radial N (at' (r.getD 7 []) 2))
    (hκ : |first radial σ N r - 1| ≤ 1 / 2 ^ 91) {p : ℕ} (h1 : 2 ^ 64 ≤ p) (h2 : p ≤ 2 ^ 191) {c' : ℝ}
    (hc : |c' - p / 2 ^ 192| ≤ 1 / 2 ^ 100 * ((p : ℝ) / 2 ^ 192)) :
    ∃ y : ℝ, |Normal.invert rows p / 2 ^ 112 - y| ≤ 1 / 2 ^ 82 ∧ Q (y + σ * (1 / 2 ^ 85)) < c' ∧ c' < Q (y + σ * -(1 / 2 ^ 85)) := by
  obtain ⟨i, hi, w, hw, e, n⟩ := invert_near f h1 h2
  obtain ⟨a, b⟩ := (curve hσ hN h t last).2 i (by omega) w hw
  obtain ⟨⟨-, -, c, d, -⟩, -⟩ := piece_spec hσ hN (h.1 i (by omega)) (by omega) hw
  have p1 : (2 : ℝ) ^ 64 ≤ p := by exact_mod_cast h1
  rw [e] at a b
  exact ⟨_, n, close hσ hN t c d hκ (by linarith) hc a b⟩
theorem near_round (x : ℤ) (s : ℕ) (hs : 1 ≤ s) : |(roundedUp x s : ℝ) - x / 2 ^ s| ≤ 1 / 2 := by
  have h : |(2 : ℝ) ^ s * roundedUp x s - x| ≤ 2 ^ (s - 1) := by exact_mod_cast roundedUp_near x s hs
  have e : (2 : ℝ) ^ s = 2 ^ (s - 1) * 2 := by rw [← pow_succ]; congr 1; omega
  have p : (0 : ℝ) < 2 ^ s := by positivity
  rw [show (roundedUp x s : ℝ) - x / 2 ^ s = (2 ^ s * roundedUp x s - x) / 2 ^ s by field_simp, abs_div, abs_of_pos p, div_le_iff₀ p]
  linarith

theorem normal_near {p : ℕ} (h1 : 2 ^ 64 ≤ p) (h2 : p ≤ 2 ^ 191) : |(roundedUp (Normal.invert tables.NORMAL p) 32 : ℝ) / 2 ^ 80 -
    sInf {z | 1 - (p : ℝ) / 2 ^ 192 ≤ (gaussianReal 0 1).real (Iic z)}| ≤ 2⁻¹ ^ 78 := by
  have N : 0 < √(2 * π) := by positivity
  obtain ⟨m0, m1, -⟩ := at_marks
  have last := And.intro (below_le (gaussianReal 0 1) (at' (fineNormal.getD 7 []) 2)) ((upper_le N normal_tail (below_lim _) m1).trans
    (le_mul_of_one_le_left (dens_pos N (by linarith)).le (show (1 : ℝ) ≤ 32 by norm_num)))
  obtain ⟨k0, c⟩ := curve rfl N normal_fine normal_tail last
  have k := abs_le.1 (c 0 (by omega) _ ends.1).1
  rw [m0, normal_zero, fall_first] at k
  obtain ⟨y, a, b, c⟩ := inverts rfl N normal_fine normal_tail normal_fits last (by rw [abs_le]; constructor <;> linarith) h1 h2
    (c' := p / 2 ^ 192) (by rw [sub_self, abs_zero]; positivity)
  push_cast at b c
  have q := abs_le.1 (quantile_near (below_mono (gaussianReal 0 1)) (c := 1 - p / 2 ^ 192) (y := y) (ε := 1 / 2 ^ 85)
    (by rw [one_mul, ← sub_eq_add_neg] at c; linarith) (by rw [one_mul] at b; linarith))
  have := abs_le.1 a; have := abs_le.1 (near_round (Normal.invert tables.NORMAL p) 32 (by omega))
  rw [abs_le]; constructor <;> linarith

theorem radius_last : (0 ≤ 1 - (chiLaw 257).real (Iic (at' (fineHigh.getD 7 []) 2)) ∧ 1 - (chiLaw 257).real (Iic (at' (fineHigh.getD 7 []) 2)) ≤
    32 * dens true (chiTotal 257) (at' (fineHigh.getD 7 []) 2)) ∧ 0 ≤ (chiLaw 257).real (Iic (at' (fineLow.getD 7 []) 2)) ∧
    (chiLaw 257).real (Iic (at' (fineLow.getD 7 []) 2)) ≤ 32 * dens true (chiTotal 257) (at' (fineLow.getD 7 []) 2) := by
  have N := chiTotal_pos (n := 257) (by norm_num)
  have := chiLaw_prob (n := 257) (by norm_num)
  obtain ⟨-, -, -, m1, m2, -⟩ := at_marks
  have := (piece_spec rfl N (low_fine.1 7 (by omega)) (by omega) ends.2).1.2.2.2.1 rfl
  exact ⟨⟨below_le _ _, (upper_le N chi_high (below_lim _) m1).trans (le_mul_of_one_le_left (dens_pos N (by linarith)).le (by norm_num))⟩,
    MeasureTheory.measureReal_nonneg, chi_small (by linarith) m2⟩
theorem radius_first : |first true 1 (chiTotal 257) fineHigh - 1| ≤ 1 / 2 ^ 91 ∧ |first true (-1) (chiTotal 257) fineLow - 1| ≤ 1 / 2 ^ 91 := by
  have N := chiTotal_pos (n := 257) (by norm_num)
  obtain ⟨-, -, m0, -, -, m⟩ := at_marks
  obtain ⟨k0, c⟩ := curve rfl N high_fine chi_high radius_last.1
  obtain ⟨l0, d⟩ := curve rfl N low_fine chi_low radius_last.2
  have k := abs_le.1 (c 0 (by omega) _ ends.1).1
  have l := abs_le.1 (d 0 (by omega) _ ends.1).1
  rw [fall_first, m0] at k
  rw [fall_first] at l
  have f := (piece_spec rfl N (low_fine.1 0 (by omega)) (by omega) ends.1).1.2.2.2.2
  have g := div_pos f (mul_pos (rate_pos 0) (fall_pos 0 (-2)))
  have r := mul_le_mul_of_nonneg_left m g.le
  rw [← abs_of_pos g, ← abs_mul, abs_of_pos g] at r
  have r : |first true 1 (chiTotal 257) fineHigh - first true (-1) (chiTotal 257) fineLow| ≤ 1 / 2 ^ 100 * first true 1 (chiTotal 257) fineHigh := by
    unfold first ratio
    rw [m0]
    refine le_of_eq_of_le (congrArg abs ?_) (r.trans_eq ?_) <;> ring
  have := abs_le.1 r
  constructor <;> rw [abs_le] <;> constructor <;> linarith
theorem level_eq (s : ℕ) (hs : s ≤ 63) : levelAt s = Normal.level s / 2 ^ 192 := by
  unfold levelAt Normal.level
  interval_cases s <;> norm_num
end Tb
open Tb

theorem sharp : Sharp := by
  refine ⟨fun f i x e k => ⟨_, firstKept_first (if_neg (by rw [e]; exact not_lt.2 k)), ?_⟩, fun s hs f i u e => ?_⟩
  · have k : 2 ^ 96 ≤ x.val % 2 ^ 191 := k
    have := abs_le.1 (normal_near (p := x.val % 2 ^ 191 + 1) (by omega) (by omega))
    rw [e, normalAt]
    split <;> rw [abs_le] <;> push_cast at * <;> constructor <;> linarith
  have N := chiTotal_pos (n := 257) (by norm_num)
  have := chiLaw_prob (n := 257) (by norm_num)
  obtain ⟨p1, p2, -⟩ := Nm.tail_eq s u hs u.isLt
  have p0 : (2 : ℝ) ^ 114 ≤ Nm.tail s u := by exact_mod_cast (Pn.inside s hs).2.trans (Pn.tail_in s u hs u.isLt).1
  have lv : Normal.level s ≤ Normal.level (s + 1) ∧ Normal.level (s + 1) ≤ 2 ^ 192 := by
    clear * - hs; revert s; decide +kernel
  rw [Nm.radius_tail, e, radiusAt, level_eq s hs.le, level_eq (s + 1) hs]
  obtain ⟨z, ez⟩ : ∃ z, z = (u.val * (Normal.level (s + 1) - Normal.level s) + (2 ^ 128 - 1)) / 2 ^ 128 := ⟨_, rfl⟩
  have z3 : z ≤ Normal.level (s + 1) - Normal.level s := by
    have := Nat.mul_le_mul_right (Normal.level (s + 1) - Normal.level s) u.isLt.le
    omega
  have z1 : ((u.val * (Normal.level (s + 1) - Normal.level s) : ℕ) : ℝ) ≤ z * 2 ^ 128 := by
    exact_mod_cast (by omega : u.val * (Normal.level (s + 1) - Normal.level s) ≤ z * 2 ^ 128)
  have z2 : (z : ℝ) * 2 ^ 128 ≤ (u.val * (Normal.level (s + 1) - Normal.level s) : ℕ) + 2 ^ 128 := by
    exact_mod_cast (by omega : z * 2 ^ 128 ≤ u.val * (Normal.level (s + 1) - Normal.level s) + 2 ^ 128)
  rw [Nat.cast_mul, Nat.cast_sub lv.1] at z1 z2
  generalize hc : (Normal.level s : ℝ) / 2 ^ 192 + u.val / 2 ^ 128 * (Normal.level (s + 1) / 2 ^ 192 - Normal.level s / 2 ^ 192) = c
  have r := abs_le.1 (near_round (Normal.invert (if s < 16 then tables.RADIUS_LOW else tables.RADIUS_HIGH) (Nm.tail s u)) 48 (by omega))
  by_cases h : s < 16
  · have t : (Nm.tail s u : ℝ) = Normal.level s + z := by rw [Nm.tail, if_pos h, ez]; push_cast; rfl
    rw [if_pos h] at r ⊢
    obtain ⟨y, a, b, d⟩ := inverts rfl N low_fine chi_low low_fits radius_last.2 radius_first.2 p1 p2 (c' := c)
      (by rw [abs_le]; constructor <;> linarith)
    push_cast at b d
    have q := abs_le.1 (quantile_near (below_mono (chiLaw 257)) (c := c) (y := y) (ε := 1 / 2 ^ 85)
      (by rwa [neg_one_mul, ← sub_eq_add_neg] at b) (by rw [neg_mul_neg, one_mul] at d; exact d.le))
    have := abs_le.1 a
    rw [abs_le]; constructor <;> linarith
  · have t : (Nm.tail s u : ℝ) = 2 ^ 192 - (Normal.level s + z) := by
      rw [Nm.tail, if_neg h, ← ez, Nat.cast_sub (by omega), Nat.cast_pow, Nat.cast_add]; rfl
    rw [if_neg h] at r ⊢
    obtain ⟨y, a, b, d⟩ := inverts rfl N high_fine chi_high high_fits radius_last.1 radius_first.1 p1 p2 (c' := 1 - c)
      (by rw [abs_le]; constructor <;> linarith)
    push_cast at b d
    have q := abs_le.1 (quantile_near (below_mono (chiLaw 257)) (c := c) (y := y) (ε := 1 / 2 ^ 85)
      (by rw [one_mul, ← sub_eq_add_neg] at d; linarith) (by rw [one_mul] at b; linarith))
    have := abs_le.1 a
    rw [abs_le]; constructor <;> linarith

end Refine.Glaze
