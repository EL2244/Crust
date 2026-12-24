import Model.Reject.Model
import Model.Smooth.ThetaNum
set_option linter.unusedSectionVars false
set_option exponentiation.threshold 500
namespace Rej.TestAux
open Lean.Grind Sig Sig.Exp Sig.Accept
open Sig.RealForm (isExp_exp isExpUnit_exp)
open Sig.Noise (mul_le_left mul_le_right mul_nonneg' mul_pos' accP p0 wV cE massE xU)
attribute [local instance] Semiring.natCast Ring.intCast
attribute [local irreducible] sumTo Noise.expE

theorem exp_neg_le (a b u w : Nat) (hb : 0 < b) (h1 : a ≤ b * 2 ^ 40)
    (h : Sm.negHi (2 ^ 400) 40 a b * w ≤ u * 2 ^ 400) : exp (-((a : ℝ) / (b : ℝ))) * (w : ℝ) ≤ (u : ℝ) := by
  have e := (Sm.enc_neg Sm.isExp (S := 2 ^ 400) (k := 40) (Nat.two_pow_pos _) hb h1).2
  have c := Noise.cast_le (K := ℝ) h
  rw [Noise.cast_mul, Noise.cast_mul] at c
  have p := Noise.cast_pos (K := ℝ) (Nat.two_pow_pos 400)
  have d := mul_le_right (Noise.cast_nonneg (K := ℝ) w) e
  generalize ((2 ^ 400 : Nat) : ℝ) = S at *
  apply Noise.le_of_mul_le p
  grind

theorem exp_pos_le (a b u : Nat) (hb : 0 < b) (h1 : a < b * 2 ^ 40)
    (h : Sm.posHi (2 ^ 400) 40 a b ≤ u * 2 ^ 400) : exp ((a : ℝ) / (b : ℝ)) ≤ (u : ℝ) := by
  have e := (Sm.enc_pos Sm.isExp (S := 2 ^ 400) (k := 40) (Nat.two_pow_pos _) hb h1).2
  have c := Noise.cast_le (K := ℝ) h
  rw [Noise.cast_mul] at c
  have p := Noise.cast_pos (K := ℝ) (Nat.two_pow_pos 400)
  generalize ((2 ^ 400 : Nat) : ℝ) = S at *
  apply Noise.le_of_mul_le p
  grind

theorem num_low : exp (-(134334 / 1000)) * 607 ≤ 3 / 10 ^ 56 := by
  have h := exp_neg_le 134334 1000 3 60700000000000000000000000000000000000000000000000000000000 (by decide) (by decide +kernel) (by decide +kernel)
  rw [Noise.cast_lit 134334, Noise.cast_lit 1000, Noise.cast_lit 3,
    Noise.cast_lit 60700000000000000000000000000000000000000000000000000000000] at h
  grind

theorem num_W : 101076 / 100000 * exp (-(823762 / 10000)) ≤ 172 * (986 / 10 ^ 41) := by
  have h := exp_neg_le 823762 10000 169592 101076000000000000000000000000000000000000 (by decide) (by decide +kernel) (by decide +kernel)
  rw [Noise.cast_lit 823762, Noise.cast_lit 10000, Noise.cast_lit 169592,
    Noise.cast_lit 101076000000000000000000000000000000000000] at h
  grind

theorem num_H : 101076 / 100000 * exp (-(419248 / 10000)) ≤ 86 * (74 / 10 ^ 22) := by
  have h := exp_neg_le 419248 10000 6364 10107600000000000000000 (by decide) (by decide +kernel) (by decide +kernel)
  rw [Noise.cast_lit 419248, Noise.cast_lit 10000, Noise.cast_lit 6364, Noise.cast_lit 10107600000000000000000] at h
  grind

theorem num_m1 : exp (4064 / 100) ≤ 447 * 10 ^ 15 := by
  have h := exp_pos_le 4064 100 447000000000000000 (by decide) (by decide +kernel) (by decide +kernel)
  rw [Noise.cast_lit 4064, Noise.cast_lit 100, Noise.cast_lit 447000000000000000] at h
  grind

theorem num_m2 : exp 32 ≤ 10 ^ 14 := by
  have h := exp_pos_le 32 1 100000000000000 (by decide) (by decide +kernel) (by decide +kernel)
  rw [Noise.cast_lit 32, Noise.cast_one, Noise.cast_lit 100000000000000] at h
  rw [show (32 : ℝ) = 32 / 1 by grind]
  grind

theorem two_pow_le_exp (m : Nat) : (2 : ℝ) ^ m ≤ exp (m : ℝ) := by
  have a := add_one_le_exp 1
  have b := Sm.pow_le_pow_left' (a := (2 : ℝ)) (b := exp 1) (by grind) (by grind) m
  rwa [← exp_nat_mul, Semiring.mul_one] at b

theorem exp_near {x y a : ℝ} (h : x - y ≤ a) : exp x * (1 - a) ≤ exp y := by
  have e : exp y = exp x * exp (y - x) := by rw [← exp_add]; congr 1; grind
  have b := add_one_le_exp (y - x)
  rw [e]
  exact mul_le_left (Std.le_of_lt (exp_pos x)) (by grind)

def off (v : Int) : Int := (v + 1 - 1341888974713) % 𝐏 % 137438953472

theorem off_le {v t : Int} (h : InV small v t) : 1341888974713 + off v ≤ t := by
  obtain ⟨j, r', hj, ⟨h1, h2, h3⟩, hr, ht⟩ := (inV_iff_image small v t).1 h
  unfold admDn admUp cellHi cellLo small at *
  unfold InCell at hr
  unfold off
  simp only at h1 h3
  have a : (v - min (2 ^ 37 * (j : Int) + 2 ^ 37) 𝐏 + 1) % 𝐏 ≤ t := by omega
  have b : (v - min (2 ^ 37 * (j : Int) + 2 ^ 37) 𝐏 + 1) % 𝐏 - 1341888974713
        = (v + 1 - 1341888974713) % 𝐏 - min (2 ^ 37 * (j : Int) + 2 ^ 37) 𝐏 ∨
      (v - min (2 ^ 37 * (j : Int) + 2 ^ 37) 𝐏 + 1) % 𝐏 - 1341888974713
        = (v + 1 - 1341888974713) % 𝐏 - min (2 ^ 37 * (j : Int) + 2 ^ 37) 𝐏 + 𝐏 := by
    clear a ht h2 h3 hr
    have : 0 < min (2 ^ 37 * (j : Int) + 2 ^ 37) 𝐏 ∧ min (2 ^ 37 * (j : Int) + 2 ^ 37) 𝐏 ≤ 𝐏 := by omega
    generalize min (2 ^ 37 * (j : Int) + 2 ^ 37) 𝐏 = hi at *
    omega
  have s0 : 0 ≤ (v + 1 - 1341888974713) % 𝐏 ∧ (v + 1 - 1341888974713) % 𝐏 < 𝐏 := by omega
  clear ht h2 h3 hr
  generalize (v - min (2 ^ 37 * (j : Int) + 2 ^ 37) 𝐏 + 1) % 𝐏 = dn at *
  generalize (v + 1 - 1341888974713) % 𝐏 = s at *
  omega

theorem off_range (v : Int) : 0 ≤ off v ∧ off v < 137438953472 := by unfold off; omega

theorem count_le (a b : Int) (M : Nat) :
    sumTo M (fun t => (iv (a ≤ (t : Int) ∧ (t : Int) < b) : ℝ)) ≤ (((min (M : Int) b - a).toNat : Nat) : ℝ) := by
  induction M with
  | zero => rw [sumTo_zero]; exact Noise.cast_nonneg _
  | succ M ih =>
    rw [sumTo_succ]
    by_cases c : a ≤ (M : Int) ∧ (M : Int) < b
    · rw [iv_true c, show (min ((M + 1 : Nat) : Int) b - a).toNat = (min (M : Int) b - a).toNat + 1 by omega,
        Noise.cast_add, Noise.cast_one]
      grind
    · have := Noise.cast_le (K := ℝ) (show (min (M : Int) b - a).toNat ≤ (min ((M + 1 : Nat) : Int) b - a).toNat by omega)
      rw [iv_false c]; grind

noncomputable def lam : ℝ := exp (-xU)
theorem hl : Noise.IsExpUnit lam := isExpUnit_exp
noncomputable def th (n : Int) : ℝ := (n : ℝ) / (6 * 472433829120)
theorem lam_zpow (n : Int) : lam ^ (-n) = exp (th n) := isExp_exp.unit_zpow n
theorem lam_nat (j : Nat) : lam ^ j = exp (-(j : ℝ) / 2834602974720) := isExp_exp.unit_pow j

theorem deficit (v : Int) {n o : Int} (ho : ∀ t, InV small v t → 1341888974713 + o ≤ t)
    (h1 : -2488824874892 ≤ n) (h2 : n ≤ 4000000000000) :
    (1 - 1746 / 10 ^ 16) * (p0 small lam v * exp (th n))
      - cE lam * exp (-1341888974713 / 2834602974720) * exp (th n) * (((n - 1333299040121 - o).toNat : Nat) : ℝ)
      ≤ accP small n v := by
  have cp := Noise.cE_pos hl
  have zp := exp_pos (th n)
  have wl : small.wlo = 1341888974713 := rfl
  have wh : small.whi = 10705314658420 := rfl
  have gz : ∀ t : Int, ¬ (0 ≤ t ∧ t < (𝐏ₙ : Nat)) → wV small lam v t * iv (n + 8589934592 ≤ t) = 0 := fun t ht => by
    rw [Noise.wV_zero lam small v t ht, Semiring.zero_mul]
  unfold accP
  rw [Noise.expE_sum]
  have a : sumTo (𝛀 + 4 * 𝐉) (fun j => (1 - 1746 / 10 ^ 16) * cE lam * exp (th n)
        * (wV small lam v (n + j) * iv (n + 8589934592 ≤ n + (j : Int)))) ≤
      sumTo (𝛀 + 4 * 𝐉) (fun j => (massE j : ℝ) * iv (InV small v ((n + j) % 𝐏))) := by
    apply sumTo_le; intro j hj
    have e : (iv (InV small v ((n + j) % 𝐏)) : ℝ) = iv (InV small v (n + j)) := by
      unfold iv; simp only [Noise.no_wrap small v (n := n) (by omega) (by omega) hj]
    have m0 : (0 : ℝ) ≤ massE j := Noise.expE_le (G := fun _ => (0 : ℝ)) (fun _ => Noise.iv_nonneg _) |> fun h => by
      rwa [Noise.expE_const] at h
    rw [e]
    by_cases c : InV small v (n + j) ∧ 8589934592 ≤ j
    · have w := inV_window small v _ c.1
      unfold InWindow at w
      have t := Noise.term_eq hl small v n j
      have m := Noise.massE_lower_tight hl (j := j) (by omega) (by omega)
      rw [lam_zpow, iv_true c.1] at t
      rw [iv_true c.1, iv_true (show n + 8589934592 ≤ n + (j : Int) by omega)]
      rw [Semiring.mul_one] at t
      rw [Semiring.mul_one, Semiring.mul_one, Semiring.mul_assoc, ← t, Semiring.mul_assoc]
      exact m
    · have z : wV small lam v (n + j) * iv (n + 8589934592 ≤ n + (j : Int)) = 0 := by
        by_cases d : InV small v (n + j)
        · rw [iv_false (show ¬ n + 8589934592 ≤ n + (j : Int) from fun k => c ⟨d, by omega⟩), Semiring.mul_zero]
        · unfold wV; rw [iv_false d, Semiring.zero_mul, Semiring.zero_mul]
      rw [z, Semiring.mul_zero]
      exact mul_nonneg' m0 (Noise.iv_nonneg _)
  rw [sumTo_mul_left, Noise.reindex _ 𝐏ₙ n (fun t => wV small lam v t * iv (n + 8589934592 ≤ t)) gz] at a
  have b : sumTo 𝐏ₙ (fun t => wV small lam v t) ≤ sumTo 𝐏ₙ (fun t =>
      wV small lam v t * iv (n + 8589934592 ≤ (t : Int)) * iv (n ≤ t ∧ (t : Int) < n + (𝛀 + 4 * 𝐉 : Nat))
      + exp (-1341888974713 / 2834602974720) * iv (1341888974713 + o ≤ (t : Int) ∧ (t : Int) < n + 8589934592)) := by
    apply sumTo_le; intro t _
    have ep := exp_pos (-1341888974713 / 2834602974720)
    by_cases c : InV small v t
    · have w := inV_window small v _ c
      have w' := ho _ c
      unfold InWindow at w
      by_cases d : n + 8589934592 ≤ (t : Int)
      · rw [iv_true d, iv_true (show n ≤ t ∧ (t : Int) < n + (𝛀 + 4 * 𝐉 : Nat) by omega)]
        have := mul_nonneg' (Std.le_of_lt ep) (Noise.iv_nonneg (K := ℝ) (1341888974713 + o ≤ (t : Int) ∧ (t : Int) < n + 8589934592))
        grind
      · rw [iv_false d, iv_true (show 1341888974713 + o ≤ (t : Int) ∧ (t : Int) < n + 8589934592 by omega)]
        have k : (1341888974713 : ℝ) ≤ (t : ℝ) := by
          have := Noise.cast_le (K := ℝ) (show 1341888974713 ≤ t by omega)
          rwa [Noise.cast_lit 1341888974713] at this
        have := exp_le_exp (show -(t : ℝ) / 2834602974720 ≤ -1341888974713 / 2834602974720 by grind)
        unfold wV
        rw [iv_true c, Int.toNat_natCast, lam_nat]
        grind
    · have := mul_nonneg' (Std.le_of_lt ep) (Noise.iv_nonneg (K := ℝ) (1341888974713 + o ≤ (t : Int) ∧ (t : Int) < n + 8589934592))
      unfold wV
      rw [iv_false c]
      grind
  rw [sumTo_add, sumTo_mul_left] at b
  have c1 := count_le (1341888974713 + o) (n + 8589934592) 𝐏ₙ
  have c2 := Noise.cast_le (K := ℝ) (show (min ((𝐏ₙ : Nat) : Int) (n + 8589934592) - (1341888974713 + o)).toNat
    ≤ (n - 1333299040121 - o).toNat by omega)
  have ep := exp_pos (-1341888974713 / 2834602974720)
  have c3 := mul_le_left (Std.le_of_lt ep) (Std.le_trans c1 c2)
  have c0 := mul_nonneg' (Std.le_of_lt ep) (Noise.cast_nonneg (K := ℝ) (n - 1333299040121 - o).toNat)
  have cz := mul_pos' cp zp
  have d1 := mul_le_left (Std.le_of_lt cz) (show sumTo 𝐏ₙ (fun t => wV small lam v t) ≤ _ from Std.le_trans b
    (OrderedAdd.add_le_add (Std.le_refl _) c3))
  have d2 := mul_nonneg' (Std.le_of_lt cz) c0
  rw [Noise.p0_eq]
  generalize sumTo 𝐏ₙ (fun t => wV small lam v t) = S1 at *
  generalize sumTo 𝐏ₙ (fun t : Nat => wV small lam v t * iv (n + 8589934592 ≤ (t : Int)) * iv (n ≤ t ∧ (t : Int) < n + (𝛀 + 4 * 𝐉 : Nat))) = S2 at *
  generalize sumTo (𝛀 + 4 * 𝐉) _ = S3 at *
  generalize (((n - 1333299040121 - o).toNat : Nat) : ℝ) = C at *
  generalize exp (-1341888974713 / 2834602974720) = W at *
  generalize exp (th n) = Z at *
  generalize cE lam = c at *
  grind

theorem acc_upper (v : Int) {n : Int} (h1 : -5000000000000 ≤ n) (h2 : n ≤ 4500000000000) :
    accP small n v ≤ (1 + 165 / 10 ^ 15) * (p0 small lam v * exp (th n)) := by
  have cp := Noise.cE_pos hl
  have wl : small.wlo = 1341888974713 := rfl
  have wh : small.whi = 10705314658420 := rfl
  have := Noise.accept_upper_gen hl small v (n := n) (c := (1 + 165 / 10 ^ 15) * cE lam) (mul_nonneg' (by grind) (by grind))
    (fun j => by rw [Semiring.mul_assoc]; exact Noise.massE_upper_tight hl j) (by omega) (by omega)
  rw [lam_zpow] at this
  rw [Noise.p0_eq]; grind

theorem th_zero : exp (th 0) = 1 := by
  rw [th, Ring.intCast_zero, show (0 : ℝ) / (6 * 472433829120) = 0 by grind, exp_zero]

theorem p_near (v : Int) : (1 - 1746 / 10 ^ 16) * p0 small lam v ≤ accP small 0 v ∧
    accP small 0 v ≤ (1 + 165 / 10 ^ 15) * p0 small lam v := by
  have a := deficit v (n := 0) (o := 0) (fun t h => by have := (inV_window small v t h).1; have : small.wlo = 1341888974713 := rfl; omega)
    (by omega) (by omega)
  have b := acc_upper v (n := 0) (by omega) (by omega)
  rw [show ((0 : Int) - 1333299040121 - 0).toNat = 0 from rfl, Noise.cast_zero, th_zero] at a
  rw [th_zero] at b
  constructor <;> grind

theorem p_range (v : Int) : 1 / 2 ≤ (accP small 0 v : ℝ) ∧ (accP small 0 v : ℝ) ≤ 607 / 1000 := by
  have a := p_near v
  have b := (Noise.p0_range hl v).1
  constructor <;> grind

end Rej.TestAux
