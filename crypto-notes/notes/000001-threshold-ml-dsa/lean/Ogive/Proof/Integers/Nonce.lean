import Ogive.Proof.Plan.Grid
import RimeCapped.Proof.Basics
import Common.Ladder.Proof.Convolve
import Common.Tools.Renyi
import Rime.Proof.Figures.Samp
/-! # The law of a nonce on a grid, and its divergence from the exact law -/
noncomputable section
namespace Ogive.Ints.Nonce
open Classical Finset Function Common Real
open Rime.Constants (void InRange one_value void_pow ec Good)
open Rime.Lemmas.Sampler (blk PV Hop.PV_nonneg)
open RimeCapped (sure tries every roundTo isSome_true sure_apply tries_some none_add_tsum bind_apply' mul_mean_sure mean_option)
open scoped ENNReal
variable {α β : Type}

/-! ## Draws that may fail -/
theorem unif_each [Fintype α] [Nonempty α] {n : ℕ} (f : Fin n → α → β) :
    (fun v i => f i (v i)) <$> unif (Fin n → α) = each n fun i => f i <$> unif α := by
  rw [← Ladder.each_unif]; exact (Ladder.each_map n _ f).symm
theorem first_tries (p : PMF α) (f : α → Option β) : ∀ n,
    (fun v : Fin n → α => (List.ofFn v).findSome? f) <$> each n (fun _ => p) = tries (f <$> p) n
  | 0 => by simp [tries, each]
  | n + 1 => by
    refine ext_mean fun g => ?_
    rw [tries, ← first_tries p f n, Ladder.each_succ]
    simp only [mean_map', mean_bind', mean_bind, mean_map, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ, List.findSome?_cons]
    refine mean_congr _ fun a _ => ?_
    cases f a with
    | none => simp only [Option.elim, mean_map']
    | some b => simp only [Option.elim, mean_const, mean_pure']
theorem sure_of_scaled [Inhabited β] {p p' : PMF (Option β)} {c : ℝ≥0∞} (hc : c ≠ 0) (hc' : c ≠ ⊤) (h : ∀ b, p (some b) = c * p' (some b))
    (h0 : (Option.isSome <$> p') true ≠ 0) : sure p = sure p' := by
  have e : (Option.isSome <$> p) true = c * (Option.isSome <$> p') true := by
    rw [isSome_true, isSome_true, ← ENNReal.tsum_mul_left]; exact tsum_congr h
  ext b
  rw [sure_apply (e.trans_ne (mul_ne_zero hc h0)), sure_apply h0, e, h, ENNReal.mul_div_mul_left _ _ hc hc']
theorem sure_tries [Inhabited β] {p : PMF (Option β)} (h0 : (Option.isSome <$> p) true ≠ 0) (n : ℕ) : sure (tries p (n + 1)) = sure p := by
  refine sure_of_scaled ?_ ?_ (fun b => tries_some p b _) h0
  · rw [sum_range_succ', pow_zero]; simp
  · exact ENNReal.sum_ne_top.2 fun i _ => ENNReal.pow_ne_top (p.apply_ne_top _)
theorem void_lt : 0 < 1 - void := by unfold void; norm_num
theorem often {p : PMF (Option β)} (h : p none ≤ .ofReal void) : ENNReal.ofReal (1 - void) ≤ (Option.isSome <$> p) true := by
  rw [ENNReal.ofReal_sub _ (by unfold void; positivity), ENNReal.ofReal_one, tsub_le_iff_right, isSome_true, add_comm, ← none_add_tsum p]
  gcongr
theorem often_ne {p : PMF (Option β)} (h : p none ≤ .ofReal void) : (Option.isSome <$> p) true ≠ 0 :=
  ((ENNReal.ofReal_pos.2 void_lt).trans_le (often h)).ne'
theorem exists_some {p : PMF (Option β)} (h : p none ≤ .ofReal void) : ∃ b, some b ∈ p.support := by
  by_contra c
  exact often_ne h (by rw [isSome_true, ENNReal.tsum_eq_zero]; exact fun b => not_not.1 fun n => c ⟨b, n⟩)
theorem sure_le [Inhabited β] {p : PMF (Option β)} (h : p none ≤ .ofReal void) (b : β) : sure p b ≤ .ofReal (1 / (1 - void)) * p (some b) := by
  rw [sure_apply (often_ne h), one_div, ENNReal.ofReal_inv_of_pos void_lt, mul_comm, ← div_eq_mul_inv]
  exact ENNReal.div_le_div_left (often h) _
/-- A vector whose masses lie under those of independent lanes. -/
theorem moment_le {v : ℕ × ℕ} (h : InRange v) {n : ℕ} {p : PMF (Option (Fin n → ℤ))} (h0 : p none ≤ .ofReal void)
    (h1 : ∀ z, p (some z) ≤ .ofReal (∏ i, PV (blk v.1 v.2) (z i))) :
    renyi 16384 (sure p) (each n fun _ => gauss √(v.1 / v.2) 0) ≤ .ofReal (exp (16383 * ((n : ℝ) * 2 ^ (-92.43 : ℝ) + 2 ^ (-118.1 : ℝ)))) := by
  let f (y : ℤ) := ENNReal.ofReal (PV (blk v.1 v.2) y) ^ (16384 : ℝ) * gauss √(v.1 / v.2) 0 y ^ (1 - 16384 : ℝ)
  have c0 : 0 ≤ 1 / (1 - void) := (one_div_pos.2 void_lt).le
  have e : ∀ z, sure p z ^ (16384 : ℝ) * (each n fun _ => gauss √(v.1 / v.2) 0 : PMF _) z ^ (1 - 16384 : ℝ) ≤
      .ofReal ((1 / (1 - void)) ^ (16384 : ℝ)) * ∏ i, f (z i) := fun z => by
    have := (sure_le h0 z).trans (mul_le_mul_right (h1 z) _)
    refine (mul_le_mul_left (ENNReal.rpow_le_rpow this (by norm_num)) _).trans (le_of_eq ?_)
    rw [each_apply, ENNReal.ofReal_prod_of_nonneg fun _ _ => Hop.PV_nonneg _ _, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
      ENNReal.ofReal_rpow_of_nonneg c0 (by norm_num)]
    simp only [f, prod_mul_distrib, ENNReal.prod_rpow_of_nonneg (show (0 : ℝ) ≤ 16384 by norm_num),
      ENNReal.prod_rpow_of_ne_top fun _ _ => PMF.apply_ne_top _ _, mul_assoc]
  rw [renyi_eq_sum]
  refine (ENNReal.tsum_le_tsum e).trans ?_
  rw [ENNReal.tsum_mul_left, Shared.Join.tsum_prod_pi fun (_ : Fin n) => f, prod_const, card_univ, Fintype.card_fin]
  refine (mul_le_mul' (ENNReal.ofReal_le_ofReal void_pow) (pow_le_pow_left' (one_value h) _)).trans (le_of_eq ?_)
  rw [← ENNReal.ofReal_pow (exp_pos _).le, ← ENNReal.ofReal_mul (exp_pos _).le, ← exp_nat_mul, ← exp_add]
  congr 2; ring

/-! ## The law of Nonce -/
variable (ρ : Row) (A : Mat)
attribute [local irreducible] Lanes.draw Row.roundAt every Row.firstTable
/-- The second part of a draw on the first part z, a whole draw, and a draw whose first part does not fail. -/
def restLaw (z : Vec 5 ℤ) : PMF (Option Pair) :=
  (each _ fun p => ρ.roundAt (A.app (modq z) p) <$> unif _).map fun x => (every x).map (z, ·)
def drawLaw : PMF (Option Pair) := (firstLaw ρ.firstTable).bind (·.elim (pure none) (restLaw ρ A))
def keptLaw : PMF (Option Pair) := (sure (firstLaw ρ.firstTable)).bind (restLaw ρ A)
theorem draw_eq (b : ρ.DrawBytes) : ρ.draw A b =
    (Lanes.draw ρ.firstTable 5 b.1).bind fun y => (every fun p => ρ.roundAt (A.app (modq y) p) (b.2 p)).map (y, ·) := by
  unfold Row.draw
  cases Lanes.draw ρ.firstTable 5 b.1 with
  | none => rfl
  | some y =>
    show (every _).bind _ = (every _).map _
    cases every fun p => ρ.roundAt (A.app (modq y) p) (b.2 p) <;> rfl
theorem draw_law : ρ.draw A <$> unif _ = drawLaw ρ A := by
  refine ext_mean fun g => ?_
  rw [mean_map', mean_unif_prod, drawLaw, mean_bind, firstLaw, mean_map']
  refine mean_congr _ fun b _ => ?_
  simp only [draw_eq]
  cases Lanes.draw ρ.firstTable 5 b with
  | none => simp only [Option.bind_none, Option.elim, mean_const, mean_pure']
  | some z => simp only [Option.bind_some, Option.elim, restLaw, ← unif_each, mean_map, mean_map']
theorem nonce_eq (b : Fin 1024 → ρ.DrawBytes) : ρ.gridNonce A b = (List.ofFn b).findSome? (ρ.draw A) := by
  rw [Row.gridNonce, List.ofFn_eq_map, List.findSome?_map]; rfl
theorem nonce_law : ρ.gridNonce A <$> unif _ = tries (drawLaw ρ A) 1024 := by
  rw [← draw_law, ← first_tries, Ladder.each_unif, funext (nonce_eq ρ A)]
theorem draw_some (y : Pair) : drawLaw ρ A (some y) = (Option.isSome <$> firstLaw ρ.firstTable) true * keptLaw ρ A (some y) := by
  rw [keptLaw, bind_apply', mul_mean_sure]
  refine (bind_apply' _ _ _).trans ?_
  rw [mean_option]; simp [pure]

/-! ## The divergence -/
theorem two_rpow_le {x : ℝ} {n : ℕ} (h : x ≤ -n) : (2 : ℝ) ^ x ≤ 1 / 2 ^ n := by
  rw [one_div, ← rpow_natCast, ← rpow_neg zero_le_two]; exact rpow_le_rpow_of_exponent_le one_le_two h
theorem unit_mem : 1 / 2 ^ 93 ≤ unit ∧ unit ≤ 1 / 2 ^ 92 := by
  refine ⟨?_, two_rpow_le (by norm_num)⟩
  rw [one_div, ← rpow_natCast, ← rpow_neg zero_le_two]; exact rpow_le_rpow_of_exponent_le one_le_two (by norm_num)
theorem figure : exp (16383 * (((5 * 256 : ℕ) : ℝ) * unit + 2 ^ (-118.1 : ℝ))) * exp ((2 ^ 14 - 1) * (1 / 2 ^ 103)) ^ (6 * 256) ≤
    1 + 16383 * (1283 * unit) := by
  obtain ⟨a, b⟩ := unit_mem
  have c := two_rpow_le (x := -118.1) (n := 118) (by norm_num)
  generalize (2 : ℝ) ^ (-118.1 : ℝ) = y at c ⊢
  generalize unit = x at a b ⊢
  have x0 : 0 ≤ x := le_trans (by positivity) a
  rw [← exp_nat_mul, ← exp_add]
  refine (exp_le_exp.2 (show _ ≤ 16383 * (1282 * x) by push_cast; linarith)).trans
    ((exp_bound_div_one_sub_of_interval (by positivity) (by linarith)).trans ?_)
  rw [div_le_iff₀ (by linarith)]
  nlinarith [mul_le_mul_of_nonneg_left b x0]
variable {ρ A} (first : FirstLe) (fit : InRange (32 * ρ.V, 1)) (R : ρ.Rounds)
include first fit R
theorem kept_near : renyi (2 ^ 14) (keptLaw ρ A) (exactDraw ρ A) ≤ .ofReal (1 + 16383 * (1283 * unit)) := by
  have e : exactDraw ρ A = (each _ fun _ => gauss √(32 * ρ.V) 0).bind fun z =>
      (each _ fun p => roundTo ρ.step ρ.V ρ.norm (A.app (modq z) p) 0).map fun x => (every x).map (z, ·) := rfl
  have m := moment_le fit (p := firstLaw ρ.firstTable) (first _).1 (by unfold Row.firstTable; exact (first _).2)
  simp only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, div_one] at m
  rw [e]
  refine (renyi_bind_le_mul (by norm_num) _ _ fun z _ => (renyi_map (by norm_num) _ _ _).trans
    (renyi_each_pow (by norm_num) _ fun p => (R _).2)).trans ?_
  rw [show (2 : ℝ) ^ 14 = 16384 by norm_num]
  refine (mul_le_mul_left m _).trans ?_
  rw [← ENNReal.ofReal_pow (exp_pos _).le, ← ENNReal.ofReal_mul (exp_pos _).le]
  refine ENNReal.ofReal_le_ofReal (le_of_eq_of_le ?_ figure)
  norm_num [unit]
/-- **A nonce on a grid,** if an exact draw is kept with a chance of at least γ. -/
theorem near (cond : Conditioned) {γ E : ℝ} (γ0 : 0.05 ≤ γ) (keep : .ofReal γ ≤ (Option.isSome <$> exactDraw ρ A) true) (hE : 1285 ≤ E * γ) :
    Close (E * unit) (sure (ρ.gridNonce A <$> unif _)) (sure (exactDraw ρ A)) := by
  obtain ⟨a, b⟩ := unit_mem
  have u0 : 0 ≤ unit := le_trans (by positivity) a
  have γp : 0 < γ := lt_of_lt_of_le (by norm_num) γ0
  obtain ⟨c, k⟩ := cond _ _ _ _ _ (by positivity) (by linarith) γ0 (kept_near first fit R) keep
  have f := often_ne (first ρ.firstTable).1
  have d : (Option.isSome <$> drawLaw ρ A) true ≠ 0 := by
    rw [isSome_true, tsum_congr (draw_some ρ A), ENNReal.tsum_mul_left, ← isSome_true]; exact mul_ne_zero f k
  rw [nonce_law, sure_tries d 1023, sure_of_scaled f (PMF.apply_ne_top _ _) (draw_some ρ A) k]
  have E0 : 0 ≤ E := nonneg_of_mul_nonneg_left (le_trans (by norm_num) hE) γp
  refine ⟨by positivity, c.trans (ENNReal.ofReal_le_ofReal (le_trans ?_ (add_one_le_exp _)))⟩
  rw [add_comm, add_le_add_iff_right, div_le_iff₀ γp]
  nlinarith [mul_le_mul_of_nonneg_right hE u0]
end Ogive.Ints.Nonce
