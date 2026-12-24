import ExactSeeds.Filter.Statement.Tails
import ExactSeeds.Filter.Proof.Bits
import Common.Tools.ChallengeLaw
import Common.Tools.ChallengeMomentBase
/-! # One coefficient of `c s` -/
noncomputable section
namespace ExactSeeds.Filter.Proof
open Classical Finset Common Real
open scoped BigOperators
set_option linter.constructorNameAsVariable false
attribute [local irreducible] Ball Challenge.ball

/-- The signed coefficients of `s` that place `i` of `c s` reads. -/
def turn {n : ℕ} (s : Vec n ℤ) (i : Fin (n * 256)) (k : Fin 256) : ℤ :=
  if i.modNat - k ≤ i.modNat then s (finProdFinEquiv (i.divNat, i.modNat - k)) else -s (finProdFinEquiv (i.divNat, i.modNat - k))
theorem scale_eq {n : ℕ} (c : Chal) (s : Vec n ℤ) (i : Fin (n * 256)) : scale c s i = ∑ k, c k * turn s i k := by
  rw [scale, ringMul, ← (Equiv.subLeft i.modNat).sum_comp]
  refine sum_congr rfl fun k _ => ?_
  simp only [Equiv.subLeft_apply, sub_sub_cancel, turn, Int.cast_id]
  split_ifs <;> ring
theorem abs_turn {n : ℕ} (s : Vec n ℤ) (i : Fin (n * 256)) (k : Fin 256) :
    |turn s i k| = |s (finProdFinEquiv (i.divNat, i.modNat - k))| := by unfold turn; split_ifs <;> simp

theorem mem_Ball {c : Chal} : c ∈ Ball ↔ (∀ k, c k = -1 ∨ c k = 0 ∨ c k = 1) ∧ #{k | c k ≠ 0} = 49 := by
  rw [Challenge.ball_eq, Challenge.mem_ball]; rfl
/-- A change of signs keeps the set of challenges. -/
theorem sum_flip (ε : Fin 256 → ℤ) (hε : ∀ k, ε k = 1 ∨ ε k = -1) (F : Chal → ℝ) : ∑ c ∈ Ball, F (ε * c) = ∑ c ∈ Ball, F c := by
  have inv (c : Chal) : ε * (ε * c) = c := funext fun k => by rcases hε k with h | h <;> simp [h]
  have mem (c : Chal) (hc : c ∈ Ball) : ε * c ∈ Ball := by
    rw [mem_Ball] at hc ⊢
    refine ⟨fun k => ?_, (congrArg card (filter_congr fun k _ => ?_)).trans hc.2⟩
    · rcases hε k with h | h <;> rcases hc.1 k with g | g | g <;> simp [h, g]
    · rcases hε k with h | h <;> simp [h]
  exact sum_nbij' (ε * ·) (ε * ·) mem mem (fun c _ => inv c) (fun c _ => inv c) fun _ _ => rfl
theorem abs_dot {c τ : Chal} (hc : c ∈ Ball) (hτ : ∀ k, |τ k| ≤ 4) : |∑ k, c k * τ k| ≤ 196 := by
  rw [mem_Ball] at hc
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (g := fun k => if c k ≠ 0 then 4 else 0) fun k _ => ?_).trans ?_)
  · rcases hc.1 k with g | g | g <;> simp [g, hτ]
  · rw [← sum_filter, sum_const, hc.2]; norm_num
theorem sum_cosh (τ : Chal) (t : ℝ) : ∑ c ∈ Ball, cosh (t * (∑ k, c k * τ k : ℤ)) =
    2 ^ 49 * ∑ S ∈ powersetCard 49 (univ : Finset (Fin 256)), ∏ k ∈ S, cosh (t * τ k) := by
  have a := Challenge.sum_ball_exp 49 fun k => t * τ k
  have b := Challenge.sum_ball_exp 49 fun k => -(t * τ k)
  simp only [cosh_neg] at b
  rw [← Challenge.ball_eq] at a b
  have e (c : Chal) : cosh (t * (∑ k, c k * τ k : ℤ)) = (exp (∑ k, c k * (t * τ k)) + exp (∑ k, c k * -(t * τ k))) / 2 := by
    rw [cosh_eq]; push_cast
    simp only [mul_sum, mul_neg, sum_neg_distrib, mul_left_comm t]
  simp only [e, ← sum_div, sum_add_distrib, a, b]; ring

theorem cosh_abs_int (t : ℝ) (e : ℤ) : cosh (t * e.natAbs) = cosh (t * e) := by
  rw [Nat.cast_natAbs, Int.cast_abs, ← cosh_abs, abs_mul, abs_abs, ← abs_mul, cosh_abs]
theorem le_peak (ρ : Row) (g : ℤ → ℝ) {e : ℤ} (he : |e| ≤ 196) : (g e + g (-e)) / 2 ≤ ρ.peak g * cosh (ρ.t * e) := by
  have m : e.natAbs ∈ range 197 := mem_range.2 (by rw [← Int.natCast_natAbs] at he; omega)
  have := le_sup' (fun e : ℕ => (g e + g (-e)) / (2 * cosh (ρ.t * e))) m
  rw [cosh_abs_int, div_le_iff₀ (by positivity), show g (e.natAbs : ℕ) + g (-(e.natAbs : ℕ)) = g e + g (-e) by
    rw [Int.natCast_natAbs]; rcases abs_choice e with h | h <;> rw [h] <;> simp [add_comm]] at this
  rw [Row.peak]; linarith
theorem peak_nonneg (ρ : Row) {g : ℤ → ℝ} (hg : ∀ e, 0 ≤ g e) : 0 ≤ ρ.peak g :=
  le_trans (by have := hg 0; positivity) (le_sup' (fun e : ℕ => (g e + g (-e)) / (2 * cosh (ρ.t * e))) (mem_range.2 (by norm_num : 0 < 197)))
theorem le_weight (ρ : Row) (h : 0 < ρ.υ) (v : ℕ) : 1 + ρ.υ * cosh (ρ.t * v) ≤ 2 ^ ((ρ.weight v : ℝ) / 1024) := by
  have p : 0 < 1 + ρ.υ * cosh (ρ.t * v) := by positivity
  rw [← logb_le_iff_le_rpow one_lt_two p, le_div_iff₀' (by norm_num)]
  exact Nat.le_ceil _

theorem oneCoefficient : OneCoefficient := fun ρ n s i g hυ hv hs hg => by
  let τ := turn s i
  have hτ (k) : |τ k| ≤ 4 := (abs_turn s i k).trans_le (hs.1 _)
  have half : ∑ c ∈ Ball, g (scale c s i) ≤ ρ.peak g * ∑ c ∈ Ball, cosh (ρ.t * (∑ k, c k * τ k : ℤ)) := by
    have f := sum_flip (fun _ => -1) (fun _ => .inr rfl) fun c => g (∑ k, c k * τ k)
    simp only [Pi.mul_apply, neg_mul, one_mul, sum_neg_distrib] at f
    simp only [scale_eq]
    rw [mul_sum]
    refine le_trans (le_of_eq ?_) (sum_le_sum fun c hc => le_peak ρ g (abs_dot hc hτ))
    rw [← sum_div, sum_add_distrib, f]; ring
  let u : Fin 256 → ℝ := fun k => ρ.υ * cosh (ρ.t * τ k)
  have es := esymm_le u (fun k => by positivity) 49 hv (by
    rw [Row.variance, show ∀ z : ℝ, 256 * z = ∑ _k : Fin 256, z by simp]
    refine sum_le_sum fun k _ => (inf'_le _ (mem_range.2 (show (τ k).natAbs < 5 by
      have := hτ k; rw [← Int.natCast_natAbs] at this; omega))).trans_eq ?_
    simp only [Row.p, cosh_abs_int, u])
  have cap : ∏ k, (1 + u k) ≤ 2 ^ ((ρ.cap : ℝ) / 1024) := by
    refine (prod_le_prod₀ (fun k _ => by positivity) fun k _ => (cosh_abs_int ρ.t (τ k) ▸ le_weight ρ hυ (τ k).natAbs)).trans ?_
    rw [← rpow_sum_of_pos two_pos, ← sum_div]
    refine rpow_le_rpow_of_exponent_le one_le_two (div_le_div_of_nonneg_right ?_ (by norm_num))
    have e : ∑ k, ρ.weight (τ k).natAbs = ∑ k, ρ.weight (s (finProdFinEquiv (i.divNat, k))).natAbs := by
      rw [← (Equiv.subLeft i.modNat).sum_comp fun k => ρ.weight (s (finProdFinEquiv (i.divNat, k))).natAbs]
      exact sum_congr rfl fun k _ => congrArg _ (Int.natCast_inj.1 (by rw [Int.natCast_natAbs, Int.natCast_natAbs]; exact abs_turn s i k))
    exact_mod_cast e.trans_le hs.2
  have sc : ∑ S ∈ powersetCard 49 (univ : Finset (Fin 256)), ∏ k ∈ S, cosh (ρ.t * τ k) =
      (ρ.υ ^ 49)⁻¹ * ∑ S ∈ powersetCard 49 (univ : Finset (Fin 256)), ∏ k ∈ S, u k := by
    rw [mul_sum]
    refine sum_congr rfl fun S hS => ?_
    rw [prod_mul_distrib, prod_const, (mem_powersetCard.1 hS).2, inv_mul_cancel_left₀ (by positivity)]
  have c0 : 0 < Nat.choose 256 49 := Nat.choose_pos (by decide)
  rw [expect_eq_sum_div_card, card_Ball, Row.bound]
  generalize Nat.choose 256 49 = C at c0 ⊢
  rw [div_le_iff₀ (by positivity)]
  refine half.trans ?_
  rw [sum_cosh, sc]
  have k := es.trans (mul_le_mul_of_nonneg_right cap (by positivity))
  have := mul_le_mul_of_nonneg_left k (show 0 ≤ ρ.peak g * 2 ^ 49 * (ρ.υ ^ 49)⁻¹ from
    mul_nonneg (mul_nonneg (peak_nonneg ρ hg) (pow_pos two_pos _).le) (inv_pos.2 (pow_pos hυ _)).le)
  push_cast
  refine le_trans (le_of_eq (by ring)) (this.trans (le_of_eq ?_))
  field_simp
  norm_num

/-! ## Larger coefficients -/

theorem convex_step {g : ℤ → ℝ} (h : ∀ e, 2 * g e ≤ g (e - 1) + g (e + 1)) (a : ℤ) (v : ℕ) :
    g (a - v) + g (a + v) ≤ g (a - (v + 1 : ℕ)) + g (a + (v + 1 : ℕ)) := by
  have slope (n : ℕ) (b : ℤ) : g b - g (b - 1) ≤ g (b + n + 1) - g (b + n) := by
    induction n with
    | zero => have := h b; simp only [Nat.cast_zero, add_zero]; linarith
    | succ n ih =>
      have := h (b + n + 1)
      rw [add_sub_cancel_right] at this
      push_cast; rw [← add_assoc]; linarith
  have := slope (2 * v) (a - v)
  rw [show a - v + (2 * v : ℕ) = a + v by push_cast; ring] at this
  push_cast
  rw [← sub_sub, ← add_assoc]; linarith
theorem convex_pair {g : ℤ → ℝ} (h : ∀ e, 2 * g e ≤ g (e - 1) + g (e + 1)) (a : ℤ) {v v' : ℤ} (l : |v| ≤ |v'|) :
    g (a - v) + g (a + v) ≤ g (a - v') + g (a + v') := by
  have even (z : ℤ) : g (a - z) + g (a + z) = g (a - z.natAbs) + g (a + z.natAbs) := by
    rw [Int.natCast_natAbs]; rcases abs_choice z with e | e <;> rw [e]; simp [add_comm, sub_eq_add_neg]
  rw [even v, even v']
  exact monotone_nat_of_le_succ (f := fun v : ℕ => g (a - v) + g (a + v)) (convex_step h a)
    (by rw [← Int.natCast_natAbs, ← Int.natCast_natAbs] at l; omega)
/-- One coefficient grows. -/
theorem rise_one {g : ℤ → ℝ} (h : ∀ e, 2 * g e ≤ g (e - 1) + g (e + 1)) (τ : Chal) (j : Fin 256) {z : ℤ} (l : |τ j| ≤ |z|) :
    ∑ c ∈ Ball, g (∑ k, c k * τ k) ≤ ∑ c ∈ Ball, g (∑ k, c k * Function.update τ j z k) := by
  let ε : Fin 256 → ℤ := fun k => if k = j then -1 else 1
  have split (τ : Chal) (c : Chal) : ∑ k, c k * τ k = ∑ k ∈ univ.erase j, c k * τ k + c j * τ j := (sum_erase_add _ _ (mem_univ j)).symm
  have twice (τ : Chal) : 2 * ∑ c ∈ Ball, g (∑ k, c k * τ k) =
      ∑ c ∈ Ball, (g (∑ k ∈ univ.erase j, c k * τ k - c j * τ j) + g (∑ k ∈ univ.erase j, c k * τ k + c j * τ j)) := by
    rw [two_mul, sum_add_distrib]
    congr 1
    · rw [← sum_flip ε (fun k => by unfold ε; split_ifs <;> simp)]
      refine sum_congr rfl fun c _ => congrArg g ?_
      rw [split, sum_congr rfl fun k hk => show (ε * c) k * τ k = c k * τ k by simp [ε, (mem_erase.1 hk).1]]
      simp [ε, sub_eq_add_neg]
    · exact sum_congr rfl fun c _ => congrArg g (split τ c)
  refine le_of_mul_le_mul_left ?_ two_pos
  rw [twice, twice]
  refine sum_le_sum fun c _ => ?_
  rw [sum_congr rfl fun k hk => show c k * Function.update τ j z k = c k * τ k by rw [Function.update_of_ne (mem_erase.1 hk).1],
    Function.update_self]
  exact convex_pair h _ (by rw [abs_mul, abs_mul]; exact mul_le_mul_of_nonneg_left l (abs_nonneg _))
theorem rises : Rises := fun n s s' i g h l => by
  have key (T : Finset (Fin 256)) : ∑ c ∈ Ball, g (∑ k, c k * turn s i k) ≤ ∑ c ∈ Ball, g (∑ k, c k * T.piecewise (turn s' i) (turn s i) k) := by
    induction T using Finset.induction_on with
    | empty => simp
    | insert j T hj ih =>
      rw [piecewise_insert]
      refine ih.trans (rise_one h _ j ?_)
      rw [piecewise_eq_of_notMem _ _ _ hj, abs_turn, abs_turn]; exact l _
  have := key univ
  rw [piecewise_univ] at this
  simp only [expect_eq_sum_div_card, scale_eq]
  exact div_le_div_of_nonneg_right this (Nat.cast_nonneg _)
end ExactSeeds.Filter.Proof
