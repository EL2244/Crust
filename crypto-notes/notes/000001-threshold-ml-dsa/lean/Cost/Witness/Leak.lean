import Cost.Proof.Leak.Law
import Cost.Proof.Leak.Diagonal
import ShortLived.Witness.Sure
import Flurry.Witness.Pool
/-! # Witnesses for the counted leak machine -/
noncomputable section
namespace Cost.Leak.Witness
open Classical Common Flurry Matrix
open scoped ENNReal

/-- A player that queries the hash, asks for one hint on the challenge 1 with `k` nonces, and accepts if it gets one. -/
def player (k : ℕ) : Hinted Prop := fun _ _ => .ask (.inl []) fun _ => .ask (.inr ⟨3, k, Pi.single 0 1⟩) fun r => .ret (r ≠ none)
/-- With one nonce it meets the caps and keeps the precision, and it accepts for sure. With no nonce the machine refuses, so the premise fails. With
129 nonces the caps fail. -/
def PremiseMet : Prop := ∀ large, let M := machine large
  Capped (player 1) 1 ∧ (∀ A t, Keeps M (1 / 2 ^ 26) (player 1 A t) (fun _ => none) M.first) ∧ M.chance True (player 1) = 1 ∧
  (∀ A t, ¬ Keeps M (1 / 2 ^ 26) (player 0 A t) (fun _ => none) M.first) ∧ ∀ v, ¬ Capped (player 129) v
/-- A player that asks for the same hint `n` times. -/
def again : ℕ → Beside (fun _ : Ask => Option Pair) Prop
  | 0 => .ret True | n + 1 => .ask (.inr ⟨3, 1, Pi.single 0 1⟩) fun _ => again n
/-- The margin is a limit: `2^25` such hints spend it. -/
def MarginBites : Prop := ∀ large, ¬ Keeps (machine large) (1 / 2 ^ 26) (again (2 ^ 25)) (fun _ => none) (machine large).first
/-- A player that asks for one hint, and accepts if its vector is the image of a pair with entries up to 2047. -/
def sharp : Hinted Prop := fun A t => .ask (.inr ⟨3, 1, Pi.single 0 1⟩) fun _ => .ret (∃ x, Pool.Small x ∧ image A x = t)
/-- It meets the premises, and it tells the real case from the ideal one. So the program of `Bridged` has an advantage above 1/2 around it. -/
def Bites : Prop := ∀ large, let M := machine large
  Capped sharp 1 ∧ (∀ A t, Keeps M (1 / 2 ^ 26) (sharp A t) (fun _ => none) M.first) ∧ 1 - 1 / 2 ^ 172 ≤ M.chance True sharp ∧
  M.chance False sharp ≤ 1 / 2 ^ 1533 ∧ ∀ s, M.chance True sharp ≤ rounding 1 * splitting M.a1 M.a2 * (s + inexact 1 + rounding 1 * M.chance False sharp) → 1 / 2 < s

theorem premiseMet : PremiseMet := fun large => by
  intro M
  let x : Ask := ⟨3, 1, Pi.single 0 1⟩
  have sm : Small x := ⟨by decide, by decide, fun i => by by_cases h : i = 0 <;> simp [x, h]⟩
  have sp := rowsMargin.1 large 0 0 0 ∅ 3
  have F := (machine_fits large).1 3
  have big : (1 : ℝ) ≤ (M.row 3).B := by cases large <;> exact_mod_cast (by decide : 1 ≤ _)
  have psd : (M.less x M.first - (1 / 2 ^ 26 : ℝ) • (1 : Precision)).PosSemidef := Bridged.margin M 3 1 _ [x] F.1 F.2 (by simp [x])
    (fun j => by simp [x, ShortLived.atRoot, Pi.single_apply])
    (le_trans (add_le_add_left (div_le_div_of_nonneg_right big (by nlinarith [F.1])) _) sp.1)
    (le_trans (add_le_add_left (div_le_div_of_nonneg_right big (by nlinarith [F.2])) _) sp.2)
  have takes : M.Takes x M.first := ⟨Nat.one_pos, by
    have := (PosDef.one.smul (show (0 : ℝ) < 1 / 2 ^ 26 by positivity)).add_posSemidef psd
    rwa [add_sub_cancel] at this⟩
  refine ⟨fun _ _ => ⟨⟨Nat.zero_le _, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩, ⟨le_rfl, fun _ => ⟨by simp [show Small ⟨3, 1, Pi.single 0 1⟩ from sm], fun _ => trivial⟩⟩⟩,
    fun _ _ _ _ => ⟨takes, psd, fun _ => trivial⟩, ?_, fun _ _ h => Nat.lt_irrefl 0 (h default nofun).1.1, fun v h => ?_⟩
  · rw [Machine.chance, Common.Pr, Common.law_eq_lazy]
    refine ShortLived.Witness.sure _ fun g => ?_
    have e (s : Pair) (A t) : fixed g (Flurry.beside (M.hint s) (player 1 A t) M.first) = .pure True := by
      change (M.hint s x M.first).bind (fun r => PMF.pure (r.1 ≠ none)) = _
      rw [Machine.hint, if_pos takes]
      exact (PMF.bind_map ..).trans ((congrArg _ (funext fun _ => by simp)).trans (PMF.bind_const ..))
    simp only [ShortLived.Witness.fixed_bind, ShortLived.Witness.fixed_sample, e, PMF.bind_const]
  · have := ((h 0 0).2.2 default).1
    simp [Small] at this
theorem marginBites : MarginBites := fun large h => by
  let M := machine large; let x : Ask := ⟨3, 1, Pi.single 0 1⟩
  have one (j) : specAt (Pi.single 0 1) j = 1 := by simp [specAt, reAt, imAt, Common.Challenge.evalAt, Pi.single_apply]
  have key : ∀ n T β, Keeps M (1 / 2 ^ 26) (again (n + 1)) T (diagM β) → ∀ i, 1 / 2 ^ 26 ≤ β i - (n + 1 : ℕ) / M.noise x i := fun n => by
    induction n with
    | zero => intro T β h i; have := h.2.1; rw [less_diagM] at this; simpa [one] using le_of_psd this i
    | succ n ih =>
      intro T β h i
      have := h.2.2 0; rw [less_diagM] at this
      have := ih T _ this i
      simp only [one] at this; push_cast at *; rw [add_div _ 1]; exact this.trans_eq (by simp only [x]; ring)
  have e : M.first = diagM (perBlock (1 / M.a1 ^ 2 - 1 / M.π1 ^ 2) (1 / M.a2 ^ 2 - 1 / M.π2 ^ 2)) :=
    matrix_ext fun y i => by rw [Bridged.first_eq, hat_block, hat_diagM]
  have := key (2 ^ 25 - 1) _ _ (e ▸ h) (.inr 0)
  have F : 2 < (M.row 3).σ1 ∧ 2 < (M.row 3).σ2 := (machine_fits large).1 3
  have U : (M.row 3).σ2 ≤ 2 ^ 15 := ((under large).1 3).2
  have a : 1 / M.a2 ^ 2 ≤ 1 / 36 := by cases large <;> norm_num [M, machine, Setting.machine]
  have b : 1 / 32 ≤ ((2 ^ 25 - 1 + 1 : ℕ) : ℝ) / M.noise x (.inr 0) := by
    change _ ≤ _ / (((1 : ℕ) : ℝ) * ((M.row 3).σ2 ^ 2 - 4))
    rw [Nat.cast_one, one_mul, le_div_iff₀ (by nlinarith [F.2])]; norm_num; nlinarith [F.2]
  have c : 0 ≤ 1 / M.π2 ^ 2 := by positivity
  simp only [perBlock, Sum.elim_inr] at this; linarith [show (0 : ℝ) < 1 / 2 ^ 26 by positivity]
set_option exponentiation.threshold 4096 in
set_option maxRecDepth 100000 in
theorem bites : Bites := fun large => by
  intro M
  obtain ⟨c, k, -⟩ := premiseMet large
  have e (real : Prop) : M.chance real sharp = (mean (unif Mat) fun A => mean (M.draw real A) fun x => ind (∃ y, Pool.Small y ∧ image A y = x.2)).toReal := by
    simp only [Machine.chance, Common.Pr, law_sample, law_beside_true, sharp, worth_ask, worth_ret, both, mean_map, mean_const]
  have real : 1 - 1 / 2 ^ 172 ≤ M.chance True sharp := by
    rw [e]
    have tail {s : ℝ} (p : 0 < s) (l : s ≤ 128) : Real.exp (-((2047 : ℕ) + 1 : ℝ) ^ 2 / (2 * s ^ 2)) ≤
        Real.exp (-((2047 : ℕ) + 1 : ℝ) ^ 2 / (2 * (128 * √(1 : ℕ)) ^ 2)) := Real.exp_le_exp.2 (by
      rw [Nat.cast_one, Real.sqrt_one, neg_div, neg_div]
      exact neg_le_neg (div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith)))
    have F := machine_fits large
    have w : M.π1 ≤ 128 ∧ M.π2 ≤ 128 := ⟨le_of_sq_le_sq (by rw [show M.π1 ^ 2 = _ from Rows.sq_piece.1]; norm_num) (by norm_num),
      le_of_sq_le_sq (by rw [show M.π2 ^ 2 = _ from Rows.sq_piece.2]; norm_num) (by norm_num)⟩
    have bad : mean (gauss₂ M.π1 M.π2) (fun x => ind (¬ Pool.Small x)) ≤ .ofReal (1 / 2 ^ 172) := by
      refine (mean_ind_mono _ fun x _ h => (show 2047 < size x.1 ∨ 2047 < size x.2 by unfold Pool.Small at h; omega)).trans ((mean_ind_or_le _ _ _).trans ?_)
      rw [Gauss.mean_gauss₂, Gauss.mean_gauss₂]
      simp only [mean_const]
      refine (add_le_add (Gauss.size_tail (m := 5 * 256) F.2.2.2.1.ne' 2047) (Gauss.size_tail (m := 6 * 256) F.2.2.2.2.1.ne' 2047)).trans ?_
      rw [← ENNReal.ofReal_add (mul_nonneg (by positivity) (Real.exp_pos _).le) (mul_nonneg (by positivity) (Real.exp_pos _).le)]
      exact ENNReal.ofReal_le_ofReal ((add_le_add (mul_le_mul_of_nonneg_left (tail F.2.2.2.1 w.1) (by positivity))
        (mul_le_mul_of_nonneg_left (tail F.2.2.2.2.1 w.2) (by positivity))).trans Pool.tails)
    refine (ENNReal.ofReal_le_iff_le_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top (mean_le_one _ fun A => mean_ind_le_one _ _))).1 (le_mean _ fun A _ => ?_)
    simp only [Machine.draw, if_true, mean_bind', mean_pure']
    have s := mean_ind_add_not (gauss₂ M.π1 M.π2) Pool.Small
    refine le_trans ?_ (mean_ind_mono _ fun x _ h => ⟨x, h, rfl⟩)
    rw [ENNReal.ofReal_sub _ (by positivity), ENNReal.ofReal_one, tsub_le_iff_right, ← s]
    exact add_le_add le_rfl bad
  have ideal : M.chance False sharp ≤ 1 / 2 ^ 1533 := by
    refine le_trans (le_of_eq ?_) Pool.ideal_side
    rw [e, Pool.small_eq]
    simp only [Machine.draw, if_false, mean_bind', mean_pure', mean_const, Pool.world, Pool.State.empty, Nat.lt_one_iff, if_true, mean_map']
  refine ⟨fun _ _ => ⟨⟨le_rfl, fun _ => trivial⟩, ⟨((c 0 0).2.2 default).1, fun _ => trivial⟩⟩,
    fun _ _ => ⟨(k 0 0 default nofun).1, (k 0 0 default nofun).2.1, fun _ => trivial⟩, real, ideal, fun s h => ?_⟩
  by_contra n
  have r := Rows.rowsFit.2.2.2 1 (by norm_num); have r0 : 0 ≤ rounding 1 := (Real.exp_pos _).le
  have sp : splitting M.a1 M.a2 ≤ 1.62 := by cases large; exacts [Rows.rowsFit.2.2.1.trans (by norm_num), Rows.rowsFit.2.1]
  have sp0 : 0 ≤ splitting M.a1 M.a2 := (Real.exp_pos _).le
  have i := small_claim 1 (by norm_num); have i0 : 0 ≤ M.chance False sharp := ENNReal.toReal_nonneg
  have : s + inexact 1 + rounding 1 * M.chance False sharp ≤ 0.51 := by
    have : rounding 1 * M.chance False sharp ≤ 2 * (1 / 2 ^ 1533) := mul_le_mul (r.trans (by norm_num)) ideal i0 (by norm_num)
    have : (1 / 2 ^ 329 + 2 * (1 / 2 ^ 1533) : ℝ) ≤ 0.01 := by norm_num
    linarith
  have := h.trans (mul_le_mul_of_nonneg_left this (mul_nonneg r0 sp0))
  have : rounding 1 * splitting M.a1 M.a2 ≤ 1.01 * 1.62 := mul_le_mul (r.trans (by norm_num)) sp sp0 (by norm_num)
  have : (0.9 : ℝ) ≤ 1 - 1 / 2 ^ 172 := by norm_num
  nlinarith
end Cost.Leak.Witness
