import Pingo.Scores.Proof.Fixed.Plan
import Pingo.Scores.Proof.Exact
import Pingo.Squares.Main
import Rime.Proof.Figures.Samp
import Rime.Proof.Figures.Accept
import Common.Tools.Renyi

/-! # Lemma F: the rotation in integers, the coin of the rounding, the draw of `n₀` and line 1 of Score -/
noncomputable section
namespace Pingo.Scores.Fixed
open Finset Classical Real JointTest JointTest.Proof Pingo.Coin
open Pingo.Relation hiding Bounded
open Pingo.Squares hiding Draws
open Common
open scoped ENNReal Matrix RealInnerProductSpace

theorem turnPart : TurnPart := by
  intro T hat h
  have key : ∀ l : List (Fin 257), ‖Relation.real (l.foldr (fun t y i =>
      y i - ((2 ^ 41 * ∑ j, T.mirror t j * y j).tdiv (∑ j, T.mirror t j ^ 2) * T.mirror t i + 2 ^ 39) / 2 ^ 40)
      fun i => -T.sign i * hat i) - T.along T.mirror l (Relation.real hat)‖ ≤ l.length * 10 := by
    intro l
    induction l with
    | nil =>
      have : Relation.real (fun i => -T.sign i * hat i) = T.signs (Relation.real hat) := by
        ext i; rw [Vectors.signs_apply]; simp [Relation.real]
      rw [List.foldr_nil, this]; simp [Vectors.along]
    | cons t l ih =>
      rw [List.foldr_cons, Vectors.along_cons, List.length_cons, Nat.cast_succ]
      generalize l.foldr _ _ = y at *
      obtain ⟨δ, ρ, hδ, hρ, e⟩ := step_near 39 (T.mirror t) y
      have n0 : √(T.square t : ℝ) ≤ 2 ^ 38 := Real.sqrt_le_iff.2 ⟨by positivity, by
        have := single_le_sum (f := T.square) (fun t _ => T.square_nonneg t) (mem_univ t)
        exact_mod_cast (by omega : T.square t ≤ (2 ^ 38) ^ 2)⟩
      have n1 : ‖(δ / 2 ^ (39 + 1)) • Relation.real (T.mirror t)‖ ≤ 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ (39 + 1))]
        have := mul_le_mul (div_le_div_of_nonneg_right hδ (by positivity : (0 : ℝ) ≤ 2 ^ (39 + 1)))
          ((T.norm_mirror_le t).trans (show _ ≤ (2 : ℝ) ^ 40 by linarith)) (norm_nonneg _) (by positivity)
        exact this.trans (by norm_num)
      have n2 := norm_le_card (s := univ) (ρ := ρ) (c := 1 / 2) (by norm_num) fun i => by
        rw [if_pos (mem_univ i)]; exact (hρ i).trans (by split_ifs <;> norm_num)
      have n3 : √(#(univ : Finset (Fin 257)) : ℝ) ≤ 17 := Real.sqrt_le_iff.2 ⟨by norm_num, by simp; norm_num⟩
      refine (congrArg (fun z => ‖z - _‖) e).trans_le ?_
      rw [add_sub_right_comm, add_sub_right_comm]
      refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
      rw [Vectors.house_dist]
      linarith
  rw [Vectors.turn_eq, Vectors.turned]
  exact (key _).trans (by rw [List.length_finRange]; norm_num)

/-! ## The coin -/

theorem floor_div_mem (a : ℤ) (F : ℕ) : (a : ℝ) / 2 ^ F - 1 ≤ (a / 2 ^ F : ℤ) ∧ ((a / 2 ^ F : ℤ) : ℝ) ≤ a / 2 ^ F := by
  have p : (0 : ℤ) < 2 ^ F := by positivity
  have h1 : ((a / 2 ^ F : ℤ) : ℝ) * 2 ^ F ≤ a := by exact_mod_cast Int.ediv_mul_le a p.ne'
  have h2 : (a : ℝ) ≤ ((a / 2 ^ F : ℤ) + 1) * 2 ^ F := by exact_mod_cast (Int.lt_ediv_add_one_mul_self a p).le
  rw [sub_le_iff_le_add, div_le_iff₀ (by positivity), le_div_iff₀ (by positivity)]
  exact ⟨h2, h1⟩

theorem horner_near {X : ℤ} (x0 : 0 ≤ (X : ℝ) / 2 ^ 80) (x1 : (X : ℝ) / 2 ^ 80 ≤ 0.88) : ∀ (n : ℕ) (g : Fin n → ℝ),
    |(horner (List.ofFn fun k => ⌊g k⌋) X 80 : ℝ) - ∑ k, g k * (X / 2 ^ 80) ^ k.val| ≤ 17
  | 0, g => by simp [horner]
  | n + 1, g => by
    have ih := horner_near x0 x1 n fun k => g k.succ
    rw [List.ofFn_succ, horner, List.foldr_cons, ← horner, Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ ((X : ℝ) / 2 ^ 80), ← mul_assoc, ← sum_mul]
    generalize horner (List.ofFn fun k : Fin n => ⌊g k.succ⌋) X 80 = H at ih ⊢
    generalize ∑ k : Fin n, g k.succ * ((X : ℝ) / 2 ^ 80) ^ k.val = R at ih ⊢
    obtain ⟨a, b⟩ := floor_div_mem (H * X) 80
    have c := Int.floor_le (g 0)
    have d := Int.lt_floor_add_one (g 0)
    rw [Int.cast_mul, mul_div_assoc] at a b
    rw [abs_le] at ih
    rw [Int.cast_add, abs_le]
    constructor <;> nlinarith [ih.1, ih.2]

theorem close_ratio {H S κ a b : ℝ} (κ0 : 0.4 ≤ κ) (ey : 1 ≤ b) (e1 : a ≤ b) (e2 : b * (1 - 1 / 2 ^ 80) ≤ a)
    (h4 : |a - S| ≤ 1 / 10 ^ 21) (h5 : |H - 2 ^ 80 * κ * S| ≤ 17) : |H / 2 ^ 80 / (κ * b) - 1| ≤ 2⁻¹ ^ 63 := by
  rw [abs_le] at h4 h5
  have k0 : 0 ≤ κ := by linarith
  have T0 : κ ≤ κ * b := le_mul_of_one_le_right k0 ey
  have k1 : κ * S ≤ κ * (b + 1 / 10 ^ 21) := mul_le_mul_of_nonneg_left (by linarith) k0
  have k2 : κ * (b * (1 - 1 / 2 ^ 80) - 1 / 10 ^ 21) ≤ κ * S := mul_le_mul_of_nonneg_left (by linarith) k0
  rw [mul_add] at k1
  rw [mul_sub, ← mul_assoc] at k2
  rw [mul_assoc] at h5
  generalize κ * b = T at *
  generalize κ * S = U at *
  rw [abs_le, le_sub_iff_add_le, sub_le_iff_le_add, le_div_iff₀ (by linarith), div_le_iff₀ (by linarith),
    le_div_iff₀ (by positivity), div_le_iff₀ (by positivity)]
  norm_num at k1 k2 h5 ⊢
  constructor <;> linarith [h5.1, h5.2]

theorem keepPart : KeepPart := by
  intro c v hv f
  have base : ⌊(c : ℝ) / 2 ^ 64 + 1 / 2⌋ = (c + 2 ^ 63) / 2 ^ 64 := by
    obtain ⟨a, b⟩ := floor_div_mem (c + 2 ^ 63) 64
    have p : (0 : ℤ) < 2 ^ 64 := by positivity
    have h2 : ((c + 2 ^ 63 : ℤ) : ℝ) < (((c + 2 ^ 63) / 2 ^ 64 : ℤ) + 1) * 2 ^ 64 := by
      exact_mod_cast Int.lt_ediv_add_one_mul_self _ p
    rw [Int.floor_eq_iff]
    push_cast at b h2 ⊢
    constructor
    · refine b.trans_eq ?_; ring
    · rw [← lt_sub_iff_add_lt, div_lt_iff₀ (by positivity)]; linarith
  set g : ℤ := c - (c + 2 ^ 63) / 2 ^ 64 * 2 ^ 64 with hg
  have ef : f = g / 2 ^ 64 := by simp only [f, base, hg]; push_cast; field_simp; ring
  have f0 : -(1 / 2) ≤ f := by have := Int.floor_le ((c : ℝ) / 2 ^ 64 + 1 / 2); simp only [f]; linarith
  have f1 : f ≤ 1 / 2 := by have := Int.lt_floor_add_one ((c : ℝ) / 2 ^ 64 + 1 / 2); simp only [f]; linarith
  have v1 : |(v : ℝ)| ≤ 224 := by exact_mod_cast hv
  have vf : |(v : ℝ) * f| ≤ 224 * (1 / 2) := by
    rw [abs_mul]; exact mul_le_mul v1 (abs_le.2 ⟨f0, f1⟩) (abs_nonneg _) (by norm_num)
  rw [abs_le] at vf
  set y : ℝ := (2 * v * f - f ^ 2 + 224.25) / 512 with hy
  set N : ℤ := 2 * v * g * 2 ^ 64 - g ^ 2 + 897 * 2 ^ 126 with hN
  have eN : (N : ℝ) / 2 ^ 57 = y * 2 ^ 80 := by rw [hN, hy, ef]; push_cast; field_simp; ring
  have y0 : 0 ≤ y := div_nonneg (by nlinarith) (by norm_num)
  have y1 : y ≤ 0.88 := by rw [hy, div_le_iff₀ (by norm_num)]; nlinarith [sq_nonneg f]
  obtain ⟨a, b⟩ := floor_div_mem N 57
  rw [eN] at a b
  have N0 : 0 ≤ N := by
    have : (0 : ℝ) ≤ N / 2 ^ 57 := by rw [eN]; positivity
    exact_mod_cast (div_nonneg_iff.1 this).elim (·.1) fun h => absurd h.2 (by norm_num)
  set X : ℤ := N / 2 ^ 57 with hX
  set x : ℝ := X / 2 ^ 80 with hx
  have x0 : 0 ≤ x := div_nonneg (Int.cast_nonneg (Int.ediv_nonneg N0 (by norm_num))) (by positivity)
  have xy : x ≤ y := by rw [hx, div_le_iff₀ (by positivity)]; exact b
  have yx : y - 1 / 2 ^ 80 ≤ x := by rw [hx, le_div_iff₀ (by positivity), sub_mul]; norm_num at a ⊢; linarith
  set κ : ℝ := exp (-7 / 8 - 1 / 2048)
  have κ0 : 0.4 ≤ κ := by
    have e1 : exp (-7 / 8 - 1 / 2048 : ℝ) = (exp 1)⁻¹ * exp (1 / 8 - 1 / 2048) := by
      rw [← exp_neg, ← exp_add]; norm_num
    have e2 := add_one_le_exp (1 / 8 - 1 / 2048 : ℝ)
    have e3 : 0.3678 ≤ (exp 1)⁻¹ := by
      rw [le_inv_comm₀ (by norm_num) (exp_pos _)]; exact exp_one_lt_d9.le.trans (by norm_num)
    simp only [κ, e1]; nlinarith
  have h1 := horner_near x0 (xy.trans y1) 22 fun k => 2 ^ 80 * κ / k.val.factorial
  have h2 := Real.exp_bound (x := x) (by rw [abs_of_nonneg x0]; linarith) (n := 22) (by norm_num)
  have h3 : |x| ^ 22 * ((Nat.succ 22 : ℕ) / ((Nat.factorial 22 : ℕ) * (22 : ℕ)) : ℝ) ≤ 1 / 10 ^ 21 := by
    refine (mul_le_of_le_one_left (by positivity) (pow_le_one₀ (abs_nonneg _) (by rw [abs_of_nonneg x0]; linarith))).trans ?_
    norm_num [Nat.factorial]
  have s : ∑ k : Fin 22, 2 ^ 80 * κ / k.val.factorial * x ^ k.val = 2 ^ 80 * κ * ∑ m ∈ range 22, x ^ m / m.factorial := by
    rw [← Fin.sum_univ_eq_sum_range fun m => x ^ m / m.factorial, mul_sum]
    exact sum_congr rfl fun k _ => by ring
  have eT : exp ((2 * v * f - f ^ 2 - 224) / 512) = κ * exp y := by rw [← exp_add, hy]; congr 1; ring
  have ey : 1 ≤ exp y := one_le_exp y0
  have e1 : exp x ≤ exp y := exp_le_exp.2 xy
  have e2 : exp y * (1 - 1 / 2 ^ 80) ≤ exp x := by
    rw [show x = y + (x - y) by ring, exp_add]
    exact mul_le_mul_of_nonneg_left (by linarith [add_one_le_exp (x - y)]) (exp_pos _).le
  have goal : (2⁻¹ : ℝ) ^ 63 ≤ 2 ^ (-62.7 : ℝ) := by
    rw [inv_pow, ← rpow_natCast, ← rpow_neg zero_le_two]; exact rpow_le_rpow_of_exponent_le one_le_two (by norm_num)
  refine le_trans ?_ goal
  rw [← hx, s] at h1
  have ek : keepOf c v = horner (List.ofFn fun k : Fin 22 => ⌊2 ^ 80 * κ / k.val.factorial⌋) X 80 / 2 ^ 80 := rfl
  rw [ek, eT]
  exact close_ratio κ0 ey e1 e2 (h2.trans h3) h1

/-! ## The draw of `n₀` -/

theorem rows_fit : ∀ r ∈ rows, Rime.Constants.Fits ((variance r false).toNat, 1) ((variance r true).toNat, 1) ∧
    0 ≤ variance r true ∧ r.Bt ≤ 900000 ∧ ∀ p, Rime.Lemmas.Sampler.bound (variance r p).toNat 1 ^ 2 ≤ 729 * variance r p := by
  decide +kernel

theorem variance_cast_small {r : Row} (h : 0 ≤ variance r true) :
    (((variance r false).toNat : ℕ) : ℝ) = (variances r).1 ∧ (((variance r true).toNat : ℕ) : ℝ) = (variances r).2 := by
  constructor
  · simp only [variance, variances, Bool.false_eq_true, if_false, Int.toNat_natCast]
  · rw [← Int.cast_natCast, Int.toNat_of_nonneg h]
    simp only [variance, variances, if_true, Int.cast_sub, Int.cast_natCast, Int.cast_ofNat]

theorem devs_low (r : Row) {i : Fin (11 * 256)} (h : i.val < 5 * 256) : devs r i = √(variances r).1 := by
  rw [devs, if_pos (by rw [Fin.coe_divNat]; omega)]
theorem devs_high (r : Row) {i : Fin (11 * 256)} (h : ¬ i.val < 5 * 256) : devs r i = √(variances r).2 := by
  rw [devs, if_neg (by rw [Fin.coe_divNat]; omega)]

theorem basePart : BasePart := by
  intro r hr
  obtain ⟨fit, v0, -, bd⟩ := rows_fit r hr
  obtain ⟨c1, c2⟩ := variance_cast_small v0
  have e1 : sampled r = (Rime.sampLaw ((variance r false).toNat, 1) ((variance r true).toNat, 1)).map (partsEquiv ℤ).symm := by
    rw [Rime.sampLaw, PMF.map_comp]; rfl
  constructor
  · have e2 : gaussVec (devs r) = (gauss₂ √(variances r).1 √(variances r).2).map (partsEquiv ℤ).symm := by
      ext y
      rw [Scores.Proof.map_equiv_apply, Equiv.symm_symm, Rime.Constants.gauss₂_apply, gaussVec, indep_apply,
        prod_split (a := 5 * 256) (b := 6 * 256) rfl]
      exact congrArg₂ (· * ·) (prod_congr rfl fun i _ => by rw [devs_low r i.2]; rfl)
        (prod_congr rfl fun i _ => by rw [devs_high r (by simp)]; rfl)
    have m := Rime.Constants.samp_moment fit.1 fit.2.1 fit.2.2
    simp only [Nat.cast_one, div_one, c1, c2] at m
    rw [e1, e2]
    refine (renyi_map (by norm_num) _ _ _).trans ((renyi_eq_sum _ _ _).trans_le (m.trans (ENNReal.ofReal_le_ofReal
      (exp_le_exp.2 (mul_le_mul_of_nonneg_left ?_ (by norm_num))))))
    have a : (2 : ℝ) ^ (-80.96 : ℝ) = 2 ^ (-92.43 : ℝ) * (2 ^ (11 : ℕ) * 2 ^ (0.47 : ℝ)) := by
      rw [← rpow_natCast, ← rpow_add two_pos, ← rpow_add two_pos]; norm_num
    have b : (1.38 : ℝ) ≤ 2 ^ (0.47 : ℝ) := le_of_pow_le_pow_left₀ (n := 100) (by norm_num) (by positivity) (by
      rw [← rpow_natCast ((2 : ℝ) ^ (0.47 : ℝ)), ← rpow_mul zero_le_two, show (0.47 * (100 : ℕ) : ℝ) = (47 : ℕ) by norm_num,
        rpow_natCast]; norm_num)
    have c : (2 : ℝ) ^ (-118.1 : ℝ) ≤ 2 ^ (-92.43 : ℝ) := rpow_le_rpow_of_exponent_le one_le_two (by norm_num)
    have p : (0 : ℝ) < 2 ^ (-92.43 : ℝ) := by positivity
    rw [Rime.Constants.vector, a]; nlinarith
  · intro n hn i
    obtain ⟨o, ho, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hn
    have ho' : o ∈ ((unif Rime.Strings).map (Rime.gaussianSample ((variance r false).toNat, 1) ((variance r true).toNat, 1))).support := by
      unfold given at ho
      split_ifs at ho
      exacts [((PMF.mem_support_filter_iff _).1 ho).2, ho]
    obtain ⟨X, -, hX⟩ := (PMF.mem_support_map_iff _ _ _).1 ho'
    have root : ∀ (p : Bool) (z : ℤ) (V : ℝ), |z| ≤ Rime.Lemmas.Sampler.bound (variance r p).toNat 1 → V = (variance r p).toNat →
        0 ≤ variance r p → |(z : ℝ)| ≤ 27 * √V := fun p z V h e n0 => by
      have a : z ^ 2 ≤ 729 * variance r p := ((sq_abs z).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _) h 2)).trans (bd p)
      have b : (z : ℝ) ^ 2 ≤ 729 * V := by rw [e, ← Int.cast_natCast, Int.toNat_of_nonneg n0]; exact_mod_cast a
      refine abs_le_of_sq_le_sq ?_ (by positivity)
      rw [mul_pow, sq_sqrt (by rw [e]; positivity)]; linarith
    cases o with
    | none =>
      have : 0 ≤ 27 * devs r i := by unfold devs; positivity
      dsimp only
      split_ifs <;> simpa using this
    | some x =>
      obtain ⟨b1, b2⟩ := Rime.Constants.samp_bound
        (Rime.Lemmas.Sampler.WAll.exact_all _ _ fit.2.1.1 fit.2.1.2.1 fit.2.1.2.2).2
        (Rime.Lemmas.Sampler.WAll.exact_all _ _ fit.2.2.1 fit.2.2.2.1 fit.2.2.2.2).2 hX
      dsimp only
      split_ifs with h
      · rw [devs_low r h]; exact root false _ _ (b1 _) c1.symm (Int.natCast_nonneg _)
      · rw [devs_high r h]; exact root true _ _ (b2 _) c2.symm v0

/-! ## Line 1 of Score -/

theorem kc_eq (r : Row) (x : Part) (c : Challenge) (k : Fin 256) :
    (x.party r c).kc k = (spin c (whole x.kappa) k : ℤ) / varpi := by
  have e := congrFun (Negacyclic.mul_comm' (fun m => ((whole x.kappa m : ℤ) : ℝ) / varpi) fun k => (c k : ℝ)) k
  refine Eq.trans (show _ = Negacyclic.mul (fun m => ((whole x.kappa m : ℤ) : ℝ) / varpi) (fun k => (c k : ℝ)) k from rfl) (e.trans ?_)
  rw [Negacyclic.mul, spin, Int.cast_sum, sum_div]
  refine sum_congr rfl fun e _ => ?_
  split_ifs <;> push_cast <;> ring

theorem unitsPart : UnitsPart := by
  intro r hr x c g g' pass fit near short
  have room := (Squares.room r x pass).2.1 c fit
  have bt : (r.Bt : ℝ) ≤ 900000 := by exact_mod_cast (rows_fit r hr).2.2.1
  have h0 := Scores.Proof.delta_pos
  have vp := Relation.varpi_pos
  obtain ⟨N, hN⟩ : ∃ N, N = r.Bt ^ 2 - ∑ k, spin c (whole x.kappa) k ^ 2 := ⟨_, rfl⟩
  obtain ⟨S, hS⟩ : ∃ S, S = ∑ k, spin c (whole x.kappa) k * g k.castSucc := ⟨_, rfl⟩
  have N00 : 0 ≤ N := by omega
  have N0 : 0 ≤ N * 2 ^ 128 := by omega
  set P := x.party r c
  have len : P.len = r.Bt / varpi := rfl
  have kn : ‖P.kc‖ ^ 2 = (∑ k, spin c (whole x.kappa) k ^ 2 : ℤ) / varpi ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Int.cast_sum, sum_div]
    exact sum_congr rfl fun k _ => by rw [kc_eq, div_pow, Int.cast_pow]
  have pad : P.pad = √N / varpi := by
    rw [Glaze.Party.pad, kn, len, div_pow, ← sub_div, sqrt_div' _ (by positivity), sqrt_sq vp.le, hN]; push_cast; rfl
  have inn : ⟪P.key, at80 g⟫ = (S + √N * g (Fin.last 256)) / (varpi * 2 ^ 80) := by
    simp only [inner_eq, Fin.sum_univ_castSucc (n := 256), Glaze.Party.key, Fin.snoc_castSucc, Fin.snoc_last, pad, hS]
    push_cast
    rw [add_div, sum_div]
    refine congrArg₂ (· + ·) (sum_congr rfl fun k _ => ?_) ?_
    · rw [kc_eq]; show _ * ((2 ^ 80 : ℝ)⁻¹ * (g _ : ℝ)) = _; push_cast; field_simp
    · show _ * ((2 ^ 80 : ℝ)⁻¹ * (g _ : ℝ)) = _; field_simp
  have nk : ‖P.key‖ = r.Bt / varpi := by
    refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).1 ?_
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_castSucc]
    simp only [Glaze.Party.key, Fin.snoc_castSucc, Fin.snoc_last]
    rw [← EuclideanSpace.real_norm_sq_eq, kn, pad, div_pow, sq_sqrt (by exact_mod_cast N00), hN, div_pow]
    push_cast; ring
  have move : |P.padded g' / delta - P.padded (at80 g) / delta| ≤ 900000 / 2 ^ 14 * 2⁻¹ ^ 63 := by
    rw [← sub_div, Glaze.Party.padded, Glaze.Party.padded, sub_sub_sub_cancel_right, neg_sub_neg, ← inner_sub_right, abs_div,
      abs_of_pos h0, div_le_iff₀ h0]
    refine (abs_real_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_left near (norm_nonneg _)).trans ?_)
    rw [nk, show (r.Bt : ℝ) / varpi = r.Bt / 2 ^ 14 * delta by unfold varpi; field_simp, mul_right_comm]
    gcongr
  have g1 : ‖at80 g‖ ≤ 25 := by
    have := norm_add_le (at80 g - g') g'
    rw [sub_add_cancel] at this
    linarith [show (2⁻¹ : ℝ) ^ 63 ≤ 0.5 by norm_num]
  have g2 : |(g (Fin.last 256) : ℝ)| ≤ 25 * 2 ^ 80 := by
    have : |(2 ^ 80 : ℝ)⁻¹ * g (Fin.last 256)| ≤ 25 := (PiLp.norm_apply_le (at80 g) (Fin.last 256)).trans g1
    rwa [abs_mul, abs_of_pos (by positivity), inv_mul_le_iff₀ (by positivity), mul_comm] at this
  have eθ : P.padded (at80 g) / delta = -(S + √N * g (Fin.last 256)) / 2 ^ 94 - r.Bt ^ 2 * delta / 2 ^ 29 := by
    rw [Glaze.Party.padded, inn, len]; unfold varpi; field_simp
  have r1 : |(isqrt (N * 2 ^ 128) : ℝ) - 2 ^ 64 * √N| ≤ 1 := by
    have e : 2 ^ 64 * √(N : ℝ) = √((N * 2 ^ 128 : ℤ) : ℝ) := by
      rw [Int.cast_mul, Real.sqrt_mul' _ (by positivity), mul_comm, show ((2 ^ 128 : ℤ) : ℝ) = (2 ^ 64) ^ 2 by norm_num,
        Real.sqrt_sq (by positivity)]
    have a1 : (isqrt (N * 2 ^ 128) : ℝ) ≤ √((N * 2 ^ 128 : ℤ) : ℝ) := Real.le_sqrt_of_sq_le (by exact_mod_cast isqrt_sq_le N0)
    have a2 : √((N * 2 ^ 128 : ℤ) : ℝ) ≤ isqrt (N * 2 ^ 128) + 1 := Real.sqrt_le_iff.2
      ⟨by exact_mod_cast (by have := isqrt_nonneg (N * 2 ^ 128); omega : 0 ≤ isqrt (N * 2 ^ 128) + 1),
        by exact_mod_cast (lt_isqrt_succ_sq N0).le⟩
    rw [e, abs_le]; constructor <;> linarith
  have r2 := mul_le_mul r1 g2 (abs_nonneg _) zero_le_one
  rw [← abs_mul, sub_mul, abs_le] at r2
  have r3 := abs_sub_round (2 ^ 51 * (r.Bt : ℝ) ^ 2 * delta)
  rw [abs_le] at r3 move
  obtain ⟨X, eX⟩ : ∃ X, X = unitsOf r x.kappa c g := ⟨_, rfl⟩
  rw [← eX]
  rw [unitsOf, ← hN, ← hS] at eX
  rw [eθ] at move
  generalize round (2 ^ 51 * (r.Bt : ℝ) ^ 2 * delta) = R, isqrt (N * 2 ^ 128) = I, g (Fin.last 256) = G,
    P.padded g' / delta = θ at *
  have x1 : ((2 ^ 78 * X : ℤ) : ℝ) ≤ (-(S * 2 ^ 64 + I * G) + 2 ^ 78 - 2 ^ 78 * R : ℤ) := Int.cast_le.2 (by omega)
  have x2 : ((-(S * 2 ^ 64 + I * G) - 2 ^ 78 * R : ℤ) : ℝ) ≤ (2 ^ 78 * X : ℤ) := Int.cast_le.2 (by omega)
  push_cast at x1 x2
  rw [abs_le]
  norm_num at r2 r3 move ⊢
  constructor <;> linarith [r2.1, r2.2, r3.1, r3.2, move.1, move.2]

end Pingo.Scores.Fixed
