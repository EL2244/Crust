import Graupel.Adaptive.Keygen.Proof.NetBack.Plan
import Moulin.Proof.Engine.KerTop
import Moulin.Proof.Engine.RunLaw
import Moulin.Proof.Engine.FormAlgRing
import Common.Tools.GaussTail
/-! # Reading the rows: the chance of a short kernel, the tails of the first draws, and the agreement of short readings -/
noncomputable section
namespace Moulin.Engine.Reading
open Classical Finset Function _root_.Common
open Graupel.Adaptive.Keygen.NetBack (Agrees otherKey otherPhase)
open Ker (Thin turns box_iff null_iff sqLen_eq matrix_le ratio_pow_le zero_of_cond lawOf_elt_below_basis)
open Graupel.Keygen.Program (rules)
open Graupel.Adaptive.Keygen.Net (Base task)
open scoped ENNReal

/-! ## The kernel -/
theorem thin (hd : 1 ∣ 16384) (M : ℕ) : Thin (Ker.basis hd) M 128 := fun _ _ x hx h0 m hm => ⟨x, hx, h0, by
  have := (box_iff hd x).1 hm
  rw [sqLen_eq]
  refine (lenSq_le _).trans ?_
  have h : (Moulin.Engine.size (x : O) : ℤ) ≤ m := by exact_mod_cast this
  push_cast
  nlinarith [Int.natCast_nonneg (Moulin.Engine.size (x : O))]⟩
theorem small_le : (1 : ℝ≥0∞) / 2 ^ (1 * (16384 / 1 * 1)) ≤ .ofReal (2 ^ (-200 : ℝ)) := by
  rw [show (-200 : ℝ) = -((200 : ℕ) : ℝ) by norm_num, Real.rpow_neg zero_le_two, Real.rpow_natCast,
    ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat, one_div, ENNReal.inv_pow,
    ENNReal.inv_pow]
  exact pow_le_pow_right_of_le_one' (ENNReal.inv_le_one.2 one_le_two) (by norm_num)
attribute [local irreducible] Moulin.Engine.family Moulin.Engine.elt in
theorem kernels : Graupel.Adaptive.Keygen.NetBack.Kernels := fun N => by
  have hd : (1 : ℕ) ∣ 16384 := by norm_num
  have hQ : Q - 1 + 1 = Q := by norm_num
  have hin (x : O) : In 1 x := (In_iff hd).2 fun i h => absurd (one_dvd i) h
  let bad (a : O) : ℝ≥0∞ := ind (¬ ∀ d f : O, Moulin.Engine.size d ≤ 2 ^ 29 → Moulin.Engine.size f ≤ 2 ^ 73 → cen Q (a * d + f) = 0 → d = 0)
  have first : mean (distM 0 (crs : M (Crs (Base N)))) (fun s => bad (s.a 0)) =
      mean (lawOf (fun x => PMF.pure ((0 : Bytes → Out) x)) (elt 1 (below Q) : Coin.P O)) bad := by
    rw [lawM_string, ← lawOf_family_eval _ (fun _ : Fin 176 => elt 1 (below Q)) 0, mean_map]
    simp only [lawH_eq, crs, lawOf_bind, lawOf_pure, mean_bind, mean_pure, mean_const]
  refine first.trans_le ?_
  rw [lawOf_elt_below_basis _ hd Q, mean_map]
  let e : (Fin 1 → Fin 1 → Fin (16384 / 1) → Fin (Q - 1 + 1)) ≃ (Fin (16384 / 1) → Fin (Q - 1 + 1)) :=
    (Equiv.funUnique (Fin 1) _).trans (Equiv.funUnique (Fin 1) _)
  rw [← Moulin.Base.mean_flat_equiv e]
  refine le_trans (mean_mono _ fun A _ => ?_) ((matrix_le (Ker.basis hd) (turns hd) (k := 1) (thin hd _)
    (D := 2 ^ 29) (F := 2 ^ 73) (by norm_num)).trans ((ratio_pow_le (e := 1) _ (by norm_num) (by norm_num)).trans small_le))
  split_ifs with h2
  · refine (ind_neg (not_not.2 fun x y hx hy heq => ?_)).le
    have := zero_of_cond hd h2 (fun _ => x) (fun _ => y) (fun _ => ⟨hin x, hin y, hx, hy⟩) fun i => by
      rw [Fin.eq_zero i, Fin.sum_univ_one]
      exact (congrArg (cen · _) hQ).trans heq
    exact congrFun this.1 0
  · exact ind_le_one _

/-! ## Tails -/
theorem elt_tail {G : Setup} (l : Dist) (b : ℕ) (centre : l.aim.2 = 0) (pos : 0 < l.aim.1) (wide : 32 * l.aim.1 ≤ b) :
    mean (lawD (G := G) true (elt 1 (draw l))) (fun x => ind (¬ Moulin.Engine.size x ≤ b)) ≤ .ofReal (2 ^ (-210 : ℝ)) := by
  have one (i : Fin (16384 / 1)) : mean (lawOf (portLaw (G := G) true) (family fun _ : Fin (16384 / 1) => draw l))
      (fun v => ind ((b : ℝ) ≤ |(v i : ℝ)|)) ≤ .ofReal (2 ^ (-224 : ℝ)) := by
    refine (mean_map _ (fun v : Fin (16384 / 1) → ℤ => v i) fun z : ℤ => ind ((b : ℝ) ≤ |(z : ℝ)|)).symm.trans_le ?_
    rw [lawOf_family_eval, ← lawD_eq, lawD_draw, Dist.pmf, if_pos rfl, centre]
    refine (Gauss.tail_abs pos.ne' (Nat.cast_nonneg b)).trans (ENNReal.ofReal_le_ofReal ?_)
    have big : -(b : ℝ) ^ 2 / (2 * l.aim.1 ^ 2) ≤ -225 := by
      rw [div_le_iff₀ (by positivity)]; nlinarith
    have two : Real.exp (-225) ≤ 2 ^ (-225 : ℝ) := by
      rw [Real.rpow_def_of_pos two_pos]
      exact Real.exp_le_exp.2 (by nlinarith [Real.log_two_lt_d9])
    rw [show (-224 : ℝ) = 1 + -225 by norm_num, Real.rpow_add two_pos, Real.rpow_one]
    exact mul_le_mul_of_nonneg_left ((Real.exp_le_exp.2 big).trans two) zero_le_two
  rw [lawD_eq, lawOf_elt_family, mean_map]
  refine le_trans (mean_ind_mono _ fun v _ hv => ?_) ((mean_ind_exists_le univ _ fun i (v : Fin (16384 / 1) → ℤ) => (b : ℝ) ≤ |(v i : ℝ)|).trans
    ((sum_le_sum fun i _ => one i).trans ?_))
  · obtain ⟨i, hi⟩ := not_forall.1 (mt size_le_iff.2 hv)
    rw [co_poly] at hi
    split_ifs at hi with q
    · refine ⟨⟨i / 1, q.2⟩, mem_univ _, ?_⟩
      rw [nth, dif_pos q.2] at hi
      rw [← Int.cast_abs, Int.abs_eq_natAbs]
      exact_mod_cast (not_le.1 hi).le
    · exact absurd (Nat.zero_le _) hi
  · rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
      show (-210 : ℝ) = 14 + -224 by norm_num, Real.rpow_add two_pos]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))
theorem noise_width : let s := (Dist.wide 16 9062201101803).aim.1; 0 < s ∧ 32 * s ≤ (2 ^ 71 : ℕ) := by
  have e : (((Sampler.weights 16 9062201101803).map fun k : ℕ => (k : ℝ) ^ 2).sum) =
      (((Sampler.weights 16 9062201101803).map (· ^ 2)).sum : ℕ) := by
    rw [Nat.cast_list_sum, List.map_map]; exact congrArg _ (List.map_congr_left fun k _ => by simp)
  have low : 0 < ((Sampler.weights 16 9062201101803).map (· ^ 2)).sum := by decide +kernel
  have top : ((Sampler.weights 16 9062201101803).map (· ^ 2)).sum ≤ (2 ^ 60) ^ 2 := by decide +kernel
  simp only [Dist.aim, Sampler.spread, e]
  refine ⟨mul_pos (by norm_num) (Real.sqrt_pos.2 (by exact_mod_cast low)), ?_⟩
  have : √((((Sampler.weights 16 9062201101803).map (· ^ 2)).sum : ℕ) : ℝ) ≤ 2 ^ 60 :=
    Real.sqrt_le_iff.2 ⟨by positivity, by exact_mod_cast top⟩
  rw [Nat.cast_pow 2 71, Nat.cast_ofNat]
  linarith
attribute [local irreducible] Moulin.Engine.family Moulin.Engine.elt in
theorem tails : Graupel.Adaptive.Keygen.NetBack.Tails := fun G j => by
  have key : mean (lawD true (drawn j)) (fun x => ind (¬ Moulin.Engine.size (x.w .sk) ≤ 2 ^ 27)) ≤ .ofReal (2 ^ (-210 : ℝ)) := by
    refine le_of_eq_of_le ?_ (elt_tail (G := G) .small (2 ^ 27) rfl (by norm_num [Dist.aim]) (by norm_num [Dist.aim]))
    simp only [drawn, secrets, lawD_bind, lawD_pure, mean_bind, mean_pure, mean_const]
    refine (mean_map _ (fun v : Part G → O => v .sk) fun y => ind (¬ Moulin.Engine.size y ≤ 2 ^ 27)).symm.trans ?_
    rw [lawD_eq, lawOf_family_eval, ← lawD_eq]
    exact congrArg (fun p => mean (lawD true p) _) (if_pos trivial)
  have noise (i) : mean (lawD true (drawn j)) (fun x => ind (¬ Moulin.Engine.size (x.nz i) ≤ 2 ^ 71)) ≤ .ofReal (2 ^ (-210 : ℝ)) := by
    refine le_of_eq_of_le ?_ (elt_tail (G := G) (.wide 16 9062201101803) (2 ^ 71) rfl noise_width.1 noise_width.2)
    simp only [drawn, lawD_bind, lawD_pure, mean_bind, mean_pure, mean_const]
    refine (mean_map _ (fun v : Fin 176 → O => v i) fun y => ind (¬ Moulin.Engine.size y ≤ 2 ^ 71)).symm.trans ?_
    rw [lawD_eq true (family _), lawOf_family_eval, ← lawD_eq]
  refine le_trans (mean_ind_mono _ fun x _ hx => (not_and_or.1 hx).imp_right fun q => let ⟨i, hi⟩ := not_forall.1 q; ⟨i, mem_univ i, hi⟩)
    ((mean_ind_or_le ..).trans ((add_le_add key ((mean_ind_exists_le univ _ fun i (x : FirstDraws G) =>
      ¬ Moulin.Engine.size (x.nz i) ≤ 2 ^ 71).trans (sum_le_sum fun i _ => noise i))).trans ?_))
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ← ENNReal.ofReal_add (by positivity) (by positivity), show (-200 : ℝ) = 10 + -210 by norm_num, Real.rpow_add two_pos]
  refine ENNReal.ofReal_le_ofReal ?_
  have : (0 : ℝ) < 2 ^ (-210 : ℝ) := by positivity
  norm_num at this ⊢

/-! ## Two short readings -/
attribute [local irreducible] cen pos upload otherKey in
/-- The whole phase is the sum of the ciphertexts less a times the whole key, modulo Q. -/
theorem whole_cong {N : ℕ} (s : Crs (Base N)) (π V j x) {i : Fin 176} (m : i ∈ (scene (rules N N ∅ 0 0) s (task _)).cts) :
    Cong Q (otherPhase s π V j x i + (scene (rules N N ∅ 0 0) s (task _)).phase x i)
      ((π0 : ℤ) • V (.ct i) - s.a i * (otherKey s π V j x + x.w .sk)) := by
  have e : (scene (rules N N ∅ 0 0) s (task _)).first x 0 (.ct i) = upload (s.a i * x.w .sk + x.nz i + 0) := if_pos m
  have up := Hiding.upload_cong (s.a i * x.w .sk + x.nz i)
  rw [otherPhase, e, add_zero, Scene.phase]
  refine ((cong_cen Q _).add (Cong.refl ..)).trans ?_
  have := (Cong.refl Q ((π0 : ℤ) • V (.ct i) - s.a i * otherKey s π V j x + (x.nz i - cen π0 (pos Q (s.a i * x.w .sk + x.nz i))))).sub up
  convert this using 1
  · rw [smul_sub]; abel
  · ring
theorem agrees : Agrees := fun N s π V j j' x x' ker short short' i m => by
  let D := scene (rules N N ∅ 0 0) s (task _)
  have zero : (0 : Fin 176) ∈ D.cts := mem_filter.2 ⟨mem_univ _, Nat.succ_pos 94⟩
  have diff (k) (m : k ∈ D.cts) := (whole_cong s π V j x m).sub (whole_cong s π V j' x' m)
  have near (k) (m : k ∈ D.cts) := (size_sub_le _ _).trans (add_le_add (short.2 k m) (short'.2 k m))
  have same : otherKey s π V j x + x.w .sk - (otherKey s π V j' x' + x'.w .sk) = 0 := by
    refine ker _ _ ((size_sub_le ..).trans (add_le_add short.1 short'.1)) (near 0 zero) (cen_eq_zero_iff.2 ?_)
    have := (Cong.refl Q (s.a 0 * (otherKey s π V j x + x.w .sk - (otherKey s π V j' x' + x'.w .sk)))).add (diff 0 zero)
    refine this.trans ?_
    rw [show s.a 0 * _ + _ = 0 by ring]
    exact Cong.refl ..
  have := diff i m
  rw [sub_eq_zero.1 same, sub_self] at this
  exact sub_eq_zero.1 ((cen_self ((Nat.mul_le_mul_left 2 (near i m)).trans_lt (by norm_num))).symm.trans (cen_eq_zero_iff.2 this))
end Moulin.Engine.Reading
