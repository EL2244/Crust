import MoulinUnaided.Proof.EngineWitness.SmallTail
open _root_.Common Common.Subgaussian Moulin.Base Moulin.Engine Moulin.Sampler
noncomputable section
namespace MoulinUnaided.Engine.Witness.Small
open Classical Finset Real
open scoped ENNReal
open _root_.Common (gauss)
open Common.Subgaussian (pi)
open Moulin.Engine.Tail (elems)
variable {G : Setup} {ι : Type} [Fintype ι]
attribute [local irreducible] elems len2 co cen pos

theorem count_tail (P : PMF ℤ) (ok : ℤ → Prop) {p : ℝ} (h0 : 0 ≤ p) (hp : mean P (fun z => if ok z then 0 else 1) ≤ .ofReal p)
    (K : ℝ) : mean (Subgaussian.pi fun _ : ι => P) (fun z => if ∑ j, (if ok (z j) then 0 else 1 : ℝ) ≤ K then 0 else 1) ≤
      .ofReal (exp (Fintype.card ι * (p / 31) - K / 32)) := by
  refine (Tail.markov _ (fun z : ι → ℤ => ∑ j, (if ok (z j) then 0 else 1 : ℝ)) (t := 1 / 32) (by norm_num) K).trans ?_
  simp only [mul_sum, ofReal_exp_sum]
  rw [Tail.mean_pi_prod (fun _ : ι => P) fun _ z => ENNReal.ofReal (exp (1 / 32 * (if ok z then 0 else 1 : ℝ)))]
  have one : mean P (fun z => ENNReal.ofReal (exp (1 / 32 * (if ok z then 0 else 1 : ℝ)))) ≤ .ofReal (exp (p / 31)) := by
    refine (Moulin.Base.mean_mono _ (g' := fun z => 1 + .ofReal (1 / 31) * if ok z then 0 else 1) fun z _ => ?_).trans ?_
    · split_ifs
      · simp
      · rw [mul_one, mul_one, ← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (by norm_num)]
        exact ENNReal.ofReal_le_ofReal
          ((exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans (by norm_num))
    · rw [Moulin.Base.mean_add, Moulin.Base.mean_const, Moulin.Base.mean_mul]
      refine (add_le_add le_rfl (mul_le_mul_right hp _)).trans ?_
      rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (by positivity)]
      exact ENNReal.ofReal_le_ofReal (by linarith [add_one_le_exp (p / 31)])
  refine (mul_le_mul_right (prod_le_prod' fun _ _ => one) _).trans (le_of_eq ?_)
  rw [prod_const, card_univ, ← ENNReal.ofReal_pow (exp_pos _).le, ← exp_nat_mul, ← ENNReal.ofReal_mul (exp_pos _).le,
    ← exp_add]
  congr 2
  ring
theorem all_tail (P : PMF ℤ) (ok : ℤ → Prop) {p : ℝ≥0∞} (hp : mean P (fun z => if ok z then 0 else 1) ≤ p) :
    mean (Subgaussian.pi fun _ : ι => P) (fun z => if ∀ j, ok (z j) then 0 else 1) ≤ Fintype.card ι * p :=
  Tail.union _ (fun j z => ok (z j)) (fun _ h => h) fun j => by
    have := Hint.mean_pi_apart (fun _ : ι => P) j (fun z => if ok z then 0 else 1) (fun _ => 1) fun _ _ => rfl
    simp only [mul_one, Moulin.Base.mean_const] at this
    exact this.trans_le hp
theorem phase_sq {z c : ℤ} (hc : |c| ≤ 4480) (hz : |(z : ℝ)| ≤ 1688849860258569) :
    ((z - ((c + z : ℤ) : ZMod π0).valMinAbs : ℤ) : ℝ) ^ 2 ≤
      4480 ^ 2 + 1125899906846513 ^ 2 * if |(z : ℝ)| ≤ 562949953416536 then 0 else 1 := by
  have h1 := ZMod.natAbs_valMinAbs_le ((c + z : ℤ) : ZMod π0)
  obtain ⟨k, hk⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ π0).1 (ZMod.coe_valMinAbs ((c + z : ℤ) : ZMod π0))
  generalize ((c + z : ℤ) : ZMod π0).valMinAbs = v at *
  rw [show π0 = 1125899906842033 from rfl] at h1 hk
  have hz' : |z| ≤ 1688849860258569 := by exact_mod_cast hz
  rw [abs_le] at hc hz'
  split_ifs with h
  · have h' : |z| ≤ 562949953416536 := by exact_mod_cast h
    rw [abs_le] at h'
    have : (z - v) ^ 2 ≤ 4480 ^ 2 := sq_le_sq' (by omega) (by omega)
    rw [mul_zero, add_zero]
    exact_mod_cast this
  · have : (z - v) ^ 2 ≤ 4480 ^ 2 + 1125899906846513 ^ 2 * 1 :=
      (sq_le_sq' (b := 1125899906846513) (by omega) (by omega)).trans (by norm_num)
    exact_mod_cast this
theorem sq_le_total (f : ι → ℤ) (i : ι) : f i ^ 2 ≤ ∑ j, f j ^ 2 :=
  single_le_sum (f := fun j => f j ^ 2) (fun _ _ => sq_nonneg _) (mem_univ i)
theorem lost_zero {b : Fin 176 → ℤ} (hb : ∀ k, |b k| ≤ 4) {x : Fin 4 × Fin 16384 → ℤ} (hx : len2 (elems x) ≤ 1120 ^ 2)
    {z : Fin 176 × Fin 16384 → ℤ} (h1 : ∀ j, |(z j : ℝ)| ≤ 1688849860258569)
    (h2 : ∑ j, (if |(z j : ℝ)| ≤ 562949953416536 then 0 else 1 : ℝ) ≤ 20000) : Tail.lost (fun k => (b k : O)) x z = 0 := by
  have hT : (2 : ℝ) ^ 118 ≤ (2 ^ (59.05 : ℝ)) ^ 2 := by
    rw [← rpow_natCast _ 2, ← rpow_mul (by norm_num), ← rpow_natCast]
    exact rpow_le_rpow_of_exponent_le one_le_two (by norm_num)
  have hs (i : Fin 16384) : |x (0, i)| ≤ 1120 := by
    refine abs_le_of_sq_le_sq ?_ (by norm_num)
    refine le_trans ?_ hx
    rw [Tail.len2_co]
    simp only [Tail.co_elems]
    exact sq_le_total x (0, i)
  refine if_pos ⟨le_trans ?_ hT, hx⟩
  rw [Tail.len2_co, Int.cast_sum]
  refine (sum_le_sum (g := fun j => 4480 ^ 2 + 1125899906846513 ^ 2 * if |(z j : ℝ)| ≤ 562949953416536 then 0 else 1) fun j _ => ?_).trans ?_
  · rw [cen_congr ((cong_pos Q _).of_dvd (show π0 ∣ Q from ⟨π1 * π2 * π3, by norm_num⟩)), co_sub, co_cen, co_add,
      ← zsmul_eq_mul, co_smul, Tail.co_elems, Tail.co_elems, Int.cast_pow]
    refine phase_sq ?_ (h1 j)
    rw [abs_mul]
    exact (mul_le_mul (hb _) (hs _) (abs_nonneg _) (by norm_num)).trans (by norm_num)
  · rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, Tail.card_grid, ← mul_sum]
    refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left h2 (by positivity))).trans ?_
    norm_num
theorem nz_tail {a e : ℝ} (ha : 0 ≤ a) (h : e * (2 * (13.2 ^ 2 * 91446778649650969693940600)) ≤ a ^ 2) :
    mean ((Dist.wide 16 9062201101803).pmf true) (fun z => if |(z : ℝ)| ≤ a then 0 else 1) ≤ .ofReal (2 * exp (-e)) := by
  have hs : (Dist.wide 16 9062201101803).aim.1 ^ 2 = 13.2 ^ 2 * 91446778649650969693940600 := by
    rw [aim_sq, show ((weights 16 9062201101803).map (· ^ 2)).sum = 91446778649650969693940600 by decide +kernel]
    norm_num
  have h0 : 0 < (Dist.wide 16 9062201101803).aim.1 := lt_of_le_of_ne (by rw [Dist.aim, spread]; positivity) fun h => by
    rw [← h] at hs; norm_num at hs
  refine (gauss_tail h0 ha).trans ?_
  rw [ENNReal.ofReal_mul two_pos.le, ENNReal.ofReal_ofNat]
  refine mul_le_mul_right (ENNReal.ofReal_le_ofReal ?_) _
  rwa [exp_le_exp, neg_le_neg_iff, le_div_iff₀ (by positivity), hs]
theorem _root_.MoulinUnaided.Engine.Witness.long_small (s : Crs G) (b : Fin 176 → ℤ) (hb : ∀ k, |b k| ≤ 4)
    (ha : ∀ k, s.a k = (b k : O)) : long false s ≤ 1 / 2 ^ 40 := by
  have two (k : ℕ) {e : ℝ} (h : k ≤ e) : exp (-e) ≤ 1 / 2 ^ k := by
    rw [exp_neg, one_div, inv_le_inv₀ (exp_pos _) (by positivity)]
    refine le_trans ?_ (exp_le_exp.2 h)
    rw [← mul_one (k : ℝ), exp_nat_mul]
    exact pow_le_pow_left₀ two_pos.le (by linarith [add_one_le_exp (1 : ℝ)]) k
  have near : 2 * exp (-9) ≤ 1 / 256 := by linarith [two 9 (e := 9) (by norm_num)]
  have far := two 80 (e := 80) (by norm_num)
  have p1 : pow2 (-140) ≤ .ofReal (1 / 2 ^ 43) :=
    ENNReal.ofReal_le_ofReal ((Tail.two_rpow_le (e := 140) (by norm_num)).trans (by norm_num))
  have p2 := all_tail (ι := Fin 176 × Fin 16384) _ _ (nz_tail (a := 1688849860258569) (e := 80) (by norm_num) (by norm_num))
  have p3 := count_tail (ι := Fin 176 × Fin 16384) _ _ (by norm_num)
    ((nz_tail (a := 562949953416536) (e := 9) (by norm_num) (by norm_num)).trans (ENNReal.ofReal_le_ofReal near)) 20000
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _), Tail.card_grid] at p2
  rw [Tail.card_grid] at p3
  replace p2 := p2.trans (ENNReal.ofReal_le_ofReal (q := 1 / 2 ^ 43) (by push_cast; linarith))
  replace p3 := p3.trans (ENNReal.ofReal_le_ofReal (q := 1 / 2 ^ 43)
    ((exp_le_exp.2 (by norm_num)).trans ((two 43 (e := 43) (by norm_num)).trans (by norm_num))))
  have main : long true s ≤ .ofReal (1 / 2 ^ 43) + (.ofReal (1 / 2 ^ 43) + .ofReal (1 / 2 ^ 43)) := by
    rw [Tail.long_eq, funext ha]
    refine le_trans (Moulin.Base.mean_mono _ (g' := fun x => (if len2 (elems x) ≤ 1120 ^ 2 then 0 else 1) +
      (.ofReal (1 / 2 ^ 43) + .ofReal (1 / 2 ^ 43))) fun x _ => ?_) ?_
    · have le1 (z) : Tail.lost (fun k => (b k : O)) x z ≤ 1 := by unfold Tail.lost; split_ifs <;> simp
      split_ifs with hx
      · rw [zero_add]
        refine le_trans ?_ (add_le_add p2 p3)
        rw [← Moulin.Base.mean_add]
        refine Moulin.Base.mean_mono _ fun z _ => ?_
        split_ifs with h1 h2
        · exact (lost_zero hb hx h1 h2).trans_le zero_le
        · exact (le1 z).trans le_add_self
        · exact (le1 z).trans le_self_add
        · exact (le1 z).trans le_self_add
      · exact (Moulin.Base.mean_le_one _ le1).trans le_self_add
    · rw [Moulin.Base.mean_add, Moulin.Base.mean_const]
      exact add_le_add (Tail.v_tail.trans p1) le_rfl
  refine (Tail.long_false s).trans ((mul_le_mul_right main _).trans ?_)
  rw [show (1 / 2 ^ 40 : ℝ≥0∞) = .ofReal (1 / 2 ^ 40) by
      rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_pow two_pos.le]; simp,
    ← ENNReal.ofReal_add (by norm_num) (by norm_num), ← ENNReal.ofReal_add (by norm_num) (by norm_num),
    ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul two_pos.le]
  exact ENNReal.ofReal_le_ofReal (by norm_num)
end MoulinUnaided.Engine.Witness.Small
