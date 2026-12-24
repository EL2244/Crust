import Ml87.Glaze.Moulin.Engine.Rules
import Ml87.Glaze.Moulin.Proof.Engine.RulesSpec
import Ml87.Glaze.Moulin.Proof.Engine.FactsCong
import Ml87.Glaze.Moulin.Proof.Engine.HintPi
import Ml87.Glaze.Moulin.Proof.Engine.TailDefs
import Ml87.Glaze.Moulin.Proof.Engine.TailSub
-- A copy of `Moulin.Proof.Engine.TailRes`, cut to what is used here, with no constant changed.
open Common Common.Subgaussian Moulin.Base
noncomputable section
namespace Moulin.Engine.Tail
open Classical Finset Real
open scoped ENNReal
open _root_.Common (gauss)
open Common.Subgaussian (pi)
open Moulin.Engine.Hint (upto)
variable {κ : Type} [Fintype κ]

theorem upto_cast {n p : ℕ} [NeZero p] (hn : 0 < n) (h : p ∣ n) :
    (upto n).map (fun z : ℤ => (z : ZMod p)) = PMF.uniformOfFintype (ZMod p) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [upto, PMF.map_comp]
  refine Eq.trans ?_ (flat_map_onto (α := ZMod (m + 1)) (ZMod.castHom h (ZMod p)).toAddMonoidHom
    (ZMod.castHom_surjective h))
  congr 1
  funext i
  simp only [Function.comp, Int.cast_natCast]
  exact (ZMod.natCast_val (n := m + 1) i)
theorem pi_flat {β : Type} [Fintype β] [Nonempty β] :
    Subgaussian.pi (fun _ : κ => PMF.uniformOfFintype β) = PMF.uniformOfFintype (κ → β) := by
  ext y
  simp only [pi_apply, PMF.uniformOfFintype_apply, prod_const, card_univ, Fintype.card_fun, Nat.cast_pow,
    ENNReal.inv_pow]
theorem cong_fin {p : ℕ} {x y : O} : Cong p x y ↔ ∀ i : Fin 16384, (co x i : ZMod p) = co y i := by
  simp only [cong_iff, ZMod.intCast_eq_intCast_iff]
  refine ⟨fun h i => h i, fun h i => ?_⟩
  by_cases hi : i < 16384
  · exact h ⟨i, hi⟩
  · rw [co_eq_zero x (not_lt.1 hi), co_eq_zero y (not_lt.1 hi)]
theorem res_flat' {n p : ℕ} [NeZero p] (hn : 0 < n) (hp : p ∣ n) {sk u : O} (h : Cong p (sk * u) 1) (nz : κ → O)
    (g : (κ × Fin 16384 → ZMod p) → ℝ≥0∞) :
    mean (Subgaussian.pi fun _ : κ × Fin 16384 => upto n) (fun a => g fun j => co (elems a j.1 * sk + nz j.1) j.2) =
      mean (Subgaussian.pi fun _ => PMF.uniformOfFintype (ZMod p)) g := by
  let T (w : κ × Fin 16384 → ZMod p) (j : κ × Fin 16384) : ZMod p :=
    co (elems (fun j => ((w j).val : ℤ)) j.1 * sk + nz j.1) j.2
  have hT : Function.Injective T := fun w w' e => funext fun j => by
    have h1 : Cong p (elems (fun j => ((w j).val : ℤ)) j.1 * sk + nz j.1)
        (elems (fun j => ((w' j).val : ℤ)) j.1 * sk + nz j.1) := cong_fin.2 fun i => congrFun e (j.1, i)
    have h2 := (h1.sub (Cong.refl p (nz j.1))).mul (Cong.refl p u)
    rw [add_sub_cancel_right, add_sub_cancel_right, mul_assoc, mul_assoc] at h2
    have h3 := (((Cong.refl p _).mul h).symm.trans h2).trans ((Cong.refl p _).mul h)
    rw [mul_one, mul_one] at h3
    simpa only [co_elems, Int.cast_natCast, ZMod.natCast_zmod_val] using cong_fin.1 h3 j.2
  have e (a : κ × Fin 16384 → ℤ) : (fun j : κ × Fin 16384 => (co (elems a j.1 * sk + nz j.1) j.2 : ZMod p)) =
      T fun j => a j := funext fun j => by
    refine cong_fin.1 (((cong_fin.2 fun i => ?_).mul (Cong.refl p sk)).add (Cong.refl p _)) j.2
    simp only [co_elems, Int.cast_natCast, ZMod.natCast_zmod_val]
  simp only [e]
  rw [← Base.mean_map _ (fun (a : κ × Fin 16384 → ℤ) j => (a j : ZMod p)) fun w => g (T w),
    ← pi_map _ fun _ (z : ℤ) => (z : ZMod p), upto_cast hn hp, pi_flat]
  exact @mean_flat_perm _ (_) _ (Equiv.ofBijective T (Finite.injective_iff_bijective.1 hT)) g
instance : NeZero π0 := ⟨by decide⟩
theorem ph_proxy {sk : O} (h : Unit0 sk) {s : ℝ} (hs : 0 < s) :
    Proxy ((Subgaussian.pi fun _ : κ × Fin 16384 => upto Q).bind fun a => (Subgaussian.pi fun _ : κ × Fin 16384 => gauss s 0).map (a, ·))
      (fun r (j : κ × Fin 16384) => (co (elems r.2 j.1 - cen π0 (pos Q (elems r.1 j.1 * sk + elems r.2 j.1))) j.2 : ℝ))
      (s ^ 2 + (π0 : ℕ) ^ 2 / 12) := by
  intro b
  obtain ⟨u, hu⟩ := h
  have hQ : π0 ∣ Q := ((dvd_mul_right _ _).mul_right _).mul_right _
  have e (x y : O) (i : Fin 16384) :
      (co (x - cen π0 (pos Q y)) i : ℝ) = co x i - ((co y i : ZMod π0).valMinAbs : ℝ) := by
    rw [co_sub, cen_congr ((cong_pos Q y).of_dvd hQ), cen, co_onCo, if_pos i.2, Int.cast_sub]
  simp only [Base.mean_bind, Base.mean_map, e, co_elems, mul_sub, sum_sub_distrib]
  simp only [sub_eq_add_neg, exp_add, ENNReal.ofReal_mul (exp_pos _).le]
  rw [Base.mean_comm]
  simp only [Base.mean_mul]
  have h1 := (proxy_centred (n := π0) (by decide)).pi (ι := κ × Fin 16384) fun j => -b j
  simp only [neg_mul, sum_neg_distrib, neg_sq] at h1
  refine (Base.mean_mono _ fun z _ => mul_le_mul_right ((res_flat' (by decide) hQ hu (elems z)
    fun w => .ofReal (exp (-∑ j, b j * (w j).valMinAbs))).trans_le h1) _).trans ?_
  simp only [mul_comm (ENNReal.ofReal (exp (∑ _, _)))]
  rw [Base.mean_mul]
  refine (mul_le_mul_right ((proxy_gauss hs).pi b) _).trans_eq ?_
  rw [← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add]
  congr 2; ring
theorem card_grid (n : ℕ) : (Fintype.card (Fin n × Fin 16384) : ℝ) = n * 16384 := by
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Nat.cast_mul, Nat.cast_ofNat]
theorem le_pow2 {x : ℝ} (h : 98 ≤ x) : ENNReal.ofReal (exp (-x)) ≤ pow2 (-140) := by
  refine ENNReal.ofReal_le_ofReal ?_
  rw [rpow_def_of_pos two_pos]
  exact exp_le_exp.2 (by linarith [log_two_lt_d9])
theorem ph_tail {sk : O} (h : Unit0 sk) : mean (Subgaussian.pi fun _ : Fin 176 × Fin 16384 => upto Q) (fun a =>
    mean (Subgaussian.pi fun _ : Fin 176 × Fin 16384 => gauss (Dist.wide 16 9062201101803).aim.1 0) fun z =>
      if (len2 (fun k => elems z k - cen π0 (pos Q (elems a k * sk + elems z k))) : ℝ) ≤ (2 ^ (59.05 : ℝ)) ^ 2 then 0 else 1) ≤
    pow2 (-140) := by
  have hw : Sampler.weights 16 9062201101803 = [1, 6, 41, 281, 1926, 13201, 90481, 620166,
      4250681, 29134601, 199691526, 1368706081, 9381251041, 64300051206,
      440719107401, 3020733700601, 9062201101803] := by decide +kernel
  have hs : (Dist.wide 16 9062201101803).aim.1 ^ 2 = 13.2 ^ 2 * 91446778649650969693940600 := by
    rw [Dist.aim, Sampler.spread, hw, mul_pow, sq_sqrt (by norm_num)]; norm_num
  have h0 : 0 < (Dist.wide 16 9062201101803).aim.1 := by rw [Dist.aim, Sampler.spread, hw]; norm_num
  have h2 : (2 : ℝ) ^ 118 * 1.0717 ≤ (2 ^ (59.05 : ℝ)) ^ 2 := by
    rw [← rpow_natCast _ 2, ← rpow_mul (by norm_num), show (59.05 : ℝ) * (2 : ℕ) = (118 : ℕ) + ((10 : ℕ) : ℝ)⁻¹ by norm_num,
      rpow_add (by norm_num), rpow_natCast]
    refine mul_le_mul_of_nonneg_left (le_of_pow_le_pow_left₀ (n := 10) (by norm_num) (by positivity) ?_) (by positivity)
    rw [rpow_inv_natCast_pow (by norm_num) (by norm_num)]; norm_num
  have := (ph_proxy (κ := Fin 176) h h0).len (by positivity) (y := 0.015) (T := (2 ^ (59.05 : ℝ)) ^ 2) (by norm_num)
    (by rw [hs, card_grid]; refine le_trans ?_ h2; norm_num)
  simp only [Base.mean_bind, Base.mean_map, card_grid] at this
  simp only [len2_co, Int.cast_sum, Int.cast_pow]
  exact this.trans (le_pow2 (by norm_num))
theorem v_tail : mean (Subgaussian.pi fun _ : Fin 4 × Fin 16384 => gauss 4.2 0) (fun x => if len2 (elems x) ≤ 1120 ^ 2 then 0 else 1) ≤
    pow2 (-140) := by
  have := ((proxy_gauss (s := 4.2) (by norm_num)).pi (ι := Fin 4 × Fin 16384)).len (by norm_num) (y := 0.084)
    (T := 1120 ^ 2) (by norm_num) (by rw [card_grid]; norm_num)
  rw [card_grid] at this
  refine le_trans (le_of_eq (Base.mean_congr _ fun x _ => ?_)) (this.trans (le_pow2 (by norm_num)))
  simp only [len2_co, co_elems]
  exact if_congr (by exact_mod_cast Iff.rfl) rfl rfl
end Moulin.Engine.Tail
