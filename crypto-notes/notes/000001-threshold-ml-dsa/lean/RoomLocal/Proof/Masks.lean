import RoomLocal.Statement.Signer
import Rime.Proof.Figures.SampMask
import Common.Tools.Ring
import Common.Tools.Norm
import Common.Tools.Renyi
/-! # Masks, sums and the value of a mask modulo `2²⁰ - 3` -/
noncomputable section
namespace RoomLocal.Proof
open Classical Common Real
open Finset hiding image
open scoped ENNReal
open AllLive (shift)
open Rime (B Challenge le)
variable {g : ℕ}

theorem response_add (v : Fin g → Vec 5 Fp) (u u' : Fin g → Fin g → Vec 5 Fp) (j : Fin g) :
    response v (u + u') j = response v u j + response 0 u' j := by
  simp only [response, Pi.add_apply, sum_add_distrib, Pi.zero_apply]; abel
/-- A change of one mask moves the responses of its pair alone. -/
theorem response_single {a b : Fin g} (h : a < b) (d : Vec 5 Fp) (j : Fin g) :
    response 0 (Pi.single a (Pi.single b d)) j = (if j = a then d else 0) - if j = b then d else 0 := by
  have e (x y : Fin g) : (Pi.single a (Pi.single b d) : Fin g → Fin g → Vec 5 Fp) x y = if x = a ∧ y = b then d else 0 := by
    by_cases c : x = a <;> by_cases c' : y = b <;> simp [c, c']
  simp only [response, Pi.zero_apply, zero_add, e]
  congr 1
  · by_cases c : j = a <;> simp [c, h]
  · by_cases c : j = b <;> simp [c, h]
theorem exists_move {i l : Fin g} (n : l ≠ i) (d : Vec 5 Fp) :
    ∃ u', response 0 u' i = d ∧ ∀ j, j ≠ i → j ≠ l → response 0 u' j = 0 := by
  rcases lt_or_gt_of_ne n with h | h
  · exact ⟨Pi.single l (Pi.single i (-d)), by simp [response_single h, n.symm], fun j a b => by simp [response_single h, a, b]⟩
  · exact ⟨Pi.single i (Pi.single l d), by simp [response_single h, n.symm], fun j a b => by simp [response_single h, a, b]⟩
theorem masks : Masks := by
  refine fun g v => ⟨fun J i l hi hl n => ext_mean fun φ => ?_, fun u => ?_⟩
  · choose mv hm hm' using exists_move n
    simp only [mean_map, mean_bind]
    calc _ = mean (unif (Vec 5 Fp)) fun d => mean (unif _) fun u => φ (fun j : J => response v u j, response v u i + d) := by
          rw [← mean_const (unif (Vec 5 Fp)) (mean _ _)]
          refine congrArg _ (funext fun d => ?_)
          rw [← mean_unif_equiv (Equiv.addRight (mv d))]
          refine congrArg _ (funext fun u => congrArg φ (Prod.ext (funext fun j => ?_) ?_))
          · simp only [Equiv.coe_addRight, response_add]
            rw [hm' d j (fun e => hi (e ▸ j.2)) fun e => hl (e ▸ j.2), add_zero]
          · simp only [Equiv.coe_addRight, response_add, hm]
      _ = _ := by
          rw [mean_comm]
          exact congrArg _ (funext fun u => mean_unif_equiv (Equiv.addLeft (response v u i)) fun d => φ (fun j : J => response v u j, d))
  · simp only [response, sum_sub_distrib, sum_add_distrib]
    rw [sum_comm' (t' := univ) (s' := fun j => {i | i < j}) (by simp), add_sub_cancel_right]

theorem prime : Nat.Prime 1048573 := by norm_num
theorem unit {D : ℕ} (h : Scale D) : (D : Fp) * (D : Fp)⁻¹ = 1 := by
  refine ZMod.coe_mul_inv_eq_one D ((Nat.Prime.coprime_iff_not_dvd prime).2 fun d => ?_).symm
  rcases h with rfl | ⟨k, hk, rfl⟩
  · norm_num at d
  rcases (Nat.Prime.dvd_mul prime).1 d with d | d
  · norm_num at d
  · have := (Nat.Prime.dvd_factorial prime).1 (d.trans (Finset.lcm_dvd fun x hx => Nat.dvd_factorial (mem_Icc.1 hx).1 (mem_Icc.1 hx).2))
    omega
theorem bare_eq (D : ℕ) (c : Challenge) (y x : Pair) : bare D c y x = modp y.1 + (D : Fp)⁻¹ • scale c (modp x.1) := by
  rw [bare, ← scale_smul]; congr 2; funext j; exact mul_comm ..
theorem modp_sum (x : Fin g → Pair) : ∑ i, modp (x i).1 = modp (∑ i, x i).1 := by
  funext j; simp [modp, Prod.fst_sum]
theorem modp_mul (L : ℕ) (s o : Pair) : modp (L • s + o).1 = (L : Fp) • modp s.1 + modp o.1 := by
  funext j; simp [modp]
theorem sums : Sums := by
  refine ⟨prime, fun g D c y x s o hD hx => ?_⟩
  intro Z
  have u := unit hD
  have z : modp (0 : Pair).1 = 0 := by funext j; simp [modp]
  have e : ∑ i, bare D c (y i) (x i) = modp Z.1 + bare D c 0 o := by
    have : modp Z.1 = modp (∑ i, y i).1 + scale c (modp s.1) := by
      funext j; simp only [Z, modp, shift, Prod.fst_add, Pi.add_apply, Int.cast_add, cast_scale]; rfl
    simp only [bare_eq, sum_add_distrib, ← smul_sum, ← scale_sum, modp_sum, hx, modp_mul, scale_add, scale_smul, smul_add, smul_smul,
      this, z, zero_add]
    rw [mul_comm _ (D : Fp), u, one_smul, add_assoc]
  refine ⟨e, fun h => funext fun j => ?_, fun L φ hL ho => ?_⟩
  · have := size_le_iff_abs.1 h j
    rw [e, add_sub_cancel_right]
    exact (ZMod.valMinAbs_spec _ _).2 ⟨rfl, by rw [abs_le] at this; constructor <;> push_cast at * <;> omega⟩
  · have u' := unit (D := 2 ^ 10) (.inr ⟨0, by norm_num, by simp⟩)
    rw [bare_eq, bare_eq, ho, ← add_zero (L • φ), modp_mul, z, add_zero, scale_smul, smul_smul]
    congr 2
    rw [hL, Nat.cast_mul] at u ⊢
    linear_combination (((2 ^ 10 : ℕ) : Fp))⁻¹ * u - ((((2 ^ 10 : ℕ) : Fp) * L)⁻¹ * L) * u'

open Rime.Lemmas.Sampler in
/-- The moment of a value of `w` bytes modulo `p`. -/
theorem renyi_mask (w : ℕ) {a : ℝ} (ha : 0 ≤ a) :
    renyi a ((unif (B w)).map fun b => ((le b : ℕ) : Fp)) (unif _) = .ofReal (maskS 1048573 (8 * w) a) := by
  rw [renyi_eq_sum, ← Rime.Constants.moment_one 1048572 (8 * w) a ha]
  refine tsum_congr fun r => ?_
  rw [unif_apply, ZMod.card, Rime.Constants.map_eq_count _ r (fun b : B w => le b % 1048573 = r.val) fun b => ?_]
  · rw [← winCount_div, winCount]
    simp only [B, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]; rfl
  · constructor
    · intro h; rw [← h, ZMod.val_natCast]
    · intro h; rw [← ZMod.natCast_mod, h, ZMod.natCast_zmod_val]
open Rime.Lemmas.Sampler in
theorem maskValue : MaskValue := by
  rw [MaskValue, renyi_mask 10 (by norm_num)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h := maskS_le 1048573 80 16384 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have l : (2 : ℝ) ^ (-106 : ℤ) ≤ 2 ^ (-105.1 : ℝ) := by
    rw [← Real.rpow_intCast]; exact rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  refine le_trans (le_trans (le_of_eq (by norm_num)) h) (le_trans ?_ (add_one_le_exp _))
  refine le_trans ?_ (add_le_add_left (mul_le_mul_of_nonneg_left l (by norm_num)) 1)
  norm_num
end RoomLocal.Proof
