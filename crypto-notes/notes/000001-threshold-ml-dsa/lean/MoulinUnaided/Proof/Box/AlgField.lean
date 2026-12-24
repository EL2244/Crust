import MoulinUnaided.Proof.Box.AlgSpec
open Moulin Moulin.Proof
noncomputable section
namespace MoulinUnaided.Box.Alg
open Classical Finset Function Shared.Games Common
open scoped ENNReal
variable {α β : Type}

theorem avg_unif_eq [Fintype α] [Nonempty α] (g : α → ℝ≥0∞) :
    avg (unif α) g = ∑ a, (Fintype.card α : ℝ≥0∞)⁻¹ * g a := by
  simp only [avg, PMF.uniformOfFintype_apply, tsum_fintype]
theorem avg_unif_onto [Fintype α] [Fintype β] [AddCommGroup α] [AddCommGroup β] (f : α →+ β) (hf : Surjective f)
    (g : β → ℝ≥0∞) : avg (unif α) (fun a => g (f a)) = avg (unif β) g := by
  have h (b : β) : avg (unif α) (fun a => g (f a)) = avg (unif α) fun a => g (f a + b) := by
    obtain ⟨c, rfl⟩ := hf b
    simp only [avg_unif_eq, ← map_add]
    exact (Equiv.sum_comp (Equiv.addRight c) fun a => (Fintype.card α : ℝ≥0∞)⁻¹ * g (f a)).symm
  have one (γ : Type) [Fintype γ] [Nonempty γ] (x : ℝ≥0∞) : ∑ _ : γ, (Fintype.card γ : ℝ≥0∞)⁻¹ * x = x := by
    rw [sum_const, card_univ, nsmul_eq_mul, ← mul_assoc, ENNReal.mul_inv_cancel (by simp) (by simp), one_mul]
  rw [← one β (avg _ fun a => g (f a)), sum_congr rfl fun b _ => congrArg _ (h b), ← one α (avg (unif β) g)]
  simp only [avg_unif_eq, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [← Equiv.sum_comp (Equiv.addLeft (f a)) fun b => (Fintype.card α : ℝ≥0∞)⁻¹ * ((Fintype.card β : ℝ≥0∞)⁻¹ * g b)]
  exact sum_congr rfl fun b _ => mul_left_comm _ _ _

theorem card_F3 : Fintype.card Moulin.F = Moulin.P ^ 3 := by
  rw [← Nat.card_eq_fintype_card, Nat.card_congr coords.toEquiv, Nat.card_fun, Nat.card_zmod, Nat.card_eq_fintype_card,
    Fintype.card_fin]
theorem _root_.MoulinUnaided.Box.spreads : Spreads := ⟨card_F3, fun ι _ e F he => by
  refine avg_unif_onto (AddMonoidHom.mk' (fun a : ι → Moulin.F => ∑ i, a i * e i) fun a a' => ?_) (fun y => ?_) F
  · simp only [Pi.add_apply, add_mul, sum_add_distrib]
  · obtain ⟨j, hj⟩ := ne_iff.1 he
    refine ⟨Pi.single j (y / e j), ?_⟩
    simp only [AddMonoidHom.mk'_apply, Pi.single_apply, ite_mul, zero_mul, sum_ite_eq', mem_univ, if_true]
    exact div_mul_cancel₀ _ hj⟩

theorem miss_shift (v : KeyVec Fp) (tk : Fin 3 → Fp) (x : Auth Fp) (b : Fin 982) :
    (Auth.of v tk (tagged tk v) + x).miss b =
      elem tk * elem (x.v b) + elem x.tk * (elem (v b) + elem (x.v b)) - elem (x.tg b) := by
  show elem (tk + x.tk) * elem (v b + x.v b) - elem (coords (elem tk * elem (v b)) + x.tg b) = _
  rw [map_add, map_add, map_add, LinearEquiv.symm_apply_apply]
  ring
theorem kap_eq_zero {x : Auth Fp} (h1 : x.v = 0) (h2 : x.tk = 0) (h3 : x.tg = 0) : x = 0 := by
  funext p
  rcases p with ⟨b, a⟩ | a | ⟨b, a⟩
  exacts [congrFun (congrFun h1 b) a, congrFun h2 a, congrFun (congrFun h3 b) a]
theorem _root_.MoulinUnaided.Box.shifts : Shifts := fun v x => by
  refine ⟨fun tk b => ?_, fun tk hx hv h => ?_, fun hv tk tk' h h' => ?_⟩
  · show elem tk * elem (v b) - elem (coords (elem tk * elem (v b))) = 0
    rw [LinearEquiv.symm_apply_apply, sub_self]
  · have e (b) : elem (x.tg b) = elem x.tk * elem (v b) := by
      have := (miss_shift v tk x b).symm.trans (h b)
      rw [hv, Pi.zero_apply, map_zero] at this
      linear_combination -this
    have hk : elem x.tk ≠ 0 := fun h0 => hx (kap_eq_zero hv (elem.map_eq_zero_iff.1 h0)
      (funext fun b => elem.map_eq_zero_iff.1 (by rw [e, h0, zero_mul])))
    funext b
    rw [Auth.ratio, e, mul_div_cancel_left₀ _ hk, LinearEquiv.apply_symm_apply]
  · obtain ⟨b, hb⟩ := ne_iff.1 hv
    refine elem.injective (mul_right_cancel₀ (mt elem.map_eq_zero_iff.1 hb) ?_)
    linear_combination (miss_shift v tk x b).symm.trans (h b) - (miss_shift v tk' x b).symm.trans (h' b)
end MoulinUnaided.Box.Alg
