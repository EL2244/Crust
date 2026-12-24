import Quantum.Proof.RangeDepthRotBase
/-! # The quarter turn of the empty database -/
noncomputable section
namespace Quantum.Deep.Rot
open Classical Matrix Finset
variable {B C Y U A : Type} [Fintype B] [Fintype C] [Fintype Y] [Fintype U] [Fintype A]

/-- The amplitude of one cell after a turn by t. -/
def amp (Y : Type) [Fintype Y] (t : ℝ) : Option Y → ℂ
  | none => Real.cos t
  | some _ => Real.sin t * (√(Fintype.card Y) : ℝ)⁻¹
def amp' (Y : Type) [Fintype Y] (t : ℝ) : Option Y → ℂ
  | none => -Real.sin t
  | some _ => Real.cos t * (√(Fintype.card Y) : ℝ)⁻¹
theorem deriv_amp (t : ℝ) (y : Option Y) : HasDerivAt (fun t => amp Y t y) (amp' Y t y) t := by
  cases y with
  | none => simpa [amp, amp'] using (Real.hasDerivAt_cos t).ofReal_comp
  | some y => exact (Real.hasDerivAt_sin t).ofReal_comp.mul_const _
theorem turn_amp [Nonempty Y] (t : ℝ) (y : Option Y) : ∑ y', turn y y' * amp Y t y' = amp' Y t y := by
  have h : ((√(Fintype.card Y) : ℝ) : ℂ) * (√(Fintype.card Y) : ℝ) = Fintype.card Y := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _)]; simp
  have h0 : (Fintype.card Y : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have h1 : ((√(Fintype.card Y) : ℝ) : ℂ) ≠ 0 := fun e => h0 (by rw [← h, e, mul_zero])
  cases y with
  | none =>
    simp only [Fintype.sum_option, turn, amp, amp', zero_mul, zero_add, sum_const, card_univ, nsmul_eq_mul, Complex.ofReal_inv]
    rw [← h]; field_simp
  | some y => simp [Fintype.sum_option, turn, amp, amp', mul_comm]
theorem gen_amp [Nonempty Y] (t : ℝ) (D' : DB C Y) : ∑ D, gen univ D' D * ∏ c, amp Y t (D c) =
    ∑ x, (∏ c ∈ univ.erase x, amp Y t (D' c)) * amp' Y t (D' x) := by
  simp only [gen, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [← turn_amp, mul_sum]
  symm
  refine sum_of_injOn (fun y => Function.update D' x y) (fun y _ y' _ e => Function.update_injective D' x e)
    (fun _ _ => mem_univ _) (fun D _ hD => ?_) fun y _ => ?_
  · rw [if_neg, zero_mul]
    intro h
    refine hD ⟨D x, mem_coe.2 (mem_univ _), funext fun c => ?_⟩
    by_cases e : c = x
    · subst e; simp
    · simp only [Function.update_of_ne e, h c e]
  · rw [if_pos fun c e => (Function.update_of_ne e _ _).symm, ← mul_prod_erase univ _ (mem_univ x), Function.update_self,
      show ∏ c ∈ univ.erase x, amp Y t (Function.update D' x y c) = ∏ c ∈ univ.erase x, amp Y t (D' c) from
        prod_congr rfl fun c hc => by rw [Function.update_of_ne (ne_of_mem_erase hc)]]
    ring
theorem turn_skew (y y' : Option Y) : star (turn y' y) = -turn y y' := by
  cases y <;> cases y' <;> simp [turn]
theorem gen_skew (D D' : DB C Y) : star (gen univ D' D) = -gen univ D D' := by
  simp only [gen, star_sum, ← sum_neg_distrib]
  refine sum_congr rfl fun x _ => ?_
  by_cases h : ∀ c, c ≠ x → D' c = D c
  · rw [if_pos h, if_pos fun c e => (h c e).symm, turn_skew]
  · rw [if_neg h, if_neg fun h' => h fun c e => (h' c e).symm]; simp
omit [Fintype B] [Fintype U] in
theorem genR_skew : (genR fun _ => univ : Matrix (Real B C Y U A) (Real B C Y U A) ℂ)ᴴ = -genR fun _ => univ := by
  ext i i'
  rw [conjTranspose_apply, Matrix.neg_apply]
  unfold genR
  by_cases h : i.1 = i'.1 ∧ i.2.2 = i'.2.2
  · rw [if_pos h, if_pos ⟨h.1.symm, h.2.symm⟩, gen_skew]
  · rw [if_neg h, if_neg fun h' => h ⟨h'.1.symm, h'.2.symm⟩]; simp
theorem genR_mulVec (φ : B → (A → U) → ℂ) (f : DB C Y → ℂ) (i : Real B C Y U A) :
    ((genR fun _ => univ) *ᵥ fun i : Real B C Y U A => φ i.1 i.2.2 * f i.2.1) i =
      φ i.1 i.2.2 * ∑ D, gen univ i.2.1 D * f D := by
  simp only [mulVec, dotProduct, genR, Fintype.sum_prod_type, ite_mul, zero_mul, ite_and]
  rw [sum_eq_single i.1 (fun b _ e => by simp [e.symm]) (by simp), mul_sum]
  refine sum_congr rfl fun D _ => ?_
  rw [sum_eq_single i.2.2 (fun b _ e => by simp [e.symm]) (by simp)]
  simp only [if_true]; ring
end Quantum.Deep.Rot

namespace Quantum.Deep
open Classical Matrix Finset Rot
theorem rotStart : RotStart := by
  intro B C Y U A _ _ _ _ _ _ φ
  have key := flow (genR_skew (B := B) (C := C) (Y := Y) (U := U) (A := A)) (c := 0)
    (v := fun t i => φ i.1 i.2.2 * ∏ c, amp Y t (i.2.1 c))
    (v' := fun t i => φ i.1 i.2.2 * ∑ x, (∏ c ∈ univ.erase x, amp Y t (i.2.1 c)) * amp' Y t (i.2.1 x))
    (fun r => hasDerivAt_pi.2 fun i => by
      have := HasDerivAt.fun_finsetProd (u := univ) fun c _ => deriv_amp r (i.2.1 c)
      exact this.const_mul _)
    (fun r => by
      refine le_of_eq ?_
      rw [← Real.sqrt_zero, len]; congr 1
      refine sum_eq_zero fun i _ => ?_
      rw [Pi.sub_apply, genR_mulVec φ (fun D => ∏ c, amp Y r (D c)), gen_amp]; simp) (Real.pi / 2)
  rw [mul_zero] at key
  have key := sub_eq_zero.1 (len_zero key)
  convert key using 2
  · funext i
    by_cases h : i.2.1 = fun _ => none
    · simp [h, amp]
    · obtain ⟨c, hc⟩ := Function.ne_iff.1 h
      obtain ⟨u, hu⟩ := Option.ne_none_iff_exists'.1 hc
      rw [if_neg h, prod_eq_zero (mem_univ c) (by simp [hu, amp]), mul_zero]
  · rename_i i
    unfold emb
    by_cases h : ∃ f : C → Y, i.2.1 = some ∘ f
    · obtain ⟨f, hf⟩ := h
      rw [sum_eq_single f (fun g _ e => if_neg fun e' => e (funext fun c => Option.some_injective _
        (congrFun (e'.symm.trans hf) c))) (by simp), if_pos hf, hf]
      have : √(Fintype.card (C → Y) : ℝ) = √(Fintype.card Y) ^ Fintype.card C := by
        rw [Fintype.card_fun, Nat.cast_pow, Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity), ← mul_pow,
          Real.mul_self_sqrt (Nat.cast_nonneg _)]
      rw [this]
      simp only [amp, Function.comp_apply, Real.sin_pi_div_two, prod_const, card_univ]
      push_cast
      rw [one_mul, inv_pow, div_eq_mul_inv]
    · rw [sum_eq_zero fun f _ => if_neg fun e => h ⟨f, e⟩]
      obtain ⟨c, hc⟩ : ∃ c, i.2.1 c = none := by
        by_contra hn
        push Not at hn
        choose f hf using fun c => Option.ne_none_iff_exists'.1 (hn c)
        exact h ⟨f, funext hf⟩
      rw [prod_eq_zero (mem_univ c) (by simp [hc, amp]), mul_zero]
end Quantum.Deep
