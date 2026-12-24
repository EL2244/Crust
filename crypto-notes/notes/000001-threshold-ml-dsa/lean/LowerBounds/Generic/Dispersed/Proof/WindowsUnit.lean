import LowerBounds.Generic.Dispersed.Proof.Windows
/-! # The matrix of the windows is invertible -/
namespace LowerBounds.Generic.Dispersed
open Finset Polynomial Matrix
variable {N f g : ℕ}

theorem node_cast_injective {p : ℕ} (hN : N ≤ p) : Function.Injective fun i => (node N i : ZMod p) := fun i j h => by
  have h' : ((i.val : ℕ) : ZMod p) = (j.val : ℕ) := by
    simp only [node, Int.cast_sub, Int.cast_natCast, sub_left_inj] at h; exact h
  have := (ZMod.natCast_eq_natCast_iff' _ _ _).1 h'
  have hi := i.isLt; have hj := j.isLt
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
  exact Fin.ext this

theorem card_places (r : Fin g) : #(places f r) = f + 1 := by
  have hr := r.isLt
  rw [← card_map Fin.valEmbedding, ← show #(Icc r.val (r.val + f)) = f + 1 by simp; omega]
  congr 1
  ext x
  simp only [places, mem_map, mem_filter, mem_univ, true_and, Fin.valEmbedding_apply, mem_Icc]
  exact ⟨fun ⟨t, ht, e⟩ => e ▸ ht, fun h => ⟨⟨x, by omega⟩, h, rfl⟩⟩

variable {a : Fin (f + g) → Fin N}
theorem node_a_injective (ha : StrictMono a) : Function.Injective fun t => node N (a t) :=
  (node_injective N).comp ha.injective
theorem card_window (ha : StrictMono a) (r : Fin g) : #(window a r) = f + 1 := by
  rw [window, card_image_of_injective _ (node_a_injective ha), card_places]
theorem sum_window {M : Type} [AddCommMonoid M] (ha : StrictMono a) (r : Fin g) (φ : ℤ → M) :
    ∑ x ∈ window a r, φ x = ∑ t ∈ places f r, φ (node N (a t)) := sum_image (node_a_injective ha).injOn
theorem window_injOn {p : ℕ} (hN : N ≤ p) (r : Fin g) : Set.InjOn (Int.cast : ℤ → ZMod p) (window a r) := fun x hx y hy e => by
  obtain ⟨k, -, rfl⟩ := mem_image.1 hx
  obtain ⟨l, -, rfl⟩ := mem_image.1 hy
  rw [node_cast_injective hN e]

theorem clear_ne_zero {p : ℕ} [Fact p.Prime] {A : Finset ℤ} (inj : Set.InjOn (Int.cast : ℤ → ZMod p) A) :
    (clear A : ZMod p) ≠ 0 := fun h => by
  have h1 : clear A ∣ ∏ x ∈ A, (gaps A x).natAbs := Finset.lcm_dvd fun x hx => dvd_prod_of_mem _ hx
  have h2 : p ∣ ∏ x ∈ A, (gaps A x).natAbs := ((ZMod.natCast_eq_zero_iff _ _).1 h).trans h1
  obtain ⟨x, hx, h3⟩ := (Prime.dvd_finsetProd_iff (Nat.prime_iff.1 Fact.out) _).1 h2
  exact gaps_ne_zero inj hx ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 (Int.natCast_dvd.2 h3))

theorem invertible : Invertible := fun N f g p a ha hp hN => by
  have := Fact.mk hp
  rw [← isUnit_iff_isUnit_det, ← mulVec_injective_iff_isUnit]
  suffices h : ∀ c : Fin g → ZMod p, ((theta a).map (Int.cast : ℤ → ZMod p)) *ᵥ c = 0 → c = 0 from fun c c' e =>
    sub_eq_zero.1 (h _ (by rw [mulVec_sub, e, sub_self]))
  intro c hc
  let v : Fin (f + g) → ZMod p := fun t => node N (a t)
  have hv : Function.Injective v := (node_cast_injective hN).comp ha.injective
  let F : (ZMod p)[X] := ∑ j, C (c j) * X ^ (f + j.val)
  let low : Finset (Fin (f + g)) := {t | t.val < f}
  have hlow : #low = f := by
    refine (card_map Fin.valEmbedding).symm.trans ((congrArg card ?_).trans (card_range f))
    ext x
    simp only [low, mem_map, mem_filter, mem_univ, true_and, Fin.valEmbedding_apply, mem_range]
    exact ⟨fun ⟨t, ht, e⟩ => e ▸ ht, fun h => ⟨⟨x, by omega⟩, h, rfl⟩⟩
  let F0 := Lagrange.interpolate low v fun t => F.eval (v t)
  have hF0 : F0.degree < f := (Lagrange.degree_interpolate_lt _ hv.injOn).trans_eq (congrArg _ hlow)
  have hF : F.degree < (f + g : ℕ) := by
    refine (degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff (WithBot.bot_lt_coe _)).2 fun j _ => ?_)
    exact (degree_C_mul_X_pow_le _ _).trans_lt (by exact_mod_cast Nat.add_lt_add_left j.isLt f)
  have hwin : ∀ r : Fin g, ∑ t ∈ places f r, (F - F0).eval (v t) / (gaps (window a r) (node N (a t)) : ZMod p) = 0 := by
    intro r
    have inj : Set.InjOn (Int.cast : ℤ → ZMod p) (window a r) := window_injOn hN r
    have h0 := dd_low (card_window ha r) inj F0 hF0
    have h1 : ∑ x ∈ window a r, F.eval (x : ZMod p) / (gaps (window a r) x : ZMod p) = 0 := by
      have h2 := congrFun hc r
      simp only [mulVec, dotProduct, theta, map_apply, Int.cast_mul, Int.cast_natCast, mul_assoc, ← mul_sum,
        Pi.zero_apply] at h2
      rw [← (mul_eq_zero.1 h2).resolve_left (clear_ne_zero inj)]
      simp only [F, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, sum_div]
      rw [sum_comm]
      refine sum_congr rfl fun j _ => ?_
      have := dd_eq (K := ZMod p) f (f + j.val) _ (card_window ha r) inj
      rw [if_neg (by omega), Nat.add_sub_cancel_left, dd] at this
      simp only [mul_div_assoc, ← mul_sum, this, mul_comm]
    rw [← sum_window ha r fun x => (F - F0).eval (x : ZMod p) / (gaps (window a r) x : ZMod p)]
    simp only [eval_sub, sub_div, sum_sub_distrib, h0, h1, sub_self]
  have roots : ∀ n (t : Fin (f + g)), t.val = n → (F - F0).eval (v t) = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro t ht
      by_cases h : t.val < f
      · rw [eval_sub, Lagrange.eval_interpolate_at_node _ hv.injOn (by simpa [low] using h), sub_self]
      · have hlt := t.isLt
        let r : Fin g := ⟨t.val - f, by omega⟩
        have hm : t ∈ places f r := by simp only [places, mem_filter, mem_univ, true_and, r]; omega
        have := hwin r
        rw [sum_eq_single_of_mem t hm fun s hs hne => ?_] at this
        · exact (div_eq_zero_iff.1 this).resolve_right
            (gaps_ne_zero (window_injOn hN r) (mem_image_of_mem _ hm))
        · have h1 : s.val ≠ t.val := fun e => hne (Fin.ext e)
          simp only [places, mem_filter, mem_univ, true_and, r] at hs
          rw [ih s.val (by omega) s rfl, zero_div]
  have hz : F - F0 = 0 := by
    refine eq_zero_of_degree_lt_of_eval_index_eq_zero univ hv.injOn ?_ fun t _ => roots _ t rfl
    rw [card_univ, Fintype.card_fin]
    exact (degree_sub_le _ _).trans_lt (max_lt hF (hF0.trans_le (by exact_mod_cast Nat.le_add_right f g)))
  funext j
  have := congrArg (fun q => coeff q (f + j.val)) hz
  simp only [coeff_sub, coeff_zero] at this
  rw [coeff_eq_zero_of_degree_lt (hF0.trans_le (by exact_mod_cast Nat.le_add_right f j.val)), sub_zero] at this
  simp only [F, finsetSum_coeff, coeff_C_mul_X_pow] at this
  rw [sum_eq_single j (fun b _ hb => if_neg fun e => hb (Fin.ext (by omega))) (by simp), if_pos rfl] at this
  exact this

end LowerBounds.Generic.Dispersed
