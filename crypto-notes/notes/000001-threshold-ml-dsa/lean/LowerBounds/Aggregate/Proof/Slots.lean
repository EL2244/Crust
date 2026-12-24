import LowerBounds.Aggregate.Proof.Pass
/-! # The public vector is uniform unless s₁ vanishes at a root

Evaluation at the 256 roots of `X^256 + 1` splits the ring into 256 copies of the field. If `s₁` is nonzero in each copy,
then `A s₁` is uniform for a uniform `A`. A key fails this with probability at most `256 / 9^20`. -/
noncomputable section
namespace LowerBounds.Aggregate.MLDSA
open Classical Function Finset Common Common.Regularity Common.Regularity.Ring
set_option linter.constructorNameAsVariable false

/-- The norm of `a₀ + a₁ x + a₂ x² + a₃ x³` from `ℤ[x]/(x⁴ + 1)` to `ℤ`. -/
def norm8 (a0 a1 a2 a3 : ℤ) : ℤ := (a0 ^ 2 - a2 ^ 2 + 2 * a1 * a3) ^ 2 + (2 * a0 * a2 - a1 ^ 2 + a3 ^ 2) ^ 2

theorem sq_ne_two_sq : ∀ S ≤ 256, ∀ T ≤ 256, S * S = 2 * (T * T) → S = 0 := by decide +kernel

/-- A nonzero element with coefficients in `[-8, 8]` has a norm in `[1, 65536]`, below `q`. -/
theorem norm8_range (a0 a1 a2 a3 : ℤ) (h0 : |a0| ≤ 8) (h1 : |a1| ≤ 8) (h2 : |a2| ≤ 8) (h3 : |a3| ≤ 8)
    (hne : ¬ (a0 = 0 ∧ a1 = 0 ∧ a2 = 0 ∧ a3 = 0)) : 0 < norm8 a0 a1 a2 a3 ∧ norm8 a0 a1 a2 a3 ≤ 65536 := by
  have e : norm8 a0 a1 a2 a3
      = (a0 ^ 2 + a1 ^ 2 + a2 ^ 2 + a3 ^ 2) ^ 2 - 2 * (a0 * a1 + a1 * a2 + a2 * a3 - a0 * a3) ^ 2 := by
    unfold norm8; ring
  have b0 : a0 ^ 2 ≤ 64 := by have := sq_le_sq' (abs_le.1 h0).1 (abs_le.1 h0).2; linarith
  have b1 : a1 ^ 2 ≤ 64 := by have := sq_le_sq' (abs_le.1 h1).1 (abs_le.1 h1).2; linarith
  have b2 : a2 ^ 2 ≤ 64 := by have := sq_le_sq' (abs_le.1 h2).1 (abs_le.1 h2).2; linarith
  have b3 : a3 ^ 2 ≤ 64 := by have := sq_le_sq' (abs_le.1 h3).1 (abs_le.1 h3).2; linarith
  have hN : 0 ≤ norm8 a0 a1 a2 a3 := by unfold norm8; positivity
  have p0 := sq_nonneg a0
  have p1 := sq_nonneg a1
  have p2 := sq_nonneg a2
  have p3 := sq_nonneg a3
  obtain ⟨S, hS⟩ : ∃ S, S = a0 ^ 2 + a1 ^ 2 + a2 ^ 2 + a3 ^ 2 := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T, T = a0 * a1 + a1 * a2 + a2 * a3 - a0 * a3 := ⟨_, rfl⟩
  rw [← hS, ← hT] at e
  have hS0 : 0 ≤ S := by linarith
  have hS1 : S ≤ 256 := by linarith
  have hSS : S ^ 2 ≤ 256 ^ 2 := pow_le_pow_left₀ hS0 hS1 2
  have hTT := sq_nonneg T
  refine ⟨lt_of_le_of_ne hN fun hz => hne ?_, by linarith⟩
  have hST : S * S = 2 * (|T| * |T|) := by rw [abs_mul_abs_self]; linear_combination hz.symm - e
  have hT1 : |T| ≤ 256 := abs_le_of_sq_le_sq' (by linarith) (by norm_num) |> fun h => abs_le.2 h
  obtain ⟨s, hs⟩ := Int.eq_ofNat_of_zero_le hS0
  obtain ⟨t, ht⟩ := Int.eq_ofNat_of_zero_le (abs_nonneg T)
  have : s = 0 := sq_ne_two_sq s (by omega) t (by omega) (by rw [hs, ht] at hST; exact_mod_cast hST)
  have hz : S = 0 := by omega
  exact ⟨pow_eq_zero_iff (two_ne_zero) |>.1 (by linarith), pow_eq_zero_iff (two_ne_zero) |>.1 (by linarith),
    pow_eq_zero_iff (two_ne_zero) |>.1 (by linarith), pow_eq_zero_iff (two_ne_zero) |>.1 (by linarith)⟩

/-- At a root `x` of `X⁴ + 1`, two choices of four coefficients in `[-4, 4]` give two values. -/
theorem slot_injective (x : ZMod 8380417) (hx : x ^ 4 = -1) (a b : Fin 4 → ℤ) (ha : ∀ j, |a j| ≤ 4) (hb : ∀ j, |b j| ≤ 4)
    (h : ∑ j, (a j : ZMod 8380417) * x ^ (j : ℕ) = ∑ j, (b j : ZMod 8380417) * x ^ (j : ℕ)) : a = b := by
  by_contra hne
  have bd : ∀ j, |a j - b j| ≤ 8 := fun j => (abs_sub _ _).trans (by linarith [ha j, hb j])
  have hr := norm8_range (a 0 - b 0) (a 1 - b 1) (a 2 - b 2) (a 3 - b 3) (bd 0) (bd 1) (bd 2) (bd 3) (by
    rintro ⟨h0, h1, h2, h3⟩
    refine hne (funext fun j => ?_)
    fin_cases j <;> simp <;> omega)
  simp only [Fin.sum_univ_four] at h
  have hz : ((norm8 (a 0 - b 0) (a 1 - b 1) (a 2 - b 2) (a 3 - b 3) : ℤ) : ZMod 8380417) = 0 := by
    unfold norm8
    push_cast
    generalize (a 0 : ZMod 8380417) = a0 at *
    generalize (a 1 : ZMod 8380417) = a1 at *
    generalize (a 2 : ZMod 8380417) = a2 at *
    generalize (a 3 : ZMod 8380417) = a3 at *
    generalize (b 0 : ZMod 8380417) = b0 at *
    generalize (b 1 : ZMod 8380417) = b1 at *
    generalize (b 2 : ZMod 8380417) = b2 at *
    generalize (b 3 : ZMod 8380417) = b3 at *
    have h' : (a0 - b0) + (a1 - b1) * x + (a2 - b2) * x ^ 2 + (a3 - b3) * x ^ 3 = 0 := by
      simp at h; linear_combination h
    generalize a0 - b0 = d0 at *
    generalize a1 - b1 = d1 at *
    generalize a2 - b2 = d2 at *
    generalize a3 - b3 = d3 at *
    have hPR : (d0 ^ 2 - d2 ^ 2 + 2 * d1 * d3) + x ^ 2 * (2 * d0 * d2 - d1 ^ 2 + d3 ^ 2) = 0 := by
      linear_combination (d0 - d1 * x + d2 * x ^ 2 - d3 * x ^ 3) * h' - (d2 ^ 2 - 2 * d1 * d3 - d3 ^ 2 * x ^ 2) * hx
    linear_combination ((d0 ^ 2 - d2 ^ 2 + 2 * d1 * d3) - x ^ 2 * (2 * d0 * d2 - d1 ^ 2 + d3 ^ 2)) * hPR
      + (2 * d0 * d2 - d1 ^ 2 + d3 ^ 2) ^ 2 * hx
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hz
  have := Int.le_of_dvd hr.1 hz
  push_cast at this
  omega

/-- The first secret part, from its digits. -/
def sval (s : Vec 5 (Fin 9)) : Vec 5 Fq := modq fun i => -4 + (s i).val
/-- The vector vanishes at the root number `t`. -/
def ZeroAt (v : Vec 5 Fq) (t : Fin 256) : Prop := ∀ j, ev (rt t) (elt v j) = 0

/-- The places 0, 64, 128 and 192 of a ring element. -/
def four (a : Fin 4) : Fin 256 := ⟨64 * a, by omega⟩
theorem four_injective : Injective four := fun a b h => by
  have := congrArg Fin.val h; simp only [four] at this; omega
def place (p : Fin 5 × Fin 4) : Fin (5 * 256) := finProdFinEquiv (p.1, four p.2)
theorem place_injective : Injective place := fun p p' h => by
  have := finProdFinEquiv.injective h
  exact Prod.ext (congrArg (fun x : Fin 5 × Fin 256 => x.1) this)
    (four_injective (congrArg (fun x : Fin 5 × Fin 256 => x.2) this))

theorem Pr_zeroAt (t : Fin 256) : (Pr fun s => ZeroAt (sval s) t) ≤ 1 / 9 ^ 20 := by
  refine (Lens.sub place_injective).Pr_le fun s => (Pr_le_inv fun b b' h h' => ?_).trans (le_of_eq ?_)
  swap
  · rw [Fintype.card_fun]; norm_num
  funext ⟨j, a⟩
  have hx : (rt t ^ 64) ^ 4 = -1 := by rw [← pow_mul]; exact rt_pow t
  have key := slot_injective (rt t ^ 64) hx (fun a => -4 + (b (j, a)).val) (fun a => -4 + (b' (j, a)).val)
    (fun a => by have := (b (j, a)).isLt; rw [abs_le]; omega) (fun a => by have := (b' (j, a)).isLt; rw [abs_le]; omega) ?_
  · have := congrFun key a; apply Fin.ext; omega
  have e := (h j).trans (h' j).symm
  rw [← sub_eq_zero, ← sum_sub_distrib]
  rw [← sub_eq_zero, ev, ev, ← sum_sub_distrib] at e
  refine (Fintype.sum_of_injective four four_injective _ _ (fun k hk => ?_) fun a => ?_).trans e
  · have : ¬ ∃ p, place p = finProdFinEquiv (j, k) := fun ⟨p, hp⟩ =>
      hk ⟨p.2, congrArg (fun x : Fin 5 × Fin 256 => x.2) (finProdFinEquiv.injective hp)⟩
    simp only [elt, sval, modq, Lens.sub, extend_apply' _ _ _ this, sub_self]
  · have e1 : ∀ c : Fin 5 × Fin 4 → Fin 9, extend place c s (finProdFinEquiv (j, four a)) = c (j, a) := fun c =>
      place_injective.extend_apply c s (j, a)
    simp only [elt, sval, modq, Lens.sub, e1]
    simp only [four, ← pow_mul]

theorem Pr_zero : (Pr fun s => ∃ t, ZeroAt (sval s) t) ≤ 256 / 9 ^ 20 :=
  (Pr_exists_fin _).trans ((sum_le_sum fun t _ => Pr_zeroAt t).trans (by
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; norm_num))

theorem appLeft_surjective {v : Vec 5 Fq} (h : ¬ ∃ t, ZeroAt v t) : Surjective (appLeft v) := fun w => by
  have : ∀ t, ∃ j, ev (rt t) (elt v j) ≠ 0 := fun t => not_forall.1 fun e => h ⟨t, e⟩
  choose J hJ using this
  refine ⟨fun r j => evE.symm fun t => if j = J t then ev (rt t) (elt w r) / ev (rt t) (elt v j) else 0,
    ext_ev fun r t => ?_⟩
  have ap : ∀ A : Mat, appLeft v A = A.app v := fun _ => rfl
  rw [ap, ev_elt_app (rt_pow t), sum_eq_single (J t)]
  · rw [← evE_apply, Equiv.apply_symm_apply, if_pos rfl, div_mul_cancel₀ _ (hJ t)]
  · intro j _ hj; rw [← evE_apply, Equiv.apply_symm_apply, if_neg hj, zero_mul]
  · simp

/-- If `v` vanishes at no root, `A v + w` is uniform for a uniform `A`. -/
theorem Pr_image_uniform {v : Vec 5 Fq} (h : ¬ ∃ t, ZeroAt v t) (w : Vec 6 Fq) (E : Vec 6 Fq → Prop) :
    (Pr fun A : Mat => E (A.app v + w)) = Pr E :=
  (Pr_hom (appLeft v) (appLeft_surjective h) fun t => E (t + w)).trans (Pr_bij (Equiv.addRight w).bijective E)
end LowerBounds.Aggregate.MLDSA
