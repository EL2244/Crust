import LowerBounds.Aggregate.Proof.World
import Common.Regularity.Proof.MeanIdeal
/-! # Two keys under one matrix seldom share t₁

If the first polynomial of the difference of the secret vectors is nonzero at five roots, then five coefficients in each
row of the difference of the public vectors are uniform. Otherwise it lives on four roots, and four coefficients fix it. -/
noncomputable section
namespace LowerBounds.Aggregate.MLDSA
open Classical Function Finset Common Common.Regularity Common.Regularity.Ring
set_option linter.constructorNameAsVariable false
set_option exponentiation.threshold 1000
attribute [local irreducible] ideal

/-- The first polynomial is nonzero at five roots or more. -/
def Wide (v : Vec 5 Fq) : Prop := ∃ J : Finset (Fin 256), #J = 5 ∧ ∀ t ∈ J, ev (rt t) (elt v 0) ≠ 0

def lead (k : Fin 5) : Fin 256 := k.castLE (by norm_num)

theorem onto_of_card {α β : Type} [Fintype β] {S : Finset α} {f : α → β} (inj : ∀ x ∈ S, ∀ y ∈ S, f x = f y → x = y)
    (h : #S = Fintype.card β) (u : β) : ∃ p ∈ S, f p = u := by
  have : S.image f = univ := eq_univ_of_card _ (by rw [card_image_of_injOn fun x hx y hy => inj x hx y hy, h])
  exact mem_image.1 (this ▸ mem_univ u)

theorem five_onto {J : Finset (Fin 256)} (hJ : #J = 5) (u : Fin 5 → Fq) : ∃ p ∈ ideal J, ∀ k, p (lead k) = u k := by
  have c : Fintype.card (Fin 5 → Fq) = q ^ 5 :=
    Fintype.card_fun.trans (congrArg₂ (· ^ ·) (ZMod.card q) (Fintype.card_fin 5))
  obtain ⟨p, hp, e⟩ := onto_of_card (S := ideal J) (f := fun p k => p (lead k)) (fun x hx y hy h =>
    sub_eq_zero.1 (determined J 0 (by omega) _ (Slots.sub_mem hx hy) fun e _ he =>
      sub_eq_zero.2 (congrFun h ⟨e, by omega⟩))) ((idealCard J).trans ((congrArg (q ^ ·) hJ).trans c.symm)) u
  exact ⟨p, hp, congrFun e⟩

/-- The first five coefficients of each row. -/
def head : Vec 6 Fq →+ (Fin 6 × Fin 5 → Fq) where
  toFun w p := elt w p.1 (lead p.2)
  map_zero' := rfl
  map_add' _ _ := rfl

theorem head_surjective {v : Vec 5 Fq} (h : Wide v) : Surjective (head.comp (appLeft v)) := fun u => by
  obtain ⟨J, hJ, hv⟩ := h
  choose p hp hu using fun r : Fin 6 => five_onto hJ fun k => u (r, k)
  let A : Mat := fun r j => evE.symm fun t => if j = 0 then ev (rt t) (p r) / ev (rt t) (elt v 0) else 0
  have row : ∀ r, elt (A.app v) r = p r := fun r => ev_injective (funext fun t => by
    show ev (rt t) _ = ev (rt t) _
    rw [ev_elt_app (rt_pow t), sum_eq_single 0]
    · rw [← evE_apply (A r 0), Equiv.apply_symm_apply, if_pos rfl]
      by_cases ht : t ∈ J
      · exact div_mul_cancel₀ _ (hv t ht)
      · rw [Slots.mem_ideal.1 (hp r) t ht, zero_div, zero_mul]
    · intro j _ hj; rw [← evE_apply (A r j), Equiv.apply_symm_apply, if_neg hj, zero_mul]
    · simp)
  exact ⟨A, funext fun x => (congrFun (row x.1) _).trans (hu x.1 x.2)⟩

/-- The residues of the integers of size at most 8,192. -/
def small : Finset Fq := (Icc (-8192 : ℤ) 8192).image (↑)

theorem Pr_small (c : Fq) : (Pr fun x : Fq => x + c ∈ small) ≤ 16385 / 8380417 := by
  rw [show (Pr fun x : Fq => x + c ∈ small) = Pr (· ∈ small) from Pr_bij (Equiv.addRight c).bijective (· ∈ small)]
  unfold Pr
  rw [ZMod.card]
  have : #(univ.filter fun x : Fq => x ∈ small) ≤ 16385 := by
    rw [filter_mem_eq_inter, univ_inter]
    exact card_image_le.trans (by rw [Int.card_Icc]; norm_num)
  have h : (#(univ.filter fun x : Fq => x ∈ small) : ℝ) ≤ 16385 := by exact_mod_cast this
  rw [show ((q : ℕ) : ℝ) = 8380417 by norm_num [q]]
  refine div_le_div_of_nonneg_right ?_ (by norm_num)
  exact le_trans (le_of_eq (by congr)) h

theorem small_of_high {t t' : Vec 6 Fq} (h : high t = high t') (i) : (t - t') i ∈ small := by
  have e : t - t' = modq (low t) - modq (low t') := by rw [← sub_scaleUp_high, ← sub_scaleUp_high, h]; abel
  have a := abs_le.1 (Regularity.abs_low_le t i)
  have b := abs_le.1 (Regularity.abs_low_le t' i)
  exact mem_image.2 ⟨low t i - low t' i, mem_Icc.2 ⟨by omega, by omega⟩, by rw [e]; simp [modq]⟩

theorem Pr_high_eq {s1 s1' : Vec 5 (Fin 9)} (h : Wide (sval s1 - sval s1')) (s2 s2' : Vec 6 (Fin 9)) :
    (Pr fun A : Mat => high (tOf A s1 s2) = high (tOf A s1' s2')) ≤ 1 / 2 ^ 269 := by
  let c : Vec 6 Fq := (modq fun i => -4 + (s2 i).val) - modq fun i => -4 + (s2' i).val
  have e := Pr_hom _ (head_surjective h) fun u => ∀ x, u x + head c x ∈ small
  replace e := e.trans_le (Pr_mono_inst (Pr_pi fun x y => y + head c x ∈ small).le fun _ h => h)
  refine (Pr_mono fun A hA x => ?_).trans (e.trans ((prod_le_prod₀ (fun _ _ => Pr_nonneg _)
    fun x _ => Pr_small (head c x)).trans ?_))
  · have d : tOf A s1 s2 - tOf A s1' s2' = A.app (sval s1 - sval s1') + c := by
      rw [Regularity.app_sub]; simp only [tOf, c]; abel
    have := small_of_high hA (finProdFinEquiv (x.1, lead x.2))
    rw [d] at this
    exact this
  · rw [prod_const, card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; norm_num

/-- The places 4 to 255 of the first polynomial. -/
def tail (i : Fin 252) : Fin (5 * 256) := finProdFinEquiv ((0 : Fin 5), (⟨i + 4, by omega⟩ : Fin 256))
theorem tail_injective : Injective tail := fun a b h => by
  have := congrArg (fun x : Fin 5 × Fin 256 => x.2.val) (finProdFinEquiv.injective h)
  exact Fin.ext (by simpa using this)

theorem Pr_lives (s' : Vec 5 (Fin 9)) (J : Finset (Fin 256)) :
    (Pr fun s => #J ≤ 4 ∧ elt (sval s - sval s') 0 ∈ ideal J) ≤ 1 / 9 ^ 252 := by
  refine (Lens.sub tail_injective).Pr_le fun s => (Pr_le_inv fun b b' h h' => ?_).trans (le_of_eq ?_)
  swap
  · rw [Fintype.card_fun]; norm_num
  have z := determined J 0 (by have := h.1; omega) _ (Slots.sub_mem h.2 h'.2) fun e _ he => by
    have : ¬ ∃ p, tail p = finProdFinEquiv ((0 : Fin 5), e) := fun ⟨p, hp⟩ => by
      have := congrArg (fun x : Fin 5 × Fin 256 => x.2.val) (finProdFinEquiv.injective hp)
      have := h.1
      simp only at *; omega
    simp only [elt, sval, modq, Lens.sub, Pi.sub_apply, extend_apply' _ _ _ this, sub_self]
  funext i
  have y := congrFun z ⟨i + 4, by omega⟩
  have e1 : ∀ c : Fin 252 → Fin 9, extend tail c s (finProdFinEquiv ((0 : Fin 5), (⟨i + 4, by omega⟩ : Fin 256))) = c i :=
    fun c => tail_injective.extend_apply c s i
  simp only [elt, sval, modq, Lens.sub, Pi.sub_apply, e1, sub_sub_sub_cancel_right, Pi.zero_apply, sub_eq_zero] at y
  obtain ⟨k, hk⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ q).1 y
  have := (b i).isLt
  have := (b' i).isLt
  rw [show ((q : ℕ) : ℤ) = 8380417 by norm_num [q]] at hk
  exact Fin.ext (by omega)

theorem Pr_narrow (s' : Vec 5 (Fin 9)) : (Pr fun s => ¬ Wide (sval s - sval s')) ≤ 1 / 2 ^ 500 := by
  refine (Pr_mono fun s hs => ?_).trans ((Pr_exists univ fun (J : Finset (Fin 256)) s =>
    #J ≤ 4 ∧ elt (sval s - sval s') 0 ∈ ideal J).trans ((sum_le_sum fun J _ => Pr_lives s' J).trans ?_))
  · refine ⟨univ.filter fun t => ev (rt t) (elt (sval s - sval s') 0) ≠ 0, mem_univ _, ?_,
      Slots.mem_ideal.2 fun t ht => by simpa using ht⟩
    by_contra hc
    obtain ⟨J, hJ, h5⟩ := exists_subset_card_eq (n := 5) (not_le.1 hc)
    exact hs ⟨J, h5, fun t ht => (mem_filter.1 (hJ ht)).2⟩
  · rw [sum_const, card_univ, Fintype.card_finset, Fintype.card_fin, nsmul_eq_mul]; norm_num
end LowerBounds.Aggregate.MLDSA
