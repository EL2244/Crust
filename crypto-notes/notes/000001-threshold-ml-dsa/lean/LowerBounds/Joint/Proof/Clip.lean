import LowerBounds.Joint.Proof.Order

/-! # A sum of pieces that leaves its interval now and then

With `K(A) = E[f(X) f(X^A)]`, where `X^A` takes the inputs in `A` from an independent copy, the hidden variance of `h` is
`K(∅) - K({h})`. A four-point difference of the clipped value vanishes when all four values lie in the interval. -/

open Finset

set_option linter.unusedSectionVars false

namespace LowerBounds.Joint.Var

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {X : ι → Type*} [∀ i, Fintype (X i)] {w : ∀ i, X i → ℝ}

def mix (A : Finset ι) (u v : ∀ i, X i) : ∀ i, X i := A.piecewise v u

def Ep (w : ∀ i, X i → ℝ) (F : (∀ i, X i) × (∀ i, X i) → ℝ) : ℝ := ∑ p, pw w p.1 * pw w p.2 * F p

def sw (A : Finset ι) (p : (∀ i, X i) × (∀ i, X i)) : (∀ i, X i) × (∀ i, X i) := (mix A p.1 p.2, mix A p.2 p.1)

theorem sw_invol (A : Finset ι) : Function.Involutive (sw (X := X) A) := fun p => by
  ext j <;> simp only [sw, mix] <;> by_cases h : j ∈ A <;> simp [Finset.piecewise, h]

theorem Ep_sw (A : Finset ι) (F : (∀ i, X i) × (∀ i, X i) → ℝ) : Ep w (F ∘ sw A) = Ep w F := by
  unfold Ep
  refine Fintype.sum_equiv (sw_invol A).toPerm _ _ fun p => ?_
  simp only [Function.Involutive.coe_toPerm, Function.comp_apply, sw_invol A p]
  congr 1
  simp only [pw, sw, mix, ← prod_mul_distrib]
  exact prod_congr rfl fun j _ => by by_cases h : j ∈ A <;> simp [Finset.piecewise, h, mul_comm]

theorem mix_sw (A B : Finset ι) (hAB : Disjoint A B) (p : (∀ i, X i) × (∀ i, X i)) :
    mix ∅ (sw A p).1 (sw A p).2 = mix A p.1 p.2 ∧ mix A (sw A p).1 (sw A p).2 = mix ∅ p.1 p.2 ∧
    mix B (sw A p).1 (sw A p).2 = mix (A ∪ B) p.1 p.2 ∧ mix (A ∪ B) (sw A p).1 (sw A p).2 = mix B p.1 p.2 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> funext j <;> by_cases ha : j ∈ A <;> by_cases hb : j ∈ B <;>
    simp only [mix, sw, Finset.piecewise, ha, hb, mem_union, if_true, if_false, or_true, true_or, or_false, false_or,
      Finset.notMem_empty] <;> first | rfl | exact absurd hb (disjoint_left.1 hAB ha)

def Kf (w : ∀ i, X i → ℝ) (f : (∀ i, X i) → ℝ) (A : Finset ι) : ℝ := Ep w fun p => f p.1 * f (mix A p.1 p.2)

theorem Ep_fst (hw : IsDist w) (F : (∀ i, X i) → ℝ) : Ep w (fun p => F p.1) = ∑ u, pw w u * F u := by
  unfold Ep; rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun u _ => ?_
  show ∑ y, pw w u * pw w y * F u = _
  rw [← sum_mul, ← mul_sum, pw_sum hw, mul_one]

theorem Kf_empty (hw : IsDist w) (f : (∀ i, X i) → ℝ) : Kf w f ∅ = ∑ u, pw w u * f u ^ 2 := by
  unfold Kf; rw [← Ep_fst hw]; congr 1; funext p; simp [mix, sq]

theorem Kf_univ (hw : IsDist w) (f : (∀ i, X i) → ℝ) : Kf w f univ = (∑ u, pw w u * f u) ^ 2 := by
  unfold Kf Ep; rw [Fintype.sum_prod_type, sq, sum_mul]
  exact sum_congr rfl fun u _ => by rw [mul_sum]; exact sum_congr rfl fun v _ => by simp [mix]; ring

theorem Kf_single (hw : IsDist w) (f : (∀ i, X i) → ℝ) (h : ι) : Kf w f {h} = form w f (avg w h f) := by
  have hm : ∀ u v : ∀ i, X i, mix {h} u v = Function.update u h (v h) := fun u v => by
    funext j; by_cases hj : j = h
    · subst hj; simp [mix]
    · simp [mix, Finset.piecewise, hj]
  have marg : ∀ G : X h → ℝ, ∑ v, pw w v * G (v h) = ∑ x, w h x * G x := fun G => by
    have e := (proj_avg hw).adj h (fun v => G (v h)) (fun _ => 1)
    simp only [form_apply, mul_one] at e
    rw [avg_of_indep hw h (fun _ => (1 : ℝ)) (fun _ _ => rfl)] at e
    simp only [avg_apply, Function.update_self, mul_one] at e
    rw [← e]; simp [← sum_mul, pw_sum hw]
  unfold Kf Ep; rw [Fintype.sum_prod_type, form_apply]
  refine sum_congr rfl fun u _ => ?_
  simp only [hm]
  calc ∑ v, pw w u * pw w v * (f u * f (Function.update u h (v h)))
      = pw w u * f u * ∑ v, pw w v * f (Function.update u h (v h)) := by
        rw [mul_sum]; exact sum_congr rfl fun v _ => by ring
    _ = pw w u * f u * ∑ x, w h x * f (Function.update u h x) := by rw [marg fun x => f (Function.update u h x)]
    _ = _ := by rw [avg_apply]; ring

theorem condVar_K (hw : IsDist w) (f : (∀ i, X i) → ℝ) (h : ι) :
    condVar (pw w) (others h) f = Kf w f ∅ - Kf w f {h} := by
  rw [condVar_eq hw, Kf_empty hw, Kf_single hw, ← form_sq]
  have P := proj_avg hw
  have e1 : form w (f - avg w h f) (f - avg w h f) = form w f f - form w f (avg w h f) := by
    have : form w (avg w h f) (avg w h f) = form w f (avg w h f) := by rw [P.adj, P.idem]
    simp only [map_sub, LinearMap.sub_apply]; rw [P.symm (avg w h f) f] at *; linarith
  exact e1

theorem four_point (f : (∀ i, X i) → ℝ) (A B : Finset ι) (hAB : Disjoint A B) :
    Ep w (fun p => (f (mix ∅ p.1 p.2) - f (mix A p.1 p.2) - f (mix B p.1 p.2) + f (mix (A ∪ B) p.1 p.2)) ^ 2) =
      4 * (Kf w f ∅ - Kf w f A - Kf w f B + Kf w f (A ∪ B)) := by
  set D : (∀ i, X i) × (∀ i, X i) → ℝ := fun p =>
    f (mix ∅ p.1 p.2) - f (mix A p.1 p.2) - f (mix B p.1 p.2) + f (mix (A ∪ B) p.1 p.2)
  set g : Finset ι → (∀ i, X i) × (∀ i, X i) → ℝ := fun C p => f (mix C p.1 p.2)
  have hBA : Disjoint B A := hAB.symm
  have dA : ∀ p, D (sw A p) = -D p := fun p => by
    obtain ⟨a1, a2, a3, a4⟩ := mix_sw A B hAB p; simp only [D, a1, a2, a3, a4]; ring
  have dB : ∀ p, D (sw B p) = -D p := fun p => by
    obtain ⟨a1, a2, a3, a4⟩ := mix_sw B A hBA p
    have hu : A ∪ B = B ∪ A := union_comm A B
    simp only [D]; rw [hu, a1, a2, a3, a4]; ring
  have lin : ∀ F G : (∀ i, X i) × (∀ i, X i) → ℝ, Ep w (fun p => F p - G p) = Ep w F - Ep w G := fun F G => by
    simp only [Ep, mul_sub, sum_sub_distrib]
  have lin2 : ∀ F G : (∀ i, X i) × (∀ i, X i) → ℝ, Ep w (fun p => F p + G p) = Ep w F + Ep w G := fun F G => by
    simp only [Ep, mul_add, sum_add_distrib]
  have t : ∀ (C : Finset ι) (σ : Finset ι) (C' : Finset ι), (∀ p, g C (sw σ p) = g C' p) → (∀ p, D (sw σ p) = -D p) →
      Ep w (fun p => D p * g C p) = -Ep w (fun p => D p * g C' p) := fun C σ C' hC hD => by
    rw [← Ep_sw σ]
    have : ((fun p => D p * g C p) ∘ sw σ) = fun p => -(D p * g C' p) := funext fun p => by
      simp only [Function.comp_apply, hD, hC]; ring
    rw [this]; simp [Ep, sum_neg_distrib]
  have tA := t A A ∅ (fun p => by simp only [g, (mix_sw A B hAB p).2.1]) dA
  have tB := t B B ∅ (fun p => by simp only [g, (mix_sw B A hBA p).2.1]) dB
  have tAB := t (A ∪ B) A B (fun p => by simp only [g, (mix_sw A B hAB p).2.2.2]) dA
  have sq : Ep w (fun p => D p ^ 2) = Ep w (fun p => D p * g ∅ p) - Ep w (fun p => D p * g A p) -
      Ep w (fun p => D p * g B p) + Ep w (fun p => D p * g (A ∪ B) p) := by
    rw [← lin, ← lin, ← lin2]; congr 1; funext p; simp only [D, g]; ring
  have K0 : Ep w (fun p => D p * g ∅ p) = Kf w f ∅ - Kf w f A - Kf w f B + Kf w f (A ∪ B) := by
    unfold Kf
    have e : ∀ C : Finset ι, (fun p : (∀ i, X i) × (∀ i, X i) => f p.1 * f (mix C p.1 p.2)) =
        fun p => g ∅ p * g C p := fun C => funext fun p => by simp [g, mix]
    rw [e, e, e, e, ← lin, ← lin, ← lin2]; congr 1; funext p; simp only [D, g]; ring
  rw [sq, tA, tB, tAB, tB, K0]; ring


noncomputable def clipv (a wd : ℝ) (Y : ℤ) : ℝ := max a (min (Y : ℝ) (a + wd))
def Out (a wd : ℝ) (Y : ℤ) : Prop := ¬ (a ≤ (Y : ℝ) ∧ (Y : ℝ) ≤ a + wd)

open Classical in
noncomputable def ind (P : Prop) : ℝ := if P then 1 else 0

theorem ind_nonneg (P : Prop) : 0 ≤ ind P := by unfold ind; split_ifs <;> norm_num

theorem clipv_mem (a wd : ℝ) (hwd : 0 ≤ wd) (Y : ℤ) : a ≤ clipv a wd Y ∧ clipv a wd Y ≤ a + wd := by
  unfold clipv; constructor
  · exact le_max_left _ _
  · exact max_le (by linarith) (min_le_right _ _)

theorem clipv_eq (a wd : ℝ) (Y : ℤ) (h : ¬ Out a wd Y) : clipv a wd Y = Y := by
  unfold Out at h; push Not at h; unfold clipv
  rw [min_eq_left h.2, max_eq_right h.1]

theorem delta_bound (q : ℤ) (a wd : ℝ) (hwd : 0 ≤ wd) (hq : 2 * wd < q) (Y : (∀ i, X i) → ℤ) (y : ∀ i, X i → ℤ)
    (hY : ∀ ω, Y ω ≡ ∑ i, y i (ω i) [ZMOD q]) (A B : Finset ι) (hAB : Disjoint A B) (u v : ∀ i, X i) :
    (clipv a wd (Y (mix ∅ u v)) - clipv a wd (Y (mix A u v)) - clipv a wd (Y (mix B u v)) + clipv a wd (Y (mix (A ∪ B) u v))) ^ 2 ≤
      4 * wd ^ 2 * (ind (Out a wd (Y (mix ∅ u v))) + ind (Out a wd (Y (mix A u v))) + ind (Out a wd (Y (mix B u v))) +
        ind (Out a wd (Y (mix (A ∪ B) u v)))) := by
  set P := [mix ∅ u v, mix A u v, mix B u v, mix (A ∪ B) u v]
  have m1 := clipv_mem a wd hwd (Y (mix ∅ u v)); have m2 := clipv_mem a wd hwd (Y (mix A u v))
  have m3 := clipv_mem a wd hwd (Y (mix B u v)); have m4 := clipv_mem a wd hwd (Y (mix (A ∪ B) u v))
  have habs : (clipv a wd (Y (mix ∅ u v)) - clipv a wd (Y (mix A u v)) - clipv a wd (Y (mix B u v)) +
      clipv a wd (Y (mix (A ∪ B) u v))) ^ 2 ≤ 4 * wd ^ 2 := by
    have h1 : |clipv a wd (Y (mix ∅ u v)) - clipv a wd (Y (mix A u v)) - clipv a wd (Y (mix B u v)) +
        clipv a wd (Y (mix (A ∪ B) u v))| ≤ 2 * wd := by rw [abs_le]; constructor <;> linarith
    nlinarith [abs_nonneg (clipv a wd (Y (mix ∅ u v)) - clipv a wd (Y (mix A u v)) - clipv a wd (Y (mix B u v)) +
        clipv a wd (Y (mix (A ∪ B) u v))), sq_abs (clipv a wd (Y (mix ∅ u v)) - clipv a wd (Y (mix A u v)) -
        clipv a wd (Y (mix B u v)) + clipv a wd (Y (mix (A ∪ B) u v)))]
  by_cases hall : ¬ Out a wd (Y (mix ∅ u v)) ∧ ¬ Out a wd (Y (mix A u v)) ∧ ¬ Out a wd (Y (mix B u v)) ∧
      ¬ Out a wd (Y (mix (A ∪ B) u v))
  · obtain ⟨o1, o2, o3, o4⟩ := hall
    rw [clipv_eq a wd _ o1, clipv_eq a wd _ o2, clipv_eq a wd _ o3, clipv_eq a wd _ o4]
    have hz : Y (mix ∅ u v) - Y (mix A u v) - Y (mix B u v) + Y (mix (A ∪ B) u v) ≡ 0 [ZMOD q] := by
      have c := (((hY (mix ∅ u v)).sub (hY (mix A u v))).sub (hY (mix B u v))).add (hY (mix (A ∪ B) u v))
      have e : ∑ i, y i (mix ∅ u v i) - ∑ i, y i (mix A u v i) - ∑ i, y i (mix B u v i) + ∑ i, y i (mix (A ∪ B) u v i) = 0 := by
        rw [← sum_sub_distrib, ← sum_sub_distrib, ← sum_add_distrib]
        refine sum_eq_zero fun i _ => ?_
        by_cases ha : i ∈ A <;> by_cases hb : i ∈ B <;> simp [mix, Finset.piecewise, ha, hb]
        exact absurd hb (disjoint_left.1 hAB ha)
      rwa [e] at c
    obtain ⟨t, ht⟩ := Int.modEq_zero_iff_dvd.1 hz
    unfold Out at o1 o2 o3 o4; push Not at o1 o2 o3 o4
    have hr : ((Y (mix ∅ u v) - Y (mix A u v) - Y (mix B u v) + Y (mix (A ∪ B) u v) : ℤ) : ℝ) = q * t := by exact_mod_cast ht
    push_cast at hr
    have hq0 : (0 : ℝ) < q := by linarith
    have ht0 : t = 0 := by
      have : |(t : ℝ)| < 1 := by rw [abs_lt]; constructor <;> nlinarith
      have : |t| < 1 := by exact_mod_cast this
      rw [abs_lt] at this; omega
    rw [ht0, Int.cast_zero, mul_zero] at hr
    rw [hr]; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    have := ind_nonneg (Out a wd (Y (mix ∅ u v))); have := ind_nonneg (Out a wd (Y (mix A u v)))
    have := ind_nonneg (Out a wd (Y (mix B u v))); have := ind_nonneg (Out a wd (Y (mix (A ∪ B) u v)))
    positivity
  · have hs : 1 ≤ ind (Out a wd (Y (mix ∅ u v))) + ind (Out a wd (Y (mix A u v))) + ind (Out a wd (Y (mix B u v))) +
        ind (Out a wd (Y (mix (A ∪ B) u v))) := by
      simp only [not_and_or, not_not] at hall
      have := ind_nonneg (Out a wd (Y (mix ∅ u v))); have := ind_nonneg (Out a wd (Y (mix A u v)))
      have := ind_nonneg (Out a wd (Y (mix B u v))); have := ind_nonneg (Out a wd (Y (mix (A ∪ B) u v)))
      rcases hall with h | h | h | h
      · have : ind (Out a wd (Y (mix ∅ u v))) = 1 := if_pos h
        linarith
      · have : ind (Out a wd (Y (mix A u v))) = 1 := if_pos h
        linarith
      · have : ind (Out a wd (Y (mix B u v))) = 1 := if_pos h
        linarith
      · have : ind (Out a wd (Y (mix (A ∪ B) u v))) = 1 := if_pos h
        linarith
    nlinarith [sq_nonneg wd]

theorem Ep_mix (hw : IsDist w) (F : (∀ i, X i) → ℝ) (A : Finset ι) :
    Ep w (fun p => F (mix A p.1 p.2)) = ∑ u, pw w u * F u := by
  rw [← Ep_fst hw]
  have := Ep_sw (w := w) A (fun p => F p.1)
  rw [← this]; rfl

theorem Ep_nonneg (hw : IsDist w) (F : (∀ i, X i) × (∀ i, X i) → ℝ) (hF : ∀ p, 0 ≤ F p) : 0 ≤ Ep w F :=
  sum_nonneg fun p _ => mul_nonneg (mul_nonneg (pw_nonneg hw _) (pw_nonneg hw _)) (hF p)

theorem Ep_mono (hw : IsDist w) {F G : (∀ i, X i) × (∀ i, X i) → ℝ} (h : ∀ p, F p ≤ G p) : Ep w F ≤ Ep w G :=
  sum_le_sum fun p _ => mul_le_mul_of_nonneg_left (h p) (mul_nonneg (pw_nonneg hw _) (pw_nonneg hw _))

theorem clip_indep (hw : IsDist w) (q : ℤ) (a wd : ℝ) (hwd : 0 ≤ wd) (hq : 2 * wd < q) (Y : (∀ i, X i) → ℤ)
    (y : ∀ i, X i → ℤ) (hY : ∀ ω, Y ω ≡ ∑ i, y i (ω i) [ZMOD q]) (c : ℝ) :
    ∑ h, condVar (pw w) (others h) (fun ω => clipv a wd (Y ω)) ≤ ∑ ω, pw w ω * (clipv a wd (Y ω) - c) ^ 2 +
      4 * Fintype.card ι * (∑ ω, pw w ω * ind (Out a wd (Y ω))) * wd ^ 2 := by
  set f : (∀ i, X i) → ℝ := fun ω => clipv a wd (Y ω)
  set ε := ∑ ω, pw w ω * ind (Out a wd (Y ω))
  set C := 4 * ε * wd ^ 2
  have cut : ∀ (i : ι) (s : Finset ι), i ∉ s → Kf w f ∅ - Kf w f {i} - Kf w f s + Kf w f (insert i s) ≤ C := by
    intro i s hi
    have hd : Disjoint {i} s := disjoint_singleton_left.2 hi
    have fp := four_point (w := w) f {i} s hd
    rw [← insert_eq] at fp
    have b : Ep w (fun p => (f (mix ∅ p.1 p.2) - f (mix {i} p.1 p.2) - f (mix s p.1 p.2) + f (mix ({i} ∪ s) p.1 p.2)) ^ 2) ≤
        Ep w (fun p => 4 * wd ^ 2 * (ind (Out a wd (Y (mix ∅ p.1 p.2))) + ind (Out a wd (Y (mix {i} p.1 p.2))) +
          ind (Out a wd (Y (mix s p.1 p.2))) + ind (Out a wd (Y (mix ({i} ∪ s) p.1 p.2))))) :=
      Ep_mono hw fun p => delta_bound q a wd hwd hq Y y hY {i} s hd p.1 p.2
    have e : Ep w (fun p => 4 * wd ^ 2 * (ind (Out a wd (Y (mix ∅ p.1 p.2))) + ind (Out a wd (Y (mix {i} p.1 p.2))) +
          ind (Out a wd (Y (mix s p.1 p.2))) + ind (Out a wd (Y (mix ({i} ∪ s) p.1 p.2))))) = 16 * wd ^ 2 * ε := by
      have l : ∀ F G H K : (∀ i, X i) × (∀ i, X i) → ℝ,
          Ep w (fun p => 4 * wd ^ 2 * (F p + G p + H p + K p)) = 4 * wd ^ 2 * (Ep w F + Ep w G + Ep w H + Ep w K) :=
        fun F G H K => by
          unfold Ep
          rw [mul_add, mul_add, mul_add, mul_sum, mul_sum, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib,
            ← sum_add_distrib]
          exact sum_congr rfl fun p _ => by ring
      rw [l, Ep_mix hw (fun ω => ind (Out a wd (Y ω))), Ep_mix hw (fun ω => ind (Out a wd (Y ω))),
        Ep_mix hw (fun ω => ind (Out a wd (Y ω))), Ep_mix hw (fun ω => ind (Out a wd (Y ω)))]; ring
    rw [← insert_eq] at b e
    rw [fp, e] at b
    simp only [C]; linarith
  have ind_step : ∀ s : Finset ι, ∑ h ∈ s, (Kf w f ∅ - Kf w f {h}) ≤ Kf w f ∅ - Kf w f s + s.card * C := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih =>
      rw [sum_insert hi, card_insert_of_notMem hi]
      have := cut i s hi
      push_cast; linarith
  have hT := ind_step univ
  rw [Kf_univ hw, Kf_empty hw, card_univ] at hT
  simp only [condVar_K hw]
  rw [Kf_empty hw] at *
  have hv : ∑ ω, pw w ω * f ω ^ 2 - (∑ ω, pw w ω * f ω) ^ 2 ≤ ∑ ω, pw w ω * (f ω - c) ^ 2 := by
    have : ∑ ω, pw w ω * (f ω - c) ^ 2 = ∑ ω, pw w ω * f ω ^ 2 - 2 * c * ∑ ω, pw w ω * f ω + c ^ 2 * ∑ ω, pw w ω := by
      rw [mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]; exact sum_congr rfl fun ω _ => by ring
    rw [this, pw_sum hw]; nlinarith [sq_nonneg (∑ ω, pw w ω * f ω - c)]
  simp only [C] at hT
  nlinarith

end LowerBounds.Joint.Var
