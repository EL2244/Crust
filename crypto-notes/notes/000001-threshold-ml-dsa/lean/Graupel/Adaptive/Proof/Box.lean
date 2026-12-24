import Graupel.Adaptive.Proof.BoxBayes
import Graupel.Adaptive.Proof.Draws
import Graupel.Adaptive.Proof.Shift
noncomputable section
namespace Graupel.Adaptive
open Classical Real Finset Function Common Common.Gauss
open scoped ENNReal
variable {N : ℕ} {α : Type} {D : ∀ {β : Type}, PMF β → PMF β → ℝ≥0∞} {first first' : Value N → PMF ℤ} {step step' : Value N → ℤ → Fin N → PMF ℤ}
  {φ : Value N → ℝ≥0∞} {price : Value N → ℝ} {ok : Value N → Prop}

def after (i : Fin N) (x : Value N) : Value N := if x.Falls i then x.less i else x

theorem fallAll_values (step : Value N → ℤ → Fin N → PMF ℤ) (i : Fin N) : ∀ (s : List (Value N × ℤ)),
    ∀ r ∈ (fallAll step i s).support, r.2.map Prod.fst = (s.map Prod.fst).map (after i)
  | [], r, h => by obtain rfl := (PMF.mem_support_pure_iff _ _).1 h; rfl
  | (x, R) :: s, r, h => by
    by_cases g : x.Falls i
    · simp only [fallAll, if_pos g, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at h
      obtain ⟨y, -, q, hq, rfl⟩ := h
      simp [after, g, fallAll_values step i s q hq]
    · simp only [fallAll, if_neg g, PMF.mem_support_map_iff] at h
      obtain ⟨q, hq, rfl⟩ := h
      simp [after, g, fallAll_values step i s q hq]

theorem Value.Fits.after {x : Value N} (h : x.Fits) (i : Fin N) : (after i x).Fits := by
  unfold Adaptive.after
  split_ifs with g
  · exact ⟨h.1, card_pos.1 (by have := g.2; simp only [Value.less, card_erase_of_mem g.1]; omega)⟩
  · exact h

theorem apart_fallAll (ha : Apart D) (i : Fin N)
    (h2 : ∀ x R, x.Fits → x.Falls i → D (step x R i) (step' x R i) * φ (x.less i) ≤ φ x) :
    ∀ s : List (Value N × ℤ), (∀ x ∈ s.map Prod.fst, x.Fits) → D (fallAll step i s) (fallAll step' i s) *
      (((s.map Prod.fst).map (after i)).map φ).prod ≤ ((s.map Prod.fst).map φ).prod
  | [], _ => by simp [fallAll, ha.self]
  | (x, R) :: s, h => by
    have ih := apart_fallAll ha i h2 s fun y hy => h y (List.mem_cons_of_mem _ hy)
    simp only [fallAll, List.map_cons, List.prod_cons, after]
    split_ifs with g
    · refine (mul_le_mul_left (ha.bind _ _ fun y _ => ha.map _ _ _) _).trans ?_
      rw [mul_mul_mul_comm]
      exact mul_le_mul' (h2 x R (h x List.mem_cons_self) g) ih
    · refine (mul_le_mul_left (ha.map _ _ _) _).trans ?_
      rw [mul_left_comm]
      exact mul_le_mul_right ih _

/-- A potential on the sums that are open pays for all later corruptions. -/
theorem apart_late (ha : Apart D) (hok : ∀ x, ok x → x.Fits) (h0 : ∀ x, x.Fits → 1 ≤ φ x)
    (h1 : ∀ x, x.Fits → D (first x) (first' x) * φ x ≤ .ofReal (price x))
    (h2 : ∀ i x R, x.Fits → x.Falls i → D (step x R i) (step' x R i) * φ (x.less i) ≤ φ x)
    (p : Prog (Ask N) Ask.Reply α) : ∀ (B : ℝ≥0∞) (s : List (Value N × ℤ)), (∀ x ∈ s.map Prod.fst, x.Fits) →
    Spends ok price p B → D (lawWith (lateBox ok first step) p s) (lawWith (lateBox ok first' step') p s) ≤
      ((s.map Prod.fst).map φ).prod * B := by
  induction p with
  | ret b =>
    intro B s hs c
    rw [lawWith_ret, lawWith_ret, ha.self]
    exact one_le_mul (List.one_le_prod_of_one_le fun y hy => by
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy; exact h0 x (hs x hx)) c
  | draw d k ih => exact fun B s hs c => ha.right d fun b _ => ih b B s hs (c b)
  | ask z k ih =>
    intro B s hs c
    rw [lawWith_ask, lawWith_ask]
    cases z with
    | corrupt i =>
      refine (ha.bind _ _ (r := (((s.map Prod.fst).map (after i)).map φ).prod * B) fun r hr => ?_).trans ?_
      · have e := fallAll_values step i s r hr
        rw [← e]
        refine ih r.1 B r.2 (fun x hx => ?_) (c r.1)
        rw [e] at hx
        obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
        exact (hs y hy).after i
      · rw [← mul_assoc]
        exact mul_le_mul_left (apart_fallAll ha i (h2 i) s hs) _
    | close x =>
      obtain ⟨B', hB, c⟩ := c
      by_cases f : ok x
      swap
      · simp only [lateBox, if_neg f, PMF.pure_bind]
        rw [if_neg f, one_mul] at hB
        exact (ih 0 B' s hs (c 0)).trans (mul_le_mul_right hB _)
      rw [if_pos f] at hB
      simp only [lateBox, if_pos f, PMF.bind_map]
      refine (ha.bind _ _ (r := φ x * ((s.map Prod.fst).map φ).prod * B') fun R _ =>
        ih R B' ((x, R) :: s) (List.forall_mem_cons.2 ⟨hok x f, hs⟩) (c R)).trans ?_
      calc _ = ((s.map Prod.fst).map φ).prod * (D (first x) (first' x) * φ x * B') := by ring
        _ ≤ _ := mul_le_mul_right ((mul_le_mul_left (h1 x (hok x f)) _).trans hB) _

theorem card_le (H : Finset (Fin N)) : #H ≤ N := by simpa using card_le_univ H

theorem apart_draws (hD : Apart D) {F : ℝ → ℝ} (h1 : ∀ κ, 1 ≤ κ → 1 ≤ F κ)
    (hF : ∀ (p p' : PMF ℤ) κ, 1 ≤ κ → RatioLe (.ofReal κ) p p' → RatioLe (.ofReal κ) p' p → D p p' ≤ .ofReal (F κ))
    {p : Prog (Ask N) Ask.Reply α} {B : ℝ≥0∞} (hok : ∀ x, ok x → x.Fits) (c : Spends ok (fun x => F (band x.σ N ^ 2) ^ N) p B) :
    D (result (realBox ok) p) (result (chainBox ok false) p) ≤ B := by
  have b2 (x : Value N) (f : x.Fits) : 1 ≤ band x.σ N ^ 2 := one_le_pow₀ (one_le_band f.1 N)
  have s1 (x : Value N) (f : x.Fits) := h1 _ (b2 x f)
  rw [result_real, result, result]
  refine (hD.map ..).trans ((apart_late hD hok (φ := fun x => .ofReal (F (band x.σ N ^ 2)) ^ (#x.H - 1))
    (fun x f => one_le_pow₀ (ENNReal.one_le_ofReal.2 (s1 x f))) (fun x f => ?_) (fun i x R f g => ?_) p B [] (by simp) c).trans
    (by simp))
  · obtain ⟨m, hm⟩ : ∃ m, #x.H = m + 1 := ⟨#x.H - 1, by have := card_pos.2 f.2; omega⟩
    have t := total_band f.1 x.c m x.H hm
    have le := card_le x.H
    have up : ENNReal.ofReal (band x.σ (m + 1)) ≤ .ofReal (band x.σ N ^ 2) := ENNReal.ofReal_le_ofReal
      ((band_mono (n := N) f.1 (by omega)).trans (by nlinarith [one_le_band f.1 N]))
    simp only [Bool.false_eq_true, if_false, add_zero, hm, Nat.add_sub_cancel]
    refine (mul_le_mul_left (hF _ _ _ (b2 x f) (t.1.mono up) (t.2.mono up)) _).trans ?_
    rw [← pow_succ', ENNReal.ofReal_pow (zero_le_one.trans (s1 x f))]
    exact pow_le_pow_right₀ (ENNReal.one_le_ofReal.2 (s1 x f)) (by omega)
  · have t := post_band f.1 x.c x.H R i g.1 g.2 (card_le x.H)
    refine (mul_le_mul_left (hF _ _ _ (b2 x f) t.1 t.2) _).trans (le_of_eq ?_)
    have := g.2
    simp only [Value.less, card_erase_of_mem g.1]
    rw [← pow_succ']
    congr 1
    omega

theorem boxDraws_holds : BoxDraws := fun _ _ _ n _ _ hok hn c =>
  apart_draws (apart_renyi (by exact_mod_cast (by omega : 1 < n))) (fun _ h => one_le_second h hn)
    (fun _ _ _ h a b => renyi_le_second h a b hn) hok c

theorem boxShift_holds : BoxShift := by
  intro N α ok a p B hok ha c
  have pos (x : Value N) (f : x.Fits) : 0 < x.σ := sigma_pos f.1
  have s2 : 0 < √2 := by positivity
  have hw (x : Value N) (f : x.Fits) : 1 ≤ x.σ / √2 := (one_le_div s2).2 f.1
  have wd (x : Value N) (f : x.Fits) : x.σ / √2 ≤ x.σ * left x.σ 0 1 / left x.σ 0 2 := by
    have := pos x f
    rw [left_zero (pos x f), left_zero (pos x f)]
    simp only [Nat.cast_one, sqrt_one, mul_one, Nat.cast_ofNat]
    exact le_of_eq (by field_simp)
  rw [result, result]
  refine (renyi_map ha ..).trans ((apart_late (apart_renyi ha) hok (φ := fun x => .ofReal (exp (cost x.σ 0 (x.σ / √2) a (0 - x.e) #x.H)))
    (fun x f => ENNReal.one_le_ofReal.2 (one_le_exp (cost_nonneg le_rfl (pos x f) (hw x f) ha _ (card_pos.2 f.2))))
    (fun x f => ?_) (fun i x R f g => ?_) p B [] (by simp) c).trans (by simp))
  · refine (first_shift le_rfl (pos x f) (hw x f) (wd x f) ha _ 0 x.e (card_pos.2 f.2)).trans
      (ENNReal.ofReal_le_ofReal (exp_le_exp.2 ?_))
    have : (#x.H : ℝ) ≤ N := by exact_mod_cast card_le x.H
    have := slope_nonneg (hw x f)
    simp only [zero_sub, abs_neg, neg_sq, zero_pow two_ne_zero, sub_zero]
    gcongr
  · have := link_shift x.c le_rfl (pos x f) (hw x f) (wd x f) ha 0 x.e x.H R i g.2
    simpa only [Value.less, card_erase_of_mem g.1, Bool.false_eq_true, if_false, if_true] using this

end Graupel.Adaptive
