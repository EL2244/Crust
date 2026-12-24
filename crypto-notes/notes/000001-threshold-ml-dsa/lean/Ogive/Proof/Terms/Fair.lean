import Ogive.Proof.Terms.Basic
/-! # Terms: fair weights on tables of values, and what a price bounds

A weight on tables of values is *fair* if it lies on tables that fit the facts and each move that keeps the facts keeps it. Under a fair weight an event has at
most its price as its share. -/
noncomputable section
namespace Ogive.Terms
open Classical Function Common Common.Hop
open scoped ENNReal
variable {𝒯 : Terms} {made : List 𝒯.H} {facts : List 𝒯.Fact} {m : Tab 𝒯.V → ℝ≥0∞}

/-- A move on tables. -/
def Move.lift (e : 𝒯.Move) : Tab 𝒯.V ≃ Tab 𝒯.V := Equiv.piCongrRight fun h => Equiv.optionCongr (e h)
theorem Move.lift_apply (e : 𝒯.Move) (T : Tab 𝒯.V) (h : 𝒯.H) : e.lift T h = (T h).map (e h) := rfl
theorem Move.lift_update (e : 𝒯.Move) (T : Tab 𝒯.V) (h : 𝒯.H) (v : 𝒯.V h) :
    e.lift (update T h (some v)) = update (e.lift T) h (some (e h v)) := by
  funext d
  by_cases x : d = h
  · subst x; simp only [Move.lift_apply, update_self, Option.map_some]
  · simp only [Move.lift_apply, update_of_ne x]
theorem Move.fill_lift (e : 𝒯.Move) {T : Tab 𝒯.V} {d : 𝒯.H} (h : (T d).isSome) : fill (e.lift T) d = e.act (fill T) d := by
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 h
  simp only [fill, Move.act, Move.lift_apply, hv, Option.map_some, Option.getD_some]
theorem fill_update_self (T : Tab 𝒯.V) (h : 𝒯.H) (v : 𝒯.V h) : fill (update T h (some v)) h = v := by simp only [fill, update_self, Option.getD_some]
theorem fill_update_of_ne (T : Tab 𝒯.V) {h d : 𝒯.H} (x : d ≠ h) (v : Option (𝒯.V h)) : fill (update T h v) d = fill T d := by
  simp only [fill, update_of_ne x]

structure Fair (made : List 𝒯.H) (facts : List 𝒯.Fact) (m : Tab 𝒯.V → ℝ≥0∞) : Prop where
  finite : ∑' T, m T ≠ ⊤
  dom : ∀ T, m T ≠ 0 → ∀ h, (T h).isSome ↔ h ∈ made
  fits : ∀ T, m T ≠ 0 → ∀ φ ∈ facts, φ.Holds (fill T)
  even : ∀ e : 𝒯.Move, e.Keeps facts → ∀ T, m (e.lift T) = m T
/-- The event reads only handles that are made. -/
def Within (made : List 𝒯.H) (E : 𝒯.Vals → Prop) : Prop := ∀ a a', (∀ d ∈ made, a d = a' d) → E a → E a'
theorem fair_start : Fair (𝒯 := 𝒯) [] [] fun T => ind (T = fun _ => none) where
  finite := by
    rw [tsum_eq_single (fun _ => none) fun T h => ind_neg h]
    exact ind_ne_top _
  dom T h d := by
    have : T = fun _ => none := by_contra fun x => h (ind_neg x)
    simp [this]
  fits _ _ _ h := nomatch h
  even e _ T := ind_congr (e.lift.apply_eq_iff_eq_symm_apply.trans (by
    have : e.lift.symm (fun _ => none) = fun _ => none := e.lift.symm_apply_eq.2 rfl
    rw [this]))

theorem Fair.cheap (f : Fair made facts m) {E : 𝒯.Vals → Prop} (w : Within made E) {n : ℕ} (c : Cheap facts E n) :
    n * ∑' T, m T * ind (E (fill T)) ≤ ∑' T, m T := by
  obtain ⟨e, keeps, sharp⟩ := c
  have one (δ : Fin n) : ∑' T, m T * ind (E (fill T)) ≤ ∑' T, m T * ind (E ((e δ).act (fill T))) := by
    rw [← (e δ).lift.tsum_eq]
    refine ENNReal.tsum_le_tsum fun T => ?_
    rw [f.even _ (keeps δ)]
    by_cases z : m T = 0
    · simp only [z, zero_mul, le_refl]
    · exact mul_le_mul_right (ind_mono (w _ _ fun d hd => (e δ).fill_lift ((f.dom T z d).2 hd))) _
  calc (n : ℝ≥0∞) * ∑' T, m T * ind (E (fill T)) = ∑ _δ : Fin n, ∑' T, m T * ind (E (fill T)) := by simp
    _ ≤ ∑ δ : Fin n, ∑' T, m T * ind (E ((e δ).act (fill T))) := Finset.sum_le_sum fun δ _ => one δ
    _ = ∑' T, m T * ∑ δ : Fin n, ind (E ((e δ).act (fill T))) := by
      rw [← Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
      simp only [Finset.mul_sum]
    _ ≤ ∑' T, m T := ENNReal.tsum_le_tsum fun T => by
      by_cases z : m T = 0
      · simp only [z, zero_mul, le_refl]
      refine mul_le_of_le_one_right' ?_
      by_cases x : ∃ δ, E ((e δ).act (fill T))
      · obtain ⟨δ, hδ⟩ := x
        rw [Finset.sum_eq_single δ (fun δ' _ ne => ind_neg fun h => ne (sharp _ (f.fits T z) _ _ h hδ)) (by simp)]
        exact ind_le_one _
      · rw [Finset.sum_eq_zero fun δ _ => ind_neg fun h => x ⟨δ, h⟩]
        exact zero_le_one
/-- An event has at most its price as its share. -/
theorem Fair.price (f : Fair made facts m) {E : 𝒯.Vals → Prop} (w : Within made E) :
    ∑' T, m T * ind (E (fill T)) ≤ price facts E * ∑' T, m T := by
  by_cases z : ∑' T, m T = 0
  · refine le_trans (le_trans (ENNReal.tsum_le_tsum fun T => mul_le_of_le_one_right' (ind_le_one _)) z.le) zero_le
  rw [← ENNReal.div_le_iff z f.finite]
  refine le_iInf₂ fun n c => ?_
  rw [ENNReal.div_le_iff z f.finite]
  rcases Nat.eq_zero_or_pos n with rfl | p
  · rw [Nat.cast_zero, ENNReal.inv_zero, ENNReal.top_mul z]; exact le_top
  · have n0 : (n : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 p.ne'
    rw [← ENNReal.mul_le_mul_iff_right n0 (ENNReal.natCast_ne_top n), ← mul_assoc, ENNReal.mul_inv_cancel n0 (ENNReal.natCast_ne_top n), one_mul]
    exact f.cheap w c
theorem Fair.prices (f : Fair made facts m) {ι : Type} (l : List ι) {E : ι → 𝒯.Vals → Prop} (w : ∀ y ∈ l, Within made (E y)) :
    ∑' T, m T * ind (∃ y ∈ l, E y (fill T)) ≤ (l.map fun y => Terms.price facts (E y)).sum * ∑' T, m T := by
  induction l with
  | nil => simp [ind]
  | cons y l ih =>
    rw [List.map_cons, List.sum_cons, add_mul]
    refine le_trans ?_ (add_le_add (f.price (w y (List.mem_cons_self ..))) (ih fun y hy => w y (List.mem_cons_of_mem _ hy)))
    rw [← ENNReal.tsum_add]
    refine ENNReal.tsum_le_tsum fun T => ?_
    rw [← mul_add, ind_congr (List.exists_mem_cons_iff (fun y => E y (fill T)) y l)]
    exact mul_le_mul_right (ind_or_le _ _) _
/-- A call meets a hidden point or value with at most its prices as the share. -/
theorem Fair.meets {s : 𝒯.State} (f : Fair s.made s.facts m) (sane : s.Sane) {x : 𝒯.Call} (c : s.prices x ≠ ⊤) :
    ∑' T, m T * ind (s.Meets (fill T) x) ≤ s.prices x * ∑' T, m T := by
  have fee {l : List 𝒯.H} {y : ℝ≥0∞} (c : s.fee l + y ≠ ⊤) : ∀ d ∈ l, d ∈ s.made := State.fee_ne_top.1 (ENNReal.add_ne_top.1 c).1
  have pt {h : 𝒯.H} (n : ∀ d ∈ 𝒯.needs h, d ∈ s.made) {a a' : 𝒯.Vals} (e : ∀ d ∈ s.made, a d = a' d) : 𝒯.point h a = 𝒯.point h a' :=
    𝒯.point_local h a a' fun d hd => e d (n d hd)
  have none {x : 𝒯.Call} (h : ∀ a, ¬ s.Meets a x) : ∑' T, m T * ind (s.Meets (fill T) x) ≤ s.prices x * ∑' T, m T := by
    simp only [ind_neg (h _), mul_zero, tsum_zero, zero_le]
  cases x with
  | ask z => exact f.prices s.shut (E := fun h a => 𝒯.point h a = z) fun h hh a a' e k => (pt (sane.needs h (sane.shut h hh)) e).symm.trans k
  | make h =>
    by_cases k : h ∈ s.made
    · exact none fun a x => x.1 k
    simp only [State.prices, if_neg k, add_assoc] at c ⊢
    have n := fee c
    refine le_trans ?_ (mul_le_mul_left le_add_self _)
    rw [add_mul]
    refine le_trans ?_ (add_le_add (f.prices s.asked (E := fun z a => 𝒯.point h a = z) fun z _ a a' e k => (pt n e).symm.trans k)
      (f.prices s.made (E := fun h' a => 𝒯.point h a = 𝒯.point h' a) fun h' hh a a' e k => (pt n e).symm.trans (k.trans (pt (sane.needs h' hh) e))))
    rw [← ENNReal.tsum_add]
    refine ENNReal.tsum_le_tsum fun T => ?_
    rw [← mul_add]
    exact mul_le_mul_right ((ind_mono fun x => x.2.imp_left fun y => ⟨_, y, rfl⟩).trans (ind_or_le _ _)) _
  | bind h =>
    by_cases k : h ∈ s.made
    · exact none fun a x => x.1 k
    simp only [State.prices, if_neg k] at c ⊢
    split_ifs at c ⊢ with o
    · exact (c rfl).elim
    refine le_trans ?_ (mul_le_mul_left le_add_self _)
    refine le_trans ?_ (f.prices s.guarded (E := fun h' a => 𝒯.point h a = 𝒯.point h' a) fun h' hh a a' e k =>
      (pt (fee c) e).symm.trans (k.trans (pt (sane.needs h' (List.mem_filter.1 hh).1) e)))
    exact ENNReal.tsum_le_tsum fun T => mul_le_mul_right (ind_mono fun x => x.2) _
  | test t =>
    exact (f.price (E := 𝒯.holds t) fun a a' e => 𝒯.holds_local t a a' fun d hd => e d (fee c d hd)).trans (mul_le_mul_left le_add_self _)
  | unlock P => exact none fun _ => id
  | get h => exact none fun _ => id
  | look b => exact none fun _ => id
  | note d => exact none fun _ => id
end Ogive.Terms
