import Ogive.Proof.Terms.Fair
/-! # Terms: the chance that one call hits -/
noncomputable section
namespace Ogive.Terms
open Classical Function Common Common.Hop
open scoped ENNReal
variable {𝒯 : Terms} {s : 𝒯.State} {a a' : 𝒯.Vals} {T : Tab 𝒯.V} {G : Tab 𝒯.W}

/-- Each mark that was heard has its call, and each entry of the public table has a call or a fact. -/
structure Posted (s : 𝒯.State) (G : Tab 𝒯.W) : Prop where
  heard : s.heard.length ≤ s.asked.length
  table : ∀ z, G z ≠ none → z ∈ s.asked ∨ ∃ h ∈ s.made, Fact.at h z ∈ s.facts
theorem Posted.fresh (b : Posted s G) (fits : ∀ φ ∈ s.facts, φ.Holds a) {z : 𝒯.Z} (f : s.Fresh a z) : G z = none := by_contra fun x =>
  (b.table z x).elim f.1 fun ⟨h, hh, k⟩ => f.2 h hh (fits _ k)
theorem Posted.marks (b : Posted s G) (a : 𝒯.Vals) : (s.marks a).length ≤ s.count := by
  have := b.heard
  have := List.length_filterMap_le (fun h => 𝒯.stamp h (a h)) s.made
  simp only [State.marks, State.count, List.length_append]; omega
theorem avg_mark {β : Type} (p : PMF β) (m : β → Option 𝒯.D) (l : List 𝒯.D) : avg p (fun y => ind (∃ d ∈ m y, d ∈ l)) ≤ peak p m * l.length := by
  induction l with
  | nil => simp [ind, avg]
  | cons d l ih =>
    rw [List.length_cons, Nat.cast_succ, mul_add, mul_one, add_comm]
    refine le_trans ?_ (add_le_add (le_iSup (fun d => p.toOuterMeasure {y | m y = some d}) d) ih)
    have : p.toOuterMeasure {y | m y = some d} = avg p fun y => ind (m y = some d) := by
      rw [PMF.toOuterMeasure_apply]
      exact tsum_congr fun y => by by_cases h : m y = some d <;> simp [ind, Set.indicator, h]
    rw [this, ← Key.avg_add]
    refine avg_le_avg fun y _ => (ind_mono ?_).trans (ind_or_le _ _)
    rintro ⟨d', h, k⟩
    rcases List.mem_cons.1 k with rfl | k
    exacts [.inl h, .inr ⟨d', h, k⟩]
theorem mem_call {z : 𝒯.Z} {r} (h : r ∈ (lazyT 𝒯.ν (call z) G).support) : r.2 = G ∨ r.2 = update G z (some r.1) := by
  cases e : G z with
  | some v => rw [call, lazyT_ask_some _ e] at h; exact .inl (congrArg Prod.snd ((PMF.mem_support_pure_iff ..).1 h))
  | none =>
    rw [call, lazyT_ask_none _ e] at h
    obtain ⟨v, _, h⟩ := (PMF.mem_support_bind_iff ..).1 h
    obtain rfl := (PMF.mem_support_pure_iff ..).1 h
    exact .inr rfl
theorem avg_call {z : 𝒯.Z} (e : G z = none) (F : 𝒯.W z → ℝ≥0∞) : avg (lazyT 𝒯.ν (call z) G) (fun r => F r.1) = avg (𝒯.ν z) F := by
  rw [call, lazyT_ask_none _ e, Key.avg_bind']
  exact congrArg _ (funext fun v => avg_pure _ _)
theorem fill_update (T : Tab 𝒯.V) (y : 𝒯.H) (v : 𝒯.V y) : fill (update T y (some v)) = update (fill T) y v := funext fun d => by
  by_cases x : d = y
  · subst x; rw [fill_update_self, update_self]
  · rw [fill_update_of_ne T x, update_of_ne x]
theorem point_update (y : 𝒯.H) (a : 𝒯.Vals) (v : 𝒯.V y) : 𝒯.point y (update a y v) = 𝒯.point y a :=
  𝒯.point_local _ _ _ fun d hd => update_of_ne (ne_of_mem_of_not_mem hd (not_mem_needs y)) ..
section
variable (sane : s.Sane) {y : 𝒯.H} (new : y ∉ s.made) (v : 𝒯.V y)
include sane new
theorem point_update_made {h : 𝒯.H} (hh : h ∈ s.made) : 𝒯.point h (update a y v) = 𝒯.point h a :=
  𝒯.point_local _ _ _ fun d hd => update_of_ne (ne_of_mem_of_not_mem (sane.needs h hh d hd) new) ..
theorem fresh_update {z : 𝒯.Z} (f : s.Fresh (update a y v) z) : s.Fresh a z := ⟨f.1, fun h hh => point_update_made sane new v hh ▸ f.2 h hh⟩
omit sane in
theorem marks_update : s.marks (update a y v) = s.marks a := by
  unfold State.marks; congr 1; exact List.filterMap_congr fun h m => by rw [update_of_ne (ne_of_mem_of_not_mem m new)]
end

/-- The chance of a hit at one call, on a table that fits the facts. -/
theorem avg_hit (h : ¬ s.hit) (sane : s.Sane) (b : Posted s G) (fits : ∀ φ ∈ s.facts, φ.Holds (fill T)) (x : 𝒯.Call) :
    avg (kernel x ⟨s, T, G⟩) (fun r => ind r.2.s.hit) ≤ ind (s.Meets (fill T) x) + s.risk x := by
  have split {β : Type} (p : PMF β) {P : Prop} {E E' : β → Prop} {c : ℝ≥0∞} (k : ∀ y, E y → P ∨ E' y) (l : avg p (fun y => ind (E' y)) ≤ c) :
      avg p (fun y => ind (E y)) ≤ ind P + c := by
    refine le_trans ?_ (add_le_add_right l _)
    rw [← avg_const p (ind P), ← Key.avg_add]
    exact avg_le_avg fun y _ => (ind_mono (k y)).trans (ind_or_le _ _)
  have cap {c : ℝ≥0∞} : c * (s.marks (fill T)).length ≤ c * s.count := mul_le_mul_right (Nat.cast_le.2 (b.marks _)) _
  have never {β : Type} (p : PMF β) {c : ℝ≥0∞} {P : Prop} {E : β → Prop} (n : ¬ P) : avg p (fun y => ind (P ∧ E y)) ≤ c := by
    simp only [n, false_and, ind_neg not_false, avg_const, zero_le]
  cases x with
  | ask z =>
    simp only [kernel, avg_map, comp_def]
    refine split _ (fun r k => k.resolve_left h) ?_
    by_cases f : s.Fresh (fill T) z
    · refine le_trans (avg_le_avg fun r _ => ind_mono And.right) ?_
      exact ((avg_call (b.fresh fits f) fun y => ind (∃ d ∈ 𝒯.mark z y, d ∈ s.marks (fill T))).trans_le (avg_mark ..)).trans cap
    · exact never _ f
  | make y =>
    by_cases m : y ∈ s.made
    · simp only [kernel, if_pos m, avg_pure]
      exact (ind_neg fun k => (k.resolve_left h).elim (·.1 m) (·.1 m)).trans_le zero_le
    simp only [kernel, if_neg m, avg_map, comp_def, fill_update, State.risk]
    refine split _ (E' := fun v => ∃ d ∈ 𝒯.stamp y v, d ∈ s.marks (fill T)) (fun v k => (k.resolve_left h).imp ?_ ?_) ((avg_mark ..).trans cap)
    · rintro ⟨_, k⟩
      rw [point_update] at k
      exact ⟨m, k.imp_right fun ⟨h', hh, e⟩ => ⟨h', hh, e.trans (point_update_made sane m v hh)⟩⟩
    · rintro ⟨_, _, k⟩
      rwa [update_self, marks_update m] at k
  | bind y =>
    by_cases m : y ∈ s.made
    · simp only [kernel, if_pos m, avg_pure]
      exact (ind_neg fun k => (k.resolve_left h).elim (·.1 m) (·.1 m)).trans_le zero_le
    simp only [kernel, if_neg m, avg_map, comp_def, fill_update, State.risk]
    refine split _ (E' := fun r => s.Fresh (fill T) (𝒯.point y (fill T)) ∧ ∃ d ∈ 𝒯.stamp y (cast (𝒯.same y (fill T)) r.1), d ∈ s.marks (fill T))
      (fun r k => (k.resolve_left h).imp ?_ ?_) ?_
    · rintro ⟨_, h', hh, e⟩
      rw [point_update] at e
      exact ⟨m, h', hh, e.trans (point_update_made sane m _ (List.mem_filter.1 hh).1)⟩
    · rintro ⟨_, f, k⟩
      rw [point_update] at f
      rw [update_self, marks_update m] at k
      exact ⟨fresh_update sane m _ f, k⟩
    · by_cases f : s.Fresh (fill T) (𝒯.point y (fill T))
      · refine le_trans (avg_le_avg fun r _ => ind_mono And.right) (le_trans (le_of_eq ?_) ((avg_mark (𝒯.μ y) (𝒯.stamp y) _).trans cap))
        rw [← map_law y (fill T), avg_map]
        exact avg_call (b.fresh fits f) fun v => ind (∃ d ∈ 𝒯.stamp y (cast (𝒯.same y (fill T)) v), d ∈ s.marks (fill T))
      · exact never _ f
  | _ =>
    simp only [kernel, avg_pure]
    exact (ind_mono fun k => (k.resolve_left h).resolve_right id).trans le_self_add
theorem Fair.hit {m : Tab 𝒯.V → ℝ≥0∞} (f : Fair s.made s.facts m) (h : ¬ s.hit) (sane : s.Sane) (b : Posted s G) {x : 𝒯.Call} (c : s.cost x ≠ ⊤) :
    ∑' T, m T * avg (kernel x ⟨s, T, G⟩) (fun r => ind r.2.s.hit) ≤ s.cost x * ∑' T, m T := by
  rw [State.cost, add_mul, mul_comm (s.risk x), ← ENNReal.tsum_mul_right]
  refine le_trans ?_ (add_le_add_left (f.meets sane (ENNReal.add_ne_top.1 c).1) _)
  rw [← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun T => ?_
  rw [← mul_add]
  by_cases z : m T = 0
  · simp only [z, zero_mul, le_refl]
  · exact mul_le_mul_right (avg_hit h sane b (f.fits T z) x) _
end Ogive.Terms
