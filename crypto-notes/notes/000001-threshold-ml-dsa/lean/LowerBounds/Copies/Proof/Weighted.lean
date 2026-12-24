import LowerBounds.Copies.Proof.WeightedTail
import LowerBounds.Copies.Proof.Budget
/-! # Proof of the shared budget by weight -/
noncomputable section
namespace LowerBounds.Copies
open Classical Common LowerBounds.Leak Function Finset
open scoped ENNReal NNReal
variable {Ω K ι W St In Out : Type} {ℓ : ℕ} (S : Capped Ω K ι St In Out ℓ) (w : Out → ℝ≥0) (π : Worlds ι W)
  (A : K → W → List (Option (Seen Out ℓ)) → In) (quiet : In) (n : ℕ)

namespace Capped
/-- What the world of a process hears has the distribution of its lone run. -/
theorem together_heard (i : ι) : (S.together π A n).map (fun z => π.heard S.who i z.2) =
    (S.loneSeen π A quiet n i).map (π.heard S.who i) := by
  simp only [together, loneSeen, play, PMF.map_bind, PMF.map_comp]
  congr 1; funext ω
  have := congrArg (PMF.map Prod.snd) (merging _ _ _ _ _ (S.net (S.key ω)) π (A (S.record ω)) quiet (S.first ω) n i)
  simp only [PMF.map_comp] at this
  exact this

theorem together_spent (i : ι) :
    (S.together π A n).map (fun z => S.spent w i z.2) = (S.loneSeen π A quiet n i).map (S.spent w i) := by
  let F : List (Option (Seen Out ℓ)) → ℝ≥0 := fun l =>
    (l.mapIdx fun t o => o.elim 0 fun o => if S.who t = i ∧ o.2.isSome then w o.1 else 0).sum
  have e : ∀ h, F (π.heard S.who i h) = S.spent w i h := fun h => by
    unfold F spent Worlds.heard
    congr 1
    apply List.ext_getElem (by simp)
    intro t h1 h2
    by_cases hw : S.who t = i
    · simp [hw]
    · simp only [List.getElem_mapIdx, hw, false_and, if_false]
      split_ifs <;> rfl
  have := congrArg (PMF.map F) (S.together_heard π A quiet n i)
  simpa only [PMF.map_comp, comp_def, e] using this

theorem sum_spent [Fintype ι] (h : List (Seen Out ℓ)) : ∑ i, S.spent w i h = total (weighed w h) := by
  induction h using List.reverseRecOn with
  | nil => simp [spent, weighed, total]
  | append_singleton h o ih =>
    have : ∀ i, S.spent w i (h ++ [o]) = S.spent w i h + if S.who h.length = i ∧ o.2.isSome then w o.1 else 0 := by
      intro i; simp [spent, List.mapIdx_append]
    simp only [this, sum_add_distrib, ih]
    rcases o with ⟨o, _ | a⟩ <;> simp [weighed, total, List.filterMap_append]

theorem answersIn_le {P : Out → Prop} {a : ℝ≥0} (hP : ∀ o, P o → a ≤ w o) (i : ι) (h : List (Seen Out ℓ)) :
    S.answersIn P i h * a ≤ S.spent w i h := by
  induction h using List.reverseRecOn with
  | nil => simp [answersIn]
  | append_singleton h o ih =>
    simp only [answersIn, spent, List.mapIdx_append, List.sum_append, Nat.cast_add, add_mul] at ih ⊢
    refine add_le_add ih ?_
    by_cases hc : S.who h.length = i ∧ o.2.isSome ∧ P o.1
    · simp [hc.1, hc.2.1, hc.2.2, hP _ hc.2.2]
    · simp [hc]

theorem heavy_le {τ Q η B : ℕ} {v : ℝ≥0} (h : S.Weighted w τ v η B) (hQ : 0 < Q) :
    (S.together π A n).toOuterMeasure {z | Q ≤ total (weighed w z.2)} ≤
      S.winWeighted w π A n τ + .ofReal (bound ℓ τ Q v η B) := by
  refine le_trans ?_ (add_le_add_right
    (weightedRecovery _ _ _ _ _ _ ℓ τ Q n η B v S w (fun k => π.merged S.who (A k)) h hQ) _)
  refine le_trans (MeasureTheory.measure_mono fun z hz => ?_) (MeasureTheory.measure_union_le _ _)
  by_cases hg : weightedMean τ (weighed w z.2) = z.1
  · exact Or.inl hg
  · exact Or.inr ⟨hz, hg⟩
end Capped

theorem weightedSure : WeightedSure := by
  intro Ω K ι W St In Out _ ℓ τ Q n η B v S w π A quiet X h hQ hX
  have h1 : (S.together π A n).toOuterMeasure {z | Q ≤ total (weighed w z.2)}ᶜ ≤
      ∑ i, (S.loneSeen π A quiet n i).toOuterMeasure {h | S.spent w i h < X i} := by
    have e : ∀ i, (S.loneSeen π A quiet n i).toOuterMeasure {h | S.spent w i h < X i} =
        (S.together π A n).toOuterMeasure {z | S.spent w i z.2 < X i} := fun i => by
      have := congrArg (fun p => p.toOuterMeasure {x | x < X i}) (S.together_spent w π A quiet n i)
      simp only [PMF.toOuterMeasure_map_apply] at this
      exact this.symm
    simp only [e]
    refine le_trans (MeasureTheory.measure_mono fun z hz => ?_) (MeasureTheory.measure_iUnion_fintype_le _ _)
    by_contra hc
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_lt] at hc
    exact hz (hX.trans ((sum_le_sum fun i _ => hc i).trans (S.sum_spent w z.2).le))
  calc 1 = _ := (prob_compl (S.together π A n) {z | Q ≤ total (weighed w z.2)}).symm
    _ ≤ _ := add_le_add (S.heavy_le w π A n h hQ) h1
    _ = _ := by ring

theorem weightedMean_budget : WeightedMean := by
  intro Ω K ι W St In Out _ ℓ τ Q n η B v c S w π A quiet h hQ
  refine le_trans ?_ (add_le_add_right (mul_le_mul_right (S.heavy_le w π A n h hQ) _) _)
  have e : ∀ i, Common.mean (S.loneSeen π A quiet n i) (fun h => (min (S.spent w i h) c : ℝ≥0)) =
      Common.mean (S.together π A n) fun z => (min (S.spent w i z.2) c : ℝ≥0) := fun i => by
    have := congrArg (fun p => Common.mean p fun x => (min x c : ℝ≥0)) (S.together_spent w π A quiet n i)
    simpa only [mean_map] using this.symm
  simp only [e]
  rw [← mean_sum, prob_eq, ← mean_mul, ← mean_const (S.together π A n) Q, ← mean_add]
  refine mean_mono fun z _ => ?_
  by_cases hz : Q ≤ total (weighed w z.2)
  · have : ∑ i, min (S.spent w i z.2) c ≤ Fintype.card ι * c := by
      simpa using sum_le_card_nsmul univ (fun i => min (S.spent w i z.2) c) c fun i _ => min_le_right _ _
    simp only [ind, Set.mem_ofPred_eq, hz, if_true, mul_one]
    refine le_add_left ?_
    exact_mod_cast this
  · have : ∑ i, min (S.spent w i z.2) c ≤ Q :=
      (sum_le_sum fun i _ => min_le_left _ _).trans ((S.sum_spent w z.2).le.trans (not_le.1 hz).le)
    refine le_add_right ?_
    exact_mod_cast this

theorem groupShares : GroupShares := by
  intro Ω K ι W St In Out _ ℓ τ Q n η B T v S shape π A quiet X s h w hS hQ hT hX
  have hT' : (0 : ℝ≥0) < T := by exact_mod_cast hT
  refine (weightedSure Ω K ι W St In Out ℓ τ Q n η B v S w π A quiet (fun i => X i * (s i / (T * h i))) hS hQ ?_).trans
    (add_le_add_left (add_le_add_right (sum_le_sum fun i _ => MeasureTheory.measure_mono fun seen hs => ?_) _) _)
  · refine le_of_mul_le_mul_left (hX.trans (le_of_eq ?_)) hT'
    rw [mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [div_mul_eq_div_div_swap, ← mul_div_assoc, mul_div_cancel₀ _ hT'.ne', mul_div_assoc]
  · have h1 := S.answersIn_le w (P := (shape · = (s i, h i))) (a := s i / (T * h i)) (fun o ho => by simp [w, ho]) i seen
    exact_mod_cast lt_of_mul_lt_mul_right (h1.trans_lt hs) zero_le
end LowerBounds.Copies
