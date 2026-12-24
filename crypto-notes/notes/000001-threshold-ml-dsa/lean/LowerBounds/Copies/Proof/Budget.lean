import LowerBounds.Copies.Proof.Recovery
import LowerBounds.Copies.Proof.Net
/-! # Proof of the shared budget -/
noncomputable section
namespace LowerBounds.Copies
open Classical Common LowerBounds.Leak Function Finset
open scoped ENNReal NNReal
variable {Ω K ι W St In Out : Type} {ℓ : ℕ} (S : Capped Ω K ι St In Out ℓ) (π : Worlds ι W)
  (A : K → W → List (Option (Seen Out ℓ)) → In) (quiet : In) (n : ℕ)
attribute [local irreducible] LowerBounds.Leak.Ball

namespace Capped
/-- The count of a process, read from what its world has heard. -/
def answersOf (i : ι) (l : List (Option (Seen Out ℓ))) : ℕ :=
  (l.mapIdx fun t o => if S.who t = i ∧ (o.bind Prod.snd).isSome then 1 else 0).sum

theorem answers_heard (i : ι) (h : List (Seen Out ℓ)) : S.answersOf i (π.heard S.who i h) = S.answers i h := by
  unfold answersOf answers Worlds.heard
  congr 1
  apply List.ext_getElem (by simp)
  intro t h1 h2
  by_cases hw : S.who t = i <;> simp [hw]

/-- The count of each process has the distribution of its lone run. -/
theorem together_answers (i : ι) :
    (S.together π A n).map (fun z => S.answers i z.2) = S.lone π A quiet n i := by
  simp only [together, lone, play, PMF.map_bind, PMF.map_comp]
  congr 1; funext ω
  have := congrArg (PMF.map fun v => S.answersOf i v.2)
    (merging _ _ _ _ _ (S.net (S.key ω)) π (A (S.record ω)) quiet (S.first ω) n i)
  simp only [PMF.map_comp] at this
  have e : ((fun v : (ι → Option St) × List (Option (Seen Out ℓ)) => S.answersOf i v.2) ∘
      π.view (S.net (S.key ω)).who i) = fun x : Config ι St (Seen Out ℓ) => S.answers i x.2 :=
    funext fun x => S.answers_heard π i x.2
  rw [e] at this
  exact this

theorem sum_answers [Fintype ι] (h : List (Seen Out ℓ)) : ∑ i, S.answers i h = (samples h).length := by
  induction h using List.reverseRecOn with
  | nil => simp [answers, samples]
  | append_singleton h o ih =>
    have : ∀ i, S.answers i (h ++ [o]) = S.answers i h + if S.who h.length = i ∧ o.2.isSome then 1 else 0 := by
      intro i; simp [answers, List.mapIdx_append]
    simp only [this, sum_add_distrib, ih]
    rcases o with ⟨o, _ | a⟩ <;> simp [samples, List.filterMap_append]

/-- If `Q` responses are seen, the attack wins or the estimate fails. -/
theorem many_le {Q η B : ℕ} {v : ℝ≥0} {ε : ℝ≥0∞} {est : Estimate ℓ} (h : S.Short v η B)
    (hC : Ceiling S.chal v η B est Q ε) :
    (S.together π A n).toOuterMeasure {z | Q ≤ (samples z.2).length} ≤
      S.win π A n est Q + ε := by
  refine le_trans ?_ (add_le_add_right (recovery _ _ _ _ _ _ ℓ Q n η B v ε est S (fun k => π.merged S.who (A k)) h hC) _)
  refine le_trans (MeasureTheory.measure_mono fun z hz => ?_) (MeasureTheory.measure_union_le _ _)
  by_cases hg : est ((samples z.2).take Q) = z.1
  · exact Or.inl hg
  · exact Or.inr ⟨hz, hg⟩

/-- The sum of the cut counts, against the event that `Q` responses are seen. -/
theorem mean_le [Fintype ι] (Q c : ℕ) : ∑ i, Common.mean (S.lone π A quiet n i) (fun x => (min x c : ℕ)) ≤
    Q + Fintype.card ι * c * (S.together π A n).toOuterMeasure {z | Q ≤ (samples z.2).length} := by
  simp only [← S.together_answers π A quiet n, mean_map]
  rw [← mean_sum, prob_eq, ← mean_mul, ← mean_const (S.together π A n) Q, ← mean_add]
  refine mean_mono fun z _ => ?_
  by_cases hz : Q ≤ (samples z.2).length
  · have : ∑ i, min (S.answers i z.2) c ≤ Fintype.card ι * c := by
      simpa using sum_le_card_nsmul univ (fun i => min (S.answers i z.2) c) c fun i _ => min_le_right _ _
    simp only [ind, Set.mem_ofPred_eq, hz, if_true, mul_one]
    refine le_add_left ?_
    exact_mod_cast this
  · have : ∑ i, min (S.answers i z.2) c ≤ Q :=
      (sum_le_sum fun i _ => min_le_left _ _).trans (by rw [S.sum_answers]; omega)
    refine le_add_right ?_
    exact_mod_cast this
end Capped

theorem sureBudget : SureBudget := by
  intro Ω K ι W St In Out _ ℓ Q n η B v ε est S π A quiet X h hC hQ
  have h1 : (S.together π A n).toOuterMeasure {z | Q ≤ (samples z.2).length}ᶜ ≤
      ∑ i, (S.lone π A quiet n i).toOuterMeasure {x | x < X i} := by
    simp only [← S.together_answers π A quiet n, PMF.toOuterMeasure_map_apply]
    refine le_trans (MeasureTheory.measure_mono fun z hz => ?_) (MeasureTheory.measure_iUnion_fintype_le _ _)
    by_contra hc
    simp only [Set.mem_iUnion, Set.mem_preimage, Set.mem_ofPred_eq, not_exists, not_lt] at hc
    exact hz (hQ.trans ((sum_le_sum fun i _ => hc i).trans (S.sum_answers z.2).le))
  calc 1 = _ := (prob_compl (S.together π A n) {z | Q ≤ (samples z.2).length}).symm
    _ ≤ _ := add_le_add (S.many_le π A n h hC) h1
    _ = _ := by ring

theorem meanBudget : MeanBudget := by
  intro Ω K ι W St In Out _ ℓ Q n η B c v ε est S π A quiet h hC
  exact (S.mean_le π A quiet n Q c).trans (add_le_add_right (mul_le_mul_right (S.many_le π A n h hC) _) _)

theorem copiesPool : CopiesPool := by
  intro Ω K W St In Out M ℓ Q n η B v ε p est S π A quiet h hC hM hp hQ
  have h1 := meanBudget Ω K (Fin M) W St In Out ℓ Q n η B 1 v ε est S π A quiet h hC
  set w := S.win π A n est Q + ε
  have h2 : (M : ℝ≥0∞) * p ≤ ∑ i, Common.mean (S.lone π A quiet n i) (fun x => (min x 1 : ℕ)) := by
    have : ∀ i, p ≤ Common.mean (S.lone π A quiet n i) (fun x => (min x 1 : ℕ)) := fun i => by
      refine (hp i).trans ?_
      rw [prob_eq]
      refine mean_mono fun x _ => ?_
      by_cases hx : 1 ≤ x <;> simp [ind, hx]
    simpa using card_nsmul_le_sum univ _ p fun i _ => this i
  have hp1 : p ≤ 1 := (hp ⟨0, hM⟩).trans (by
    rw [← prob_compl (S.lone π A quiet n ⟨0, hM⟩) {x | 1 ≤ x}]; exact le_self_add)
  have hfin : (M : ℝ≥0∞) * p ≠ ⊤ := ENNReal.mul_ne_top (by simp) (ne_top_of_le_ne_top ENNReal.one_ne_top hp1)
  simp only [Fintype.card_fin, Nat.cast_one, mul_one] at h1
  have h3 : (M : ℝ≥0∞) * p + M * p ≤ M * p + M * (w * 2) := by
    calc (M : ℝ≥0∞) * p + M * p ≤ (Q + M * w) + (Q + M * w) := add_le_add (h2.trans h1) (h2.trans h1)
      _ = 2 * Q + M * (w * 2) := by ring
      _ ≤ _ := add_le_add_left hQ _
  have h4 := (ENNReal.add_le_add_iff_left hfin).1 h3
  have h5 := (ENNReal.mul_le_mul_iff_right (by simpa using hM.ne') (by simp)).1 h4
  exact ENNReal.div_le_of_le_mul h5

theorem bound_17_25 : bound 6 49 (2 ^ 26) ((6000 ^ 2 : ℝ≥0) : ℝ) 68 48000 ≤ 1 / 16 := by
  have h1 : (49152 : ℝ) ≤ Real.exp 11 := by
    rw [show (11 : ℝ) = (11 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
    exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le 11)
  have h2 : Real.exp (-11) ≤ 1 / 49152 := by
    rw [Real.exp_neg, one_div]; exact inv_anti₀ (by norm_num) h1
  unfold bound
  refine le_trans (mul_le_mul_of_nonneg_left ((Real.exp_le_exp.2 ?_).trans h2) (by norm_num)) (by norm_num)
  norm_num

theorem shareAt17Of25 : ShareAt17Of25 := by
  intro Ω K W St In Out n ν S π A quiet h hf hb hν
  have h1 := sureBudget Ω K (Fin 9) W St In Out 6 (2 ^ 26) n _ _ _ _ _ S π A quiet (fun _ => 7456541) h
    (meanIsCeiling 6 49 _ _ _ _ _ (by norm_num) (by norm_num) (by norm_num) hf hb) (by simp)
  have h2 : ∑ i, (S.lone π A quiet n i).toOuterMeasure {x | x < 7456541} ≤ 9 * ν := by
    simpa using sum_le_card_nsmul univ _ ν fun i _ => hν i
  have h3 : ENNReal.ofReal (bound 6 49 (2 ^ 26) ((6000 ^ 2 : ℝ≥0) : ℝ) 68 48000) ≤ 1 / 16 := by
    refine (ENNReal.ofReal_le_ofReal bound_17_25).trans (le_of_eq ?_)
    rw [ENNReal.ofReal_div_of_pos (by norm_num)]; simp
  have h4 : (15 / 16 : ℝ≥0∞) + 1 / 16 = 1 := by
    rw [ENNReal.div_add_div_same, show (15 + 1 : ℝ≥0∞) = 16 by norm_num, ENNReal.div_self] <;> simp
  refine (ENNReal.add_le_add_iff_right (a := 1 / 16) (by simp)).1 (h4.le.trans (h1.trans ?_))
  exact add_le_add (add_le_add_right h2 _) h3
end LowerBounds.Copies
