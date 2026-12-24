import LowerBounds.Reject.Check.Proof.Weighted
import LowerBounds.Reject.Check.Proof.Play
/-! # The chain over responses

Fix responses `z`. Let `S k z` be the best pass rate, in the mean over the data, when the parties before `k` feed states
that show the responses `z` and the others are honest. Near-best states form a play of the game, so the premise bounds
party `k`'s error there by `ε (p + S k z)`, and the weighted bound gives
`S k z ≤ Σ_t w_k t · S (k + 1) (z with t at k) + λ_k ε (p + S k z)`. At `k = T` the check decides, and `S 0 z = p`. -/
noncomputable section
namespace LowerBounds.Reject.Check
open Classical Common Function Finset
open scoped ENNReal

variable {U R Z D : Type} {T : ℕ}

/-- Possible states whose responses before `k` are those of `z`. -/
def Shows (A : Fin T → Party U R Z) (k : ℕ) (z : Fin T → Z) (s : Fin T → U × R) : Prop :=
  Possible A s ∧ ∀ i : Fin T, (i : ℕ) < k → responses A s i = z i

/-- The best pass rate when the parties before `k` feed states that show `z`. -/
def best (A : Fin T → Party U R Z) (acc : (Fin T → U × R) → ℝ≥0∞) (k : ℕ) (z : Fin T → Z) : ℝ≥0∞ :=
  ⨆ s : {s // Shows A k z s}, passUnder (σk A k s.1) acc

/-- The mass on `V` of the weights of the parties from `k` on, with the earlier responses those of `z`. -/
def rest (w : Fin T → Z → ℝ≥0∞) (V : Set (Fin T → Z)) (k : ℕ) (z : Fin T → Z) : ℝ≥0∞ :=
  ∑' z' : Fin T → Z, if z' ∈ V ∧ ∀ i : Fin T, (i : ℕ) < k → z' i = z i then
    ∏ i : Fin T, (if (i : ℕ) < k then 1 else w i (z' i)) else 0

theorem rest_zero (w : Fin T → Z → ℝ≥0∞) (V : Set (Fin T → Z)) (z : Fin T → Z) : rest w V 0 z = ceilingOf w V := by
  unfold rest ceilingOf
  exact tsum_congr fun z => by simp

theorem rest_last (w : Fin T → Z → ℝ≥0∞) (V : Set (Fin T → Z)) (z : Fin T → Z) :
    rest w V T z = if z ∈ V then 1 else 0 := by
  unfold rest
  rw [tsum_eq_single z]
  · simp
  · intro z' hz
    rw [if_neg]
    rintro ⟨-, h⟩
    exact hz (funext fun i => h i i.2)

theorem rest_step (w : Fin T → Z → ℝ≥0∞) (V : Set (Fin T → Z)) (j : Fin T) (z : Fin T → Z) :
    ∑' t, w j t * rest w V (j + 1) (update z j t) = rest w V j z := by
  unfold rest
  simp only [← ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_comm]
  refine tsum_congr fun z' => ?_
  have hiff : ∀ t, (z' ∈ V ∧ ∀ i : Fin T, (i : ℕ) < j + 1 → z' i = update z j t i) ↔
      (z' ∈ V ∧ ∀ i : Fin T, (i : ℕ) < j → z' i = z i) ∧ z' j = t := by
    intro t
    constructor
    · rintro ⟨hV, h⟩
      refine ⟨⟨hV, fun i hi => ?_⟩, by simpa using h j (by omega)⟩
      have hne : i ≠ j := fun e => by rw [e] at hi; omega
      simpa [update_of_ne hne] using h i (by omega)
    · rintro ⟨⟨hV, h1⟩, h2⟩
      refine ⟨hV, fun i hi => ?_⟩
      by_cases hij : i = j
      · subst hij; simpa using h2
      · have : (i : ℕ) ≠ j := fun e => hij (Fin.ext e)
        simpa [update_of_ne hij] using h1 i (by omega)
  rw [tsum_eq_single (z' j)]
  · by_cases hc : z' ∈ V ∧ ∀ i : Fin T, (i : ℕ) < j → z' i = z i
    · rw [if_pos ((hiff _).2 ⟨hc, rfl⟩), if_pos hc,
        ← mul_prod_erase univ (fun i : Fin T => if (i : ℕ) < j + 1 then 1 else w i (z' i)) (mem_univ j),
        ← mul_prod_erase univ (fun i : Fin T => if (i : ℕ) < j then 1 else w i (z' i)) (mem_univ j),
        if_pos (by omega), if_neg (by omega), one_mul]
      congr 1
      refine prod_congr rfl fun i hi => ?_
      have : (i : ℕ) ≠ j := fun e => ne_of_mem_erase hi (Fin.ext e)
      by_cases hik : (i : ℕ) < j
      · rw [if_pos hik, if_pos (by omega)]
      · rw [if_neg hik, if_neg (by omega)]
    · rw [if_neg fun h => hc ((hiff _).1 h).1, if_neg hc, mul_zero]
  · intro t ht
    rw [if_neg fun h => ht ((hiff _).1 h).2.symm, mul_zero]

theorem best_le_one (A : Fin T → Party U R Z) {acc : (Fin T → U × R) → ℝ≥0∞} (h : ∀ x, acc x ≤ 1) (k : ℕ)
    (z : Fin T → Z) : best A acc k z ≤ 1 := iSup_le fun _ => passUnder_le_one _ h

theorem best_last (A : Fin T → Party U R Z) {acc : (Fin T → U × R) → ℝ≥0∞} (h : ∀ x, acc x ≤ 1)
    {V : Set (Fin T → Z)} (hl : Lands A acc V) (z : Fin T → Z) : best A acc T z ≤ if z ∈ V then 1 else 0 := by
  refine iSup_le fun s => ?_
  have h1 : σk A T s.1 = fun i => PMF.pure (s.1 i) := by funext i; simp [σk, i.2]
  have h2 : responses A s.1 = z := funext fun i => s.2.2 i i.2
  rw [h1, passUnder_pure]
  by_cases ha : acc s.1 = 0
  · rw [ha]; exact zero_le
  · rw [if_pos (h2 ▸ hl s.1 s.2.1 ha)]; exact h _

theorem best_zero (A : Fin T → Party U R Z) (acc : (Fin T → U × R) → ℝ≥0∞) (z : Fin T → Z) :
    passRate A acc ≤ best A acc 0 z := by
  obtain ⟨s, hs⟩ := possible_exists A
  refine le_trans (le_of_eq ?_) (le_iSup (fun s : {s // Shows A 0 z s} => passUnder (σk A 0 s.1) acc)
    ⟨s, hs, fun i hi => absurd hi (by omega)⟩)
  rw [σk_zero]; rfl

/-- One value of the data: a play that comes within the factor `a` of the best, or the honest play. -/
theorem pick_play (A : Fin T → Party U R Z) (acc : (Fin T → U × R) → ℝ≥0∞) (hacc : ∀ x, acc x ≤ 1) (j : Fin T)
    (E : ErrorMeasure U Z) (w : Z → ℝ≥0∞) (lam : ℝ≥0∞) (hw : Weighted (A j) E w lam) (z : Fin T → Z) (a : ℝ≥0∞)
    (ha : a < 1) : ∃ σ : Fin T → PMF (U × R), (∀ i, (σ i).support ⊆ (A i).state.support) ∧ σ j = (A j).state ∧
      passUnder σ acc ≤ passRate A acc + best A acc j z ∧
      a * best A acc j z ≤ ∑' t, w t * best A acc (j + 1) (update z j t) +
        lam * mean (each T σ) fun x => E.err ((A j).shown fun y => acc (update x j y)) := by
  by_cases h0 : best A acc j z = 0
  · exact ⟨fun i => (A i).state, fun _ => subset_rfl, rfl, le_self_add, by rw [h0, mul_zero]; exact zero_le⟩
  have ht : best A acc j z ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (best_le_one A hacc j z)
  have hlt : a * best A acc j z < best A acc j z := by
    conv_rhs => rw [← one_mul (best A acc j z)]
    exact ENNReal.mul_lt_mul_left h0 ht ha
  obtain ⟨s, hs⟩ := lt_iSup_iff.1 (hlt.trans_le (le_refl (best A acc j z)))
  refine ⟨σk A j s.1, σk_free A j s.1 s.2.1, σk_self A j s.1,
    le_add_left (le_iSup (fun s : {s // Shows A j z s} => passUnder (σk A j s.1) acc) s), hs.le.trans ?_⟩
  rw [step_eq A j j rfl]
  refine (hw _ (fun t => best A acc (j + 1) (update z j t)) fun y hy => ?_).trans ?_
  · refine le_iSup (fun s : {s // Shows A (j + 1) (update z j ((A j).resp y.1 y.2)) s} =>
      passUnder (σk A (j + 1) s.1) acc) ⟨update s.1 j y, possible_update A _ s.2.1 j y hy, fun i hi => ?_⟩
    by_cases hij : i = j
    · subst hij; simp [responses]
    · have : (i : ℕ) ≠ j := fun e => hij (Fin.ext e)
      simpa [responses, update_of_ne hij] using s.2.2 i (by omega)
  · exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (err_step A j s.1 acc E) zero_le)

/-- The best rate in the mean over the data. -/
def bestMean (g : Game D U R Z T) (k : ℕ) (z : Fin T → Z) : ℝ≥0∞ :=
  mean g.chal fun d => best (g.party d) (g.acc d) k z

theorem bestMean_step (g : Game D U R Z T) (E : D → Fin T → ErrorMeasure U Z) (ε : ℝ≥0∞) (hkf : g.KeyFreeWithin E ε)
    (j : Fin T) (w : Z → ℝ≥0∞) (lam : ℝ≥0∞) (hw : ∀ d, Weighted (g.party d j) (E d j) w lam) (z : Fin T → Z) :
    bestMean g j z ≤ ∑' t, w t * bestMean g (j + 1) (update z j t) + lam * ε * (g.pass + bestMean g j z) := by
  refine ENNReal.le_of_forall_lt_one_mul_le fun a ha => ?_
  choose σ hfree hj hpass hstep using fun d =>
    pick_play (g.party d) (g.acc d) (g.acc_le d) j (E d j) w lam (hw d) z a ha
  have h1 : g.passWith σ ≤ g.pass + bestMean g j z :=
    (mean_mono _ fun d _ => hpass d).trans (mean_add _ _ _).le
  have h2 := (hkf j σ (fun d i => hfree d i) hj).trans
    (mul_le_mul_of_nonneg_left (max_le le_self_add h1) zero_le)
  unfold bestMean at *
  rw [← mean_mul_left]
  refine (mean_mono _ fun d _ => hstep d).trans ?_
  rw [mean_add, mean_tsum, mean_mul_left, mul_assoc]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left h2 zero_le)

theorem one_sub_add_le (a b : ℝ≥0∞) : 1 - (a + b) ≤ (1 - a) * (1 - b) := by
  have h : (1 - a : ℝ≥0∞) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self
  rw [ENNReal.mul_sub (fun _ _ => h), mul_one, ← tsub_tsub]
  exact tsub_le_tsub_left (mul_le_of_le_one_left zero_le tsub_le_self) _

theorem errorAndCheck_holds : ErrorAndCheck := by
  intro D U R Z T g E w lam V ε hw hmass hland hkf
  let A : ℕ → ℝ≥0∞ := fun k => ∑ i : Fin T, if k ≤ (i : ℕ) then lam i * ε else 0
  have hA : ∀ j : Fin T, A j = lam j * ε + A (j + 1) := by
    intro j
    simp only [A]
    rw [← add_sum_erase univ _ (mem_univ j), if_pos le_rfl,
      ← add_sum_erase univ (fun i : Fin T => if (j : ℕ) + 1 ≤ (i : ℕ) then lam i * ε else 0) (mem_univ j),
      if_neg (by omega), zero_add]
    congr 1
    refine sum_congr rfl fun i hi => ?_
    have : (i : ℕ) ≠ j := fun e => ne_of_mem_erase hi (Fin.ext e)
    by_cases hik : (j : ℕ) ≤ i
    · rw [if_pos hik, if_pos (by omega)]
    · rw [if_neg hik, if_neg (by omega)]
  have hS : ∀ k z, bestMean g k z ≠ ⊤ := fun k z => ne_top_of_le_ne_top ENNReal.one_ne_top
    (mean_le_one _ fun d => best_le_one _ (g.acc_le d) k z)
  have claim : ∀ m k, k + m = T → ∀ z, bestMean g k z * (1 - A k) ≤
      mean g.chal (fun d => rest w (V d) k z) + g.pass * A k := by
    intro m
    induction m with
    | zero =>
      intro k hk z
      obtain rfl : k = T := by omega
      refine le_add_right ((mul_le_of_le_one_right zero_le tsub_le_self).trans (mean_mono _ fun d _ => ?_))
      rw [rest_last]
      exact best_last _ (g.acc_le d) (hland d) z
    | succ m ih =>
      intro k hk z
      obtain ⟨j, rfl⟩ : ∃ j : Fin T, (j : ℕ) = k := ⟨⟨k, by omega⟩, rfl⟩
      have h1 : bestMean g j z * (1 - lam j * ε) ≤
          ∑' t, w j t * bestMean g (j + 1) (update z j t) + g.pass * (lam j * ε) := by
        rw [ENNReal.mul_sub (fun _ _ => hS _ _), mul_one, tsub_le_iff_right]
        refine (bestMean_step g E ε hkf j (w j) (lam j) (fun d => hw d j) z).trans (le_of_eq ?_)
        ring
      have h2 : (∑' t, w j t * bestMean g (j + 1) (update z j t)) * (1 - A (j + 1)) ≤
          mean g.chal (fun d => rest w (V d) j z) + g.pass * A (j + 1) := by
        rw [← ENNReal.tsum_mul_right]
        refine (ENNReal.tsum_le_tsum fun t => ?_ : _ ≤ ∑' t, (w j t *
          mean g.chal (fun d => rest w (V d) (j + 1) (update z j t)) + w j t * (g.pass * A (j + 1)))).trans ?_
        · rw [mul_assoc, ← mul_add]
          exact mul_le_mul_of_nonneg_left (ih (j + 1) (by omega) _) zero_le
        · rw [ENNReal.tsum_add, ← mean_tsum, ENNReal.tsum_mul_right]
          simp only [rest_step]
          exact add_le_add le_rfl (mul_le_of_le_one_left zero_le (hmass j))
      rw [hA j]
      calc _ ≤ bestMean g j z * (1 - lam j * ε) * (1 - A (j + 1)) := by
            rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (one_sub_add_le _ _) zero_le
        _ ≤ (∑' t, w j t * bestMean g (j + 1) (update z j t) + g.pass * (lam j * ε)) * (1 - A (j + 1)) :=
            mul_le_mul_of_nonneg_right h1 zero_le
        _ ≤ mean g.chal (fun d => rest w (V d) j z) + g.pass * A (j + 1) + g.pass * (lam j * ε) := by
            rw [add_mul]
            exact add_le_add h2 (mul_le_of_le_one_right zero_le tsub_le_self)
        _ = _ := by ring
  obtain ⟨d₀, -⟩ := g.chal.support_nonempty
  obtain ⟨s₀, -⟩ := possible_exists (g.party d₀)
  have h := claim T 0 (by omega) (responses (g.party d₀) s₀)
  have hp : g.pass ≤ bestMean g 0 (responses (g.party d₀) s₀) := mean_mono _ fun d _ => best_zero _ _ _
  have hpt : g.pass ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (pass_le_one g _)
  have hA0 : 2 * ε * ∑ j, lam j = A 0 + A 0 := by
    simp only [A, zero_le, if_true, ← sum_mul]; ring
  simp only [rest_zero] at h
  rw [hA0, ← tsub_tsub, ENNReal.mul_sub (fun _ _ => hpt), tsub_le_iff_right]
  exact (mul_le_mul_of_nonneg_right hp zero_le).trans h

end LowerBounds.Reject.Check
