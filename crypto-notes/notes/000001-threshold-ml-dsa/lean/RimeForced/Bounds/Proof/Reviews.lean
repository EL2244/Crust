import RimeForced.Bounds.Proof.Flags
/-! # Refusals that are not reviewed: the proofs -/
noncomputable section
namespace RimeForced.Bounds
open Classical Finset Common Function
open scoped ENNReal

variable {T K : ℕ} {p : ℝ≥0∞} {α β : Type}

/-! ## The path of a judge while all proofs hold -/

/-- The chance that the judge touches attempt `j` if all proofs hold. -/
def visits (j : Fin K) : Judge K T α → ℝ≥0∞
  | .ret _ => 0
  | .draw p k => mean p fun b => visits j (k b)
  | .ask x k => if x.1 = j then 1 else visits j (k true)

theorem visits_le_one (j : Fin K) (J : Judge K T α) : visits j J ≤ 1 := by
  induction J with
  | ret a => simp [visits]
  | draw p k ih => exact mean_le_one _ ih
  | ask x k ih => rw [visits]; split <;> simp [ih]

theorem caught_le (s : Fin K → Attempt T) (J : Judge K T α) :
    caught s J ≤ ∑ j, visits j J * ind (∃ l, (s j).Lies l) := by
  induction J with
  | ret a => simp [caught]
  | draw p k ih =>
    simp only [caught, visits, ← mean_mul_const, ← mean_sum]
    exact mean_mono _ fun b _ => ih b
  | ask x k ih =>
    rw [caught]
    split
    next h =>
      refine le_trans ?_ (single_le_sum (fun _ _ => zero_le) (mem_univ x.1))
      simp [visits, ind_pos (⟨_, h⟩ : ∃ l, (s x.1).Lies l)]
    next =>
      refine (ih true).trans (sum_le_sum fun j _ => mul_le_mul_left ?_ _)
      rw [visits]; split <;> simp [visits_le_one]

theorem sum_visits_add {n : ℕ} {J : Judge K T α} {s : Finset (Fin K)} (h : Within n J s) :
    ∑ j ∈ univ \ s, visits j J + #s ≤ n := by
  induction J generalizing s with
  | ret a => simpa [visits, Within] using h
  | draw p k ih =>
    simp only [visits, ← mean_sum, ← mean_add_const]
    exact mean_le _ fun b _ => ih b (h b)
  | ask x k ih =>
    refine le_trans (le_of_eq ?_) (ih true (h true))
    by_cases m : x.1 ∈ s
    · rw [insert_eq_of_mem m]
      exact congrArg (· + _) (sum_congr rfl fun j hj => if_neg fun e : x.1 = j => (mem_sdiff.1 hj).2 (e ▸ m))
    · rw [card_insert_of_notMem m, sdiff_insert, ← add_sum_erase _ _ (mem_sdiff.2 ⟨mem_univ _, m⟩),
        sum_congr rfl fun j hj => show visits j (.ask x k) = visits j (k true) from if_neg (ne_of_mem_erase hj).symm]
      simp only [visits, if_true]
      push_cast
      ring

theorem sum_visits {n : ℕ} {J : Judge K T α} (h : Within n J ∅) : ∑ j, visits j J ≤ n := by
  simpa using sum_visits_add h

theorem mean_each_at (P : PMF β) (j : Fin K) (F : (Fin K → β) → ℝ≥0∞) :
    mean (each K fun _ => P) F = mean (each K fun _ => P) fun s => mean P fun a => F (update s j a) := by
  rw [mean_each_update _ j, mean_comm]

theorem sent_update (s : Fin K → Attempt T) (j : Fin K) (a : Attempt T) :
    (fun i => (update s j a i).sent) = update (fun i => (s i).sent) j a.sent :=
  funext fun i => apply_update (fun _ => Attempt.sent) s j a i

theorem lies_of_pass {w : Flags T} : (∃ l, Attempt.Lies ⟨flagsOf ∅, w⟩ l) ↔ (refusers w).Nonempty := by
  simp [Attempt.Lies, flagsOf, Finset.Nonempty]

theorem not_lies (v : Flags T) : ¬ ∃ l, Attempt.Lies ⟨v, v⟩ l := fun ⟨l, a, b⟩ => by simp_all

/-! ## Part (a) -/

theorem known_ne_zero (h0 : 0 < p) (h1 : p < 1) {C : Finset (Fin T)} (hC : C.Nonempty) :
    (flags T p).toOuterMeasure {v | (refusers v).Nonempty ∧ refusers v ⊆ C} ≠ 0 :=
  flags_event_ne_zero h0 h1 (flagsOf C) (by simpa using hC)

/-- Whatever shows, an attempt on which all honest members flag is blocked with the chance `p^f`. -/
theorem known_attempt (h0 : 0 < p) (h1 : p < 1) {C : Finset (Fin T)} (hC : C.Nonempty) (g : Flags T → ℝ≥0∞) :
    mean (attempt p (lieKnown p C)) (fun a => g a.sent * ind (∃ l, a.Lies l)) =
      p ^ #C * mean (attempt p (lieKnown p C)) fun a => g a.sent * ind (refusers a.sent ⊆ C) := by
  have z := known_ne_zero h0 h1 hC
  have e1 : mean (lieKnown p C) (fun w => g w * ind (∃ l, Attempt.Lies ⟨flagsOf ∅, w⟩ l)) = mean (lieKnown p C) g :=
    mean_congr _ fun w hw => by rw [ind_pos (lies_of_pass.2 (given_passes z hw).1), mul_one]
  have e2 : mean (lieKnown p C) (fun w => g w * ind (refusers w ⊆ C)) = mean (lieKnown p C) g :=
    mean_congr _ fun w hw => by rw [ind_pos (given_passes z hw).2, mul_one]
  have e3 : mean (flags T p) (fun v => ind (refusers v).Nonempty * (g v * ind (refusers v ⊆ C))) =
      (flags T p).toOuterMeasure {v | (refusers v).Nonempty ∧ refusers v ⊆ C} * mean (lieKnown p C) g := by
    rw [lieKnown, mul_mean_given]
    refine mean_congr _ fun v _ => ?_
    by_cases a : (refusers v).Nonempty <;> by_cases b : refusers v ⊆ C <;> simp [ind, a, b]
  have e4 : p ^ T + (flags T p).toOuterMeasure {v | (refusers v).Nonempty ∧ refusers v ⊆ C} = p ^ (T - #C) := by
    have a := flags_outside (T := T) h1.le ∅
    rw [card_empty, tsub_zero] at a
    rw [← flags_outside h1.le C, ← a, ← mean_ind, ← mean_ind, ← mean_ind, ← mean_add]
    refine mean_congr _ fun v _ => ?_
    by_cases a : refusers v = ∅ <;> simp [ind, a, nonempty_iff_ne_empty]
  rw [mean_attempt h1.le, mean_attempt h1.le, e1, e2, e3, ← add_mul, e4, ← mul_assoc, ← pow_add,
    Nat.add_sub_cancel' ((card_le_univ C).trans (by simp))]
  simp [ind_neg (not_lies _)]

theorem known_place (h0 : 0 < p) (h1 : p < 1) {C : Finset (Fin T)} (hC : C.Nonempty) (j : Fin K)
    (V : (Fin K → Flags T) → ℝ≥0∞) :
    mean (each K fun _ => attempt p (lieKnown p C)) (fun s => V (fun i => (s i).sent) * ind (∃ l, (s j).Lies l)) =
      p ^ #C * mean (each K fun _ => attempt p (lieKnown p C)) fun s =>
        V (fun i => (s i).sent) * ind (refusers (s j).sent ⊆ C) := by
  rw [mean_each_at _ j, mean_each_at _ j fun s => V _ * ind (refusers _ ⊆ C), ← mean_mul]
  simp only [sent_update, update_self]
  exact mean_congr _ fun s _ => known_attempt h0 h1 hC fun w => V (update _ j w)

theorem known_outside (h0 : 0 < p) (h1 : p < 1) {C : Finset (Fin T)} (hC : C.Nonempty) :
    mean (attempt p (lieKnown p C)) (fun a => ind (refusers a.sent ⊆ C)) = p ^ (T - #C) := by
  rw [← flags_outside h1.le, ← mean_ind, ← mean_attempt_truth (lieKnown p C)]
  refine mean_congr _ fun a ha => ind_congr ?_
  by_cases h : a.Pass
  · exact iff_of_true (given_passes (known_ne_zero h0 h1 hC) ((mem_attempt ha).1 h)).2 (by rw [h]; simp)
  · rw [(mem_attempt ha).2 h]

theorem caught_le_lie (s : Fin K → Attempt T) (J : Judge K T α) : caught s J ≤ ind (∃ j l, (s j).Lies l) := by
  induction J with
  | ret a => simp [caught]
  | draw p k ih => exact mean_le _ fun b _ => ih b
  | ask x k ih =>
    rw [caught]
    split
    next h => exact (ind_pos ⟨_, _, h⟩).ge
    next => exact ih true

/-- The chance of a pass caps the chance of a name, for each lie and each judge. -/
theorem cap (h1 : p < 1) (lie : PMF (Flags T)) (judge : (Fin K → Flags T) → Judge K T α) :
    mean (each K fun _ => attempt p lie) (named judge) ≤ 1 - (1 - p ^ T) ^ K := by
  have a : mean (attempt p lie) (fun a => ind (¬ a.Pass)) = 1 - p ^ T := by
    have e := flags_outside (T := T) h1.le ∅
    rw [card_empty, tsub_zero, ← mean_ind, ← mean_attempt_truth lie] at e
    simp only [subset_empty] at e
    rw [← mean_ind_add_not (attempt p lie) Attempt.Pass, show mean _ (fun a => ind (Attempt.Pass a)) = _ from e,
      ENNReal.add_sub_cancel_left (ENNReal.pow_ne_top h1.ne_top)]
  have b := mean_ind_add_not (each K fun _ => attempt p lie) fun s => ∀ j, ¬ (s j).Pass
  rw [mean_congr _ fun s _ => ind_forall _, mean_each_prod _ fun _ a => ind (¬ Attempt.Pass a), a, prod_const, card_univ,
    Fintype.card_fin] at b
  rw [← ENNReal.eq_sub_of_add_eq (ENNReal.pow_ne_top (by simp)) ((add_comm _ _).trans b)]
  refine mean_mono _ fun s hs => (caught_le_lie s _).trans (ind_mono fun ⟨j, l, x, y⟩ h => ?_)
  rw [(mem_attempt (mem_each hs j)).2 (h j), y] at x
  cases x

theorem knownCheaters : KnownCheaters := by
  intro T K n f p h0 h1 hf C hC
  have ne : C.Nonempty := card_pos.1 (by omega)
  refine ⟨fun a ha => ?_, fun α judge hj => ?_⟩
  · rw [Attempt.Blocked]
    split
    next h => exact given_passes (known_ne_zero h0 h1 ne) ((mem_attempt ha).1 h)
    next h => exact (mem_attempt ha).2 h
  intro session
  have fine : mean session (named judge) ≤ mean session (fun s => (min n #{j | refusers (s j).sent ⊆ C} : ℕ)) * p ^ f := by
    refine (mean_mono _ fun s _ => caught_le s _).trans ?_
    rw [mean_sum, sum_congr rfl fun j _ => known_place h0 h1 ne j fun v => visits j (judge v), ← mul_sum, ← mean_sum, hC,
      mul_comm]
    refine mul_le_mul_left (mean_mono _ fun s _ => ?_) _
    rw [Nat.mono_cast.map_min, le_min_iff]
    refine ⟨le_trans (sum_le_sum fun j _ => mul_le_of_le_one_right' (ind_le_one _)) (sum_visits (hj fun i => (s i).sent)), ?_⟩
    rw [card_filter, Nat.cast_sum]
    refine sum_le_sum fun j _ => (mul_le_of_le_one_left' (visits_le_one _ _)).trans ?_
    by_cases h : refusers (s j).sent ⊆ C <;> simp [ind, h]
  exact ⟨fine.trans (mul_le_mul_left (mean_le _ fun s _ => by exact_mod_cast min_le_left _ _) _), fine, cap h1 _ _⟩

/-! ## Part (c) -/

theorem caught_asks (s : Fin K → Attempt T) : ∀ xs : List (Fin K × Fin T),
    caught s (asks xs) = ind (∃ x ∈ xs, (s x.1).Lies x.2)
  | [] => by simp [asks, caught]
  | x :: xs => by
    rw [asks, caught, caught_asks s xs]
    split
    next h => exact (ind_pos ⟨x, by simp, h⟩).symm
    next h => exact ind_congr (by simp [h])

theorem oneRefuserEach : OneRefuserEach := by
  intro T K f C hC s hs
  have lies (j l) (h : (s j).Lies l) : l ∈ C := by
    by_contra c
    have := hs j l c
    rw [h.1, h.2] at this
    cases this
  refine ⟨lies, fun xs hx ⟨j, pass, ne⟩ => ?_⟩
  have all (l) (h : l ∈ refusers (s j).sent) : (s j).Lies l :=
    ⟨mem_refusers.1 h, by
      have : l ∉ refusers (s j).truth := by rw [pass]; simp
      simpa using this⟩
  obtain ⟨l, hl, m⟩ := hx j (mem_Icc.2 ⟨card_pos.2 ne, (card_le_card fun l h => lies j l (all l h)).trans hC⟩)
  rw [caught_asks, ind_pos ⟨_, m, all l hl⟩]

end RimeForced.Bounds
