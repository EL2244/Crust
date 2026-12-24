import Common.Regularity.Proof.NumSpan
/-! # Windows cut by thresholds

Let a mark on a window of consecutive values read only which of a few thresholds each value has passed. Then the
window falls into at most one more interval than there are thresholds, and the character sums of the marked pieces add up
to at most the sum over these intervals. Each interval's sum is a geometric sum, whose size times the sine of the angle
of the frequency is the sine of the angle times its length. -/
noncomputable section
namespace Nunatak.Band.Dealer
open Classical Finset Common Common.Regularity Common.Regularity.Num
open scoped BigOperators

/-- A property of indices that stays true once it holds. -/
def Rising (P : ℕ → Prop) : Prop := ∀ j j', j ≤ j' → P j → P j'

section Passed
variable {K : ℕ} (Q : Fin K → ℕ → Prop)

/-- The number of thresholds that the index `j` has passed. -/
def passed (j : ℕ) : ℕ := #{i | Q i j}

theorem passed_mono (hQ : ∀ i, Rising (Q i)) : Monotone (passed Q) := fun j j' h =>
  card_le_card fun i hi => by
    simp only [mem_filter, mem_univ, true_and] at hi ⊢
    exact hQ i j j' h hi

theorem passed_le (j : ℕ) : passed Q j ≤ K := (card_le_univ _).trans_eq (Fintype.card_fin K)

/-- Two indices that have passed as many thresholds have passed the same ones. -/
theorem same_of_passed (hQ : ∀ i, Rising (Q i)) {j j' : ℕ} (h : passed Q j = passed Q j') (i : Fin K) :
    Q i j ↔ Q i j' := by
  wlog hjj : j ≤ j' generalizing j j'
  · exact (this h.symm (le_of_not_ge hjj)).symm
  have sub : univ.filter (fun i => Q i j) ⊆ univ.filter (fun i => Q i j') := fun i hi => by
    simp only [mem_filter, mem_univ, true_and] at hi ⊢
    exact hQ i j j' hjj hi
  have eq := eq_of_subset_of_card_le sub (le_of_eq h.symm)
  have m : i ∈ univ.filter (fun i => Q i j) ↔ i ∈ univ.filter (fun i => Q i j') := by rw [eq]
  simpa only [mem_filter, mem_univ, true_and] using m

end Passed

/-- The indices below `n` with a property that holds below each index that has it are an initial segment. -/
theorem filter_range_down {n : ℕ} {P : ℕ → Prop} [DecidablePred P] (hP : ∀ j j', j ≤ j' → P j' → P j) :
    (range n).filter P = range #((range n).filter P) := by
  ext j
  simp only [mem_filter, mem_range]
  constructor
  · rintro ⟨hj, hp⟩
    have sub : range (j + 1) ⊆ (range n).filter P := fun i hi => by
      simp only [mem_range] at hi
      exact mem_filter.2 ⟨mem_range.2 (by omega), hP i j (by omega) hp⟩
    have := card_le_card sub
    rw [card_range] at this
    omega
  · intro hj
    have hjn : j < n := lt_of_lt_of_le hj ((card_filter_le _ _).trans_eq (card_range n))
    refine ⟨hjn, by_contra fun hnp => ?_⟩
    have sub : (range n).filter P ⊆ range j := fun i hi => by
      obtain ⟨-, hi2⟩ := mem_filter.1 hi
      exact mem_range.2 (by by_contra h; exact hnp (hP j i (by omega) hi2))
    have := card_le_card sub
    rw [card_range] at this
    omega

section Levels
variable {K : ℕ} (Q : Fin K → ℕ → Prop) (n : ℕ)

/-- The number of indices below `n` that have passed fewer than `c` thresholds. -/
def below (c : ℕ) : ℕ := #((range n).filter (passed Q · < c))

theorem filter_lt (hQ : ∀ i, Rising (Q i)) (c : ℕ) : (range n).filter (passed Q · < c) = range (below Q n c) := by
  rw [below]
  exact filter_range_down fun _ _ h h' => lt_of_le_of_lt (passed_mono Q hQ h) h'

theorem below_mono {c c' : ℕ} (h : c ≤ c') : below Q n c ≤ below Q n c' :=
  card_le_card fun j hj => by
    simp only [mem_filter] at hj ⊢
    exact ⟨hj.1, lt_of_lt_of_le hj.2 h⟩

theorem below_le (c : ℕ) : below Q n c ≤ n := (card_filter_le _ _).trans_eq (card_range n)

theorem below_top : below Q n (K + 1) = n := by
  rw [below, filter_true_of_mem fun j _ => Nat.lt_succ_of_le (passed_le Q j), card_range]

theorem below_zero : below Q n 0 = 0 := by simp [below]

/-- The indices below `n` that have passed exactly `c` thresholds form an interval. -/
theorem level_eq (hQ : ∀ i, Rising (Q i)) (c : ℕ) :
    (range n).filter (passed Q · = c) = Ico (below Q n c) (below Q n (c + 1)) := by
  ext j
  have h1 := congrArg (j ∈ ·) (filter_lt Q n hQ c)
  have h2 := congrArg (j ∈ ·) (filter_lt Q n hQ (c + 1))
  simp only [mem_filter, mem_range, eq_iff_iff] at h1 h2
  simp only [mem_filter, mem_range, mem_Ico]
  constructor
  · rintro ⟨hj, rfl⟩
    exact ⟨le_of_not_gt fun h => absurd (h1.2 h).2 (lt_irrefl _), (h2.1 ⟨hj, Nat.lt_succ_self _⟩)⟩
  · rintro ⟨a, b⟩
    obtain ⟨hj, hc⟩ := h2.2 b
    refine ⟨hj, le_antisymm (Nat.lt_succ_iff.1 hc) (le_of_not_gt fun h => ?_)⟩
    have := h1.1 ⟨hj, h⟩
    exact absurd a (not_le.2 (mem_range.1 (by simpa using this)))

/-- The lengths of the levels add up to `n`. -/
theorem sum_lengths : ∑ c ∈ range (K + 1), (below Q n (c + 1) - below Q n c) = n := by
  have h := sum_range_tsub (f := fun c => below Q n c) (fun c c' h => below_mono Q n h) (K + 1)
  rw [h, below_top, below_zero, Nat.sub_zero]

end Levels

section Marks
variable {β : Type} [Fintype β] (a : ℤ) {n : ℕ} (mark : Fq → β)

omit [Fintype β] in
/-- The character sum of the values of a window with a mark, as a sum over their indices. -/
theorem hat_marked (hn : n ≤ q) (b : β) (x : Fq) :
    hat {s ∈ span a n | mark s = b} x =
      ∑ j ∈ (range n).filter (fun j : ℕ => mark ((a + (j : ℤ) : ℤ) : Fq) = b),
        (ZMod.stdAddChar (x * ((a + (j : ℤ) : ℤ) : Fq)) : ℂ) := by
  rw [hat, span, filter_image, sum_image fun i hi j hj h => span_injOn a hn (mem_of_mem_filter i hi)
    (mem_of_mem_filter j hj) h]

/-- The character sum of an interval of indices is that of a window. -/
theorem hat_Ico {u v : ℕ} (_h : u ≤ v) (hv : v - u ≤ q) (x : Fq) :
    ∑ j ∈ Ico u v, (ZMod.stdAddChar (x * ((a + (j : ℤ) : ℤ) : Fq)) : ℂ) = hat (span (a + u) (v - u)) x := by
  rw [sum_Ico_eq_sum_range, hat, span, sum_image (span_injOn (a + u) hv)]
  refine sum_congr rfl fun j _ => ?_
  push_cast
  ring_nf

/-- If a mark is fixed on each part of a set of indices, the character sums of the marked subsets add up to at most the
sum over the parts. -/
theorem sum_parts_le {ι : Type} [DecidableEq ι] (L : Finset ℕ) (cls : ℕ → ι) (C : Finset ι) (hC : ∀ j ∈ L, cls j ∈ C)
    (mk : ℕ → β) (F : ℕ → ℂ) (hmk : ∀ j ∈ L, ∀ j' ∈ L, cls j = cls j' → mk j = mk j') :
    ∑ b, ‖∑ j ∈ L.filter (mk · = b), F j‖ ≤ ∑ c ∈ C, ‖∑ j ∈ L.filter (cls · = c), F j‖ := by
  have split (b : β) : ∑ j ∈ L.filter (mk · = b), F j =
      ∑ c ∈ C, ∑ j ∈ (L.filter (cls · = c)).filter (mk · = b), F j := by
    rw [← sum_fiberwise_of_maps_to (s := L.filter (mk · = b)) (t := C) (g := cls)
      fun j hj => hC j (mem_of_mem_filter j hj)]
    refine sum_congr rfl fun c _ => sum_congr ?_ fun _ _ => rfl
    ext j
    simp only [mem_filter]
    tauto
  have one (c : ι) : ∑ b, ‖∑ j ∈ (L.filter (cls · = c)).filter (mk · = b), F j‖ =
      ‖∑ j ∈ L.filter (cls · = c), F j‖ := by
    rcases (L.filter (cls · = c)).eq_empty_or_nonempty with he | ⟨j0, hj0⟩
    · simp [he]
    have e (b : β) : (L.filter (cls · = c)).filter (mk · = b) =
        if b = mk j0 then L.filter (cls · = c) else ∅ := by
      split_ifs with hb
      · refine filter_true_of_mem fun j hj => ?_
        rw [hb]
        obtain ⟨h1, h2⟩ := mem_filter.1 hj
        obtain ⟨h3, h4⟩ := mem_filter.1 hj0
        exact hmk j h1 j0 h3 (h2.trans h4.symm)
      · refine filter_false_of_mem fun j hj h => hb ?_
        rw [← h]
        obtain ⟨h1, h2⟩ := mem_filter.1 hj
        obtain ⟨h3, h4⟩ := mem_filter.1 hj0
        exact hmk j h1 j0 h3 (h2.trans h4.symm)
    simp only [e, apply_ite (fun S => ‖∑ j ∈ S, F j‖), sum_empty, norm_zero]
    rw [sum_ite_eq' univ (mk j0), if_pos (mem_univ _)]
  calc ∑ b, ‖∑ j ∈ L.filter (mk · = b), F j‖
      ≤ ∑ b, ∑ c ∈ C, ‖∑ j ∈ (L.filter (cls · = c)).filter (mk · = b), F j‖ :=
        sum_le_sum fun b _ => by rw [split]; exact norm_sum_le _ _
    _ = ∑ c ∈ C, ‖∑ j ∈ L.filter (cls · = c), F j‖ := by rw [sum_comm]; exact sum_congr rfl fun c _ => one c

variable {K : ℕ} (Q : Fin K → ℕ → Prop)

/-- **The marked pieces of a window against its levels.** If the mark of each value reads only which thresholds its
index has passed, the character sums of the marked pieces add up to at most those of the levels. -/
theorem sum_marks_le (hn : n ≤ q) (hQ : ∀ i, Rising (Q i))
    (hm : ∀ j j', j < n → j' < n → (∀ i, Q i j ↔ Q i j') → mark ((a + j : ℤ) : Fq) = mark ((a + j' : ℤ) : Fq))
    (x : Fq) : ∑ b, ‖hat {s ∈ span a n | mark s = b} x‖ ≤
      ∑ c ∈ range (K + 1), ‖hat (span (a + below Q n c) (below Q n (c + 1) - below Q n c)) x‖ := by
  have e1 (b : β) := hat_marked a mark hn b x
  simp only [e1]
  have key := sum_parts_le (β := β) (range n) (passed Q) (range (K + 1))
    (fun j _ => mem_range.2 (Nat.lt_succ_of_le (passed_le Q j))) (fun j : ℕ => mark ((a + (j : ℤ) : ℤ) : Fq))
    (fun j : ℕ => (ZMod.stdAddChar (x * ((a + (j : ℤ) : ℤ) : Fq)) : ℂ)) fun j hj j' hj' h =>
      hm j j' (mem_range.1 hj) (mem_range.1 hj') (same_of_passed Q hQ h)
  refine key.trans_eq (sum_congr rfl fun c _ => ?_)
  have e2 := level_eq Q n hQ c
  have e3 := hat_Ico a (below_mono Q n (Nat.le_succ c)) ((Nat.sub_le _ _).trans ((below_le Q n (c + 1)).trans hn)) x
  rw [e2, e3]

/-- The character sums of the marked pieces add up to at most the size of the window. -/
theorem sum_marks_le_card (hn : n ≤ q) (x : Fq) : ∑ b, ‖hat {s ∈ span a n | mark s = b} x‖ ≤ n := by
  refine (sum_le_sum fun b _ => norm_hat_le_card _ x).trans ?_
  rw [← Nat.cast_sum, ← card_eq_sum_card_fiberwise (f := mark) (t := univ) fun _ _ => mem_univ _, card_span a hn]

/-- With the sine of the angle of the frequency: at most one for each level. -/
theorem sum_marks_sin_le (hn : n ≤ q) (hQ : ∀ i, Rising (Q i))
    (hm : ∀ j j', j < n → j' < n → (∀ i, Q i j ↔ Q i j') → mark ((a + j : ℤ) : Fq) = mark ((a + j' : ℤ) : Fq))
    (x : Fq) : (∑ b, ‖hat {s ∈ span a n | mark s = b} x‖) * Real.sin (ang x.valMinAbs.natAbs) ≤ K + 1 := by
  have s0 : 0 ≤ Real.sin (ang x.valMinAbs.natAbs) := le_trans (by positivity) (sin_ang_ge (size_le x))
  refine (mul_le_mul_of_nonneg_right (sum_marks_le a mark Q hn hQ hm x) s0).trans ?_
  rw [sum_mul]
  refine (sum_le_sum fun c _ => norm_hat_span_mul_le _
    ((Nat.sub_le _ _).trans ((below_le Q n (c + 1)).trans hn)) x).trans ?_
  rw [sum_const, card_range, nsmul_eq_mul, mul_one]
  push_cast
  exact le_rfl

/-- Sines of lengths with one long length: the long one against a shorter length, and the others by their angles. -/
theorem sines_le {ι : Type} (C : Finset ι) (L : ι → ℕ) {θ : ℝ} (θ0 : 0 ≤ θ) {c0 : ι} (hc0 : c0 ∈ C) {ℓ n : ℕ}
    (hl : ℓ ≤ L c0) (hs : ∑ c ∈ C, L c = n) :
    ∑ c ∈ C, |Real.sin (θ * L c)| ≤ |Real.sin (θ * ℓ)| + θ * (n - ℓ) := by
  rw [← add_sum_erase _ _ hc0] at hs ⊢
  have hs' : (L c0 : ℝ) + ∑ c ∈ C.erase c0, (L c : ℝ) = n := by exact_mod_cast hs
  have rest : ∑ c ∈ C.erase c0, |Real.sin (θ * L c)| ≤ θ * ∑ c ∈ C.erase c0, (L c : ℝ) := by
    rw [mul_sum]
    exact sum_le_sum fun c _ => (Real.abs_sin_le_abs (x := θ * L c)).trans_eq (abs_of_nonneg (by positivity))
  have long : |Real.sin (θ * L c0)| ≤ |Real.sin (θ * ℓ)| + θ * (L c0 - ℓ) := by
    have h1 := Real.abs_sin_sub_sin_le (θ * L c0) (θ * ℓ)
    have h2 : |θ * L c0 - θ * ℓ| = θ * (L c0 - ℓ) := by
      rw [← mul_sub, abs_of_nonneg (mul_nonneg θ0 (sub_nonneg.2 (by exact_mod_cast hl)))]
    have h3 := abs_sub_abs_le_abs_sub (Real.sin (θ * L c0)) (Real.sin (θ * ℓ))
    linarith
  have e : θ * ∑ c ∈ C.erase c0, (L c : ℝ) = θ * (n - L c0) := by rw [← hs']; ring
  linarith

/-- **One long level.** If a set of at least `ℓ` indices has passed the same thresholds, the sums are at most those of
a window of `ℓ` values and of `n - ℓ` single values. -/
theorem sum_marks_sin_long (hn : n ≤ q) (hQ : ∀ i, Rising (Q i))
    (hm : ∀ j j', j < n → j' < n → (∀ i, Q i j ↔ Q i j') → mark ((a + j : ℤ) : Fq) = mark ((a + j' : ℤ) : Fq))
    (B : Finset ℕ) (hB : B ⊆ range n) (hBQ : ∀ j ∈ B, ∀ j' ∈ B, ∀ i, Q i j ↔ Q i j') {ℓ : ℕ} (hℓ : ℓ ≤ #B)
    (x : Fq) : (∑ b, ‖hat {s ∈ span a n | mark s = b} x‖) * Real.sin (ang x.valMinAbs.natAbs) ≤
      |Real.sin (ang x.valMinAbs.natAbs * ℓ)| + ang x.valMinAbs.natAbs * (n - ℓ) := by
  have θ0 : 0 ≤ ang x.valMinAbs.natAbs := ang_nonneg _
  have s0 : 0 ≤ Real.sin (ang x.valMinAbs.natAbs) := le_trans (by positivity) (sin_ang_ge (size_le x))
  have lq (c : ℕ) : below Q n (c + 1) - below Q n c ≤ q :=
    (Nat.sub_le _ _).trans ((below_le Q n (c + 1)).trans hn)
  refine (mul_le_mul_of_nonneg_right (sum_marks_le a mark Q hn hQ hm x) s0).trans ?_
  rw [sum_mul, sum_congr rfl fun c _ => norm_hat_span _ (lq c) x]
  obtain ⟨c0, hc0, hl⟩ : ∃ c0 ∈ range (K + 1), ℓ ≤ below Q n (c0 + 1) - below Q n c0 := by
    rcases B.eq_empty_or_nonempty with hBe | ⟨j0, hj0⟩
    · rw [hBe, card_empty] at hℓ
      exact ⟨0, mem_range.2 (Nat.succ_pos K), by omega⟩
    refine ⟨passed Q j0, mem_range.2 (Nat.lt_succ_of_le (passed_le Q j0)), ?_⟩
    have sub : B ⊆ Ico (below Q n (passed Q j0)) (below Q n (passed Q j0 + 1)) := by
      rw [← level_eq Q n hQ (passed Q j0)]
      intro j hj
      refine mem_filter.2 ⟨hB hj, ?_⟩
      exact congrArg card (Finset.filter_congr fun i _ => hBQ j hj j0 hj0 i)
    have := card_le_card sub
    rw [Nat.card_Ico] at this
    omega
  exact sines_le (range (K + 1)) (fun c => below Q n (c + 1) - below Q n c) θ0 hc0 hl (sum_lengths Q n)

end Marks
end Nunatak.Band.Dealer
