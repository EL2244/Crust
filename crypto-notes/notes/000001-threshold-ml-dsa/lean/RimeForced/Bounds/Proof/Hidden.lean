import RimeForced.Bounds.Proof.Reviews
/-! # Refusals that are not reviewed: hidden cheaters, and the figures -/
noncomputable section
namespace RimeForced.Bounds
open Classical Finset Common Function
open scoped ENNReal

variable {T K f : ℕ} {p : ℝ≥0∞} {α : Type}

/-- Attempt `j` is the only pass. -/
def Only (j : Fin K) (s : Fin K → Attempt T) : Prop := (s j).Pass ∧ ∀ i ≠ j, ¬ (s i).Pass

theorem ind_unique (s : Fin K → Attempt T) : ind (∃! j, (s j).Pass) = ∑ j, ind (Only j s) := by
  by_cases h : ∃! j, (s j).Pass
  · obtain ⟨j, hj, u⟩ := id h
    rw [ind_pos h, sum_eq_single j (fun i _ hi => ind_neg fun o => hi (u i o.1)) (by simp),
      ind_pos ⟨hj, fun i hi e => hi (u i e)⟩]
  · rw [ind_neg h, sum_eq_zero fun j _ => ind_neg fun o => h ⟨j, o.1, fun i e => by_contra fun c => o.2 i c e⟩]

/-- The mean of `V` over honest attempts with refusers at all places but `j`, where the flags are `w`. -/
def around (p : ℝ≥0∞) (j : Fin K) (V : (Fin K → Flags T) → ℝ≥0∞) (w : Flags T) : ℝ≥0∞ :=
  mean (each K fun _ => flags T p) fun t => ind (∀ i ≠ j, (refusers (t i)).Nonempty) * V (update t j w)

theorem only_eq (hp : p ≤ 1) (lie : PMF (Flags T)) (j : Fin K) (V : (Fin K → Flags T) → ℝ≥0∞) :
    mean (each K fun _ => attempt p lie) (fun s => ind (Only j s) * V fun i => (s i).sent) =
      p ^ T * mean lie (around p j V) := by
  have inner (a : Attempt T) : mean (each K fun _ => attempt p lie)
      (fun s => ind (Only j (update s j a)) * V fun i => (update s j a i).sent) = ind a.Pass * around p j V a.sent := by
    rw [around, ← mean_each_truth lie, ← mean_mul]
    refine mean_congr _ fun s hs => ?_
    have o : Only j (update s j a) ↔ a.Pass ∧ ∀ i ≠ j, (refusers (s i).truth).Nonempty := by
      simp only [Only, update_self, nonempty_iff_ne_empty]
      exact and_congr_right fun _ => forall₂_congr fun i hi => by rw [update_of_ne hi]; rfl
    rw [ind_congr o, ind_and, mul_assoc]
    by_cases h : ∀ i ≠ j, (refusers (s i).truth).Nonempty
    · congr 3
      funext i
      by_cases hi : i = j
      · simp [hi]
      · rw [update_of_ne hi, update_of_ne hi]
        exact (mem_attempt (mem_each hs i)).2 (h i hi).ne_empty
    · simp [ind_neg h]
  rw [mean_each_update _ j]
  simp only [inner]
  rw [mean_attempt hp]
  have z (v : Flags T) : ind (refusers v).Nonempty * (ind (Attempt.Pass ⟨v, v⟩) * around p j V v) = 0 := by
    by_cases h : refusers v = ∅ <;> simp [ind, Attempt.Pass, h]
  simp only [z]
  simp [Attempt.Pass]

theorem around_back (j : Fin K) (V : (Fin K → Flags T) → ℝ≥0∞) :
    mean (flags T p) (fun w => ind (refusers w).Nonempty * around p j V w) =
      mean (each K fun _ => flags T p) fun t => ind (∀ i, (refusers (t i)).Nonempty) * V t := by
  rw [mean_each_update _ j]
  refine mean_congr _ fun w _ => ?_
  rw [around, ← mean_mul]
  refine mean_congr _ fun t _ => ?_
  rw [← mul_assoc, ← ind_and]
  congr 1
  refine ind_congr ⟨fun h i => ?_, fun h => ⟨by simpa using h j, fun i hi => by simpa [hi] using h i⟩⟩
  by_cases hi : i = j
  · simpa [hi] using h.1
  · simpa [hi] using h.2 i hi

/-- The chance of one to `f` refusers, and that of at least one. -/
abbrev few (T f : ℕ) (p : ℝ≥0∞) : ℝ≥0∞ := (flags T p).toOuterMeasure {v | #(refusers v) ∈ Icc 1 f}
abbrev some' (T : ℕ) (p : ℝ≥0∞) : ℝ≥0∞ := (flags T p).toOuterMeasure {v | (refusers v).Nonempty}

theorem few_ne_zero (h0 : 0 < p) (h1 : p < 1) (hf : 1 ≤ f) (hT : f ≤ T) : few T f p ≠ 0 :=
  flags_event_ne_zero h0 h1 (flagsOf {⟨0, by omega⟩}) (by simpa using hf)

theorem some_mul_W : some' T p * W T f p = few T f p := by
  rw [W, ← mean_ind, mul_mean_given, few, ← mean_ind]
  refine mean_congr _ fun v _ => ?_
  by_cases h : (refusers v).Nonempty <;> simp [ind, h]

/-- Over the set of cheaters, the lie is an honest attempt with one to `f` refusers. -/
theorem hidden_lie (h0 : 0 < p) (h1 : p < 1) (hf : 1 ≤ f) (hT : f ≤ T) (g : Flags T → ℝ≥0∞) :
    few T f p * mean (subset univ f) (fun C => mean (lieHidden p f C) g) =
      mean (flags T p) fun v => ind (#(refusers v) ∈ Icc 1 f) * g v := by
  simp only [lieHidden, mean_bind', mean_pure']
  rw [mean_comm, mean_congr _ (g' := fun v => mean (subset univ #(refusers v)) fun R => g (flagsOf R)) fun v hv => by
    rw [← subset_subset (mem_Icc.1 (given_passes (few_ne_zero h0 h1 hf hT) hv)).2 hT, mean_bind]; rfl,
    mul_mean_given, ← mean_exchange h1.le fun k => ind (k ∈ Icc 1 f)]
  exact mean_congr _ fun v _ => by simp [ind]

theorem mem_lieHidden (h0 : 0 < p) (h1 : p < 1) (hf : 1 ≤ f) (hT : f ≤ T) {C : Finset (Fin T)} (hC : #C = f) {w : Flags T}
    (h : w ∈ (lieHidden p f C).support) : (refusers w).Nonempty ∧ refusers w ⊆ C := by
  obtain ⟨v, hv, h⟩ := (PMF.mem_support_bind_iff _ _ _).1 h
  obtain ⟨R, hR, h⟩ := (PMF.mem_support_bind_iff _ _ _).1 h
  obtain rfl : w = flagsOf R := (PMF.mem_support_pure_iff _ _).1 h
  have k := mem_Icc.1 (given_passes (few_ne_zero h0 h1 hf hT) hv)
  have r := mem_subset (hC ▸ k.2) hR
  rw [refusers_flagsOf]
  exact ⟨card_pos.1 (by omega), r.1⟩

/-- The session before it is conditioned. -/
def session (T K f : ℕ) (p : ℝ≥0∞) : PMF (Finset (Fin T) × (Fin K → Attempt T)) := do
  let C ← subset univ f
  let s ← each K fun _ => attempt p (lieHidden p f C)
  pure (C, s)

theorem mean_session (F : Finset (Fin T) × (Fin K → Attempt T) → ℝ≥0∞) : mean (session T K f p) F =
    mean (subset univ f) fun C => mean (each K fun _ => attempt p (lieHidden p f C)) fun s => F (C, s) := by
  simp [session]

/-- The chance of exactly one pass, and that of none. -/
abbrev single (T K f : ℕ) (p : ℝ≥0∞) : ℝ≥0∞ := (session T K f p).toOuterMeasure {x | ∃! j, (x.2 j).Pass}
abbrev noPass (T K : ℕ) (p : ℝ≥0∞) : ℝ≥0∞ :=
  mean (each K fun _ => flags T p) fun t => ind (∀ i, (refusers (t i)).Nonempty)

theorem only_chance (hp : p ≤ 1) (j : Fin K) :
    some' T p * mean (session T K f p) (fun x => ind (Only j x.2)) = p ^ T * noPass T K p := by
  obtain ⟨c, hc⟩ : ∃ c, around (T := T) p j (fun _ => 1) = fun _ => c := ⟨around p j (fun _ => 1) (flagsOf ∅), rfl⟩
  have e (lie : PMF (Flags T)) := only_eq hp lie j fun _ => 1
  have b := around_back (p := p) (T := T) j fun _ => 1
  simp only [mul_one] at e b
  simp only [mean_session, e, hc, mean_const] at b ⊢
  rw [mul_left_comm, noPass, ← b, mean_mul_const, mean_ind]

theorem single_chance (hp : p ≤ 1) : some' T p * single T K f p = K * (p ^ T * noPass T K p) := by
  rw [single, ← mean_ind]
  simp only [ind_unique, mean_sum, mul_sum, only_chance hp]
  simp

theorem noPass_ne_zero (h0 : 0 < p) (h1 : p < 1) (hT : 1 ≤ T) : noPass T K p ≠ 0 := by
  simp only [noPass, ind_forall]
  rw [mean_each_prod _ fun _ v => ind (refusers v).Nonempty, prod_ne_zero_iff]
  intro _ _
  rw [mean_ind]
  exact flags_event_ne_zero h0 h1 (flagsOf {⟨0, hT⟩}) (by simp)

theorem single_ne_zero (h0 : 0 < p) (h1 : p < 1) (hT : 1 ≤ T) (hK : 1 ≤ K) : single T K f p ≠ 0 := fun z => by
  have := single_chance (T := T) (K := K) (f := f) h1.le
  rw [z, mul_zero] at this
  exact mul_ne_zero (by exact_mod_cast (by omega : K ≠ 0)) (mul_ne_zero (pow_ne_zero _ h0.ne') (noPass_ne_zero h0 h1 hT))
    this.symm

theorem single_mul (F : Finset (Fin T) × (Fin K → Attempt T) → ℝ≥0∞) :
    single T K f p * mean (onePass T K f p) F = ∑ j, mean (session T K f p) fun x => ind (Only j x.2) * F x := by
  rw [← mean_sum]
  refine (mul_mean_given (session T K f p) _ F).trans (mean_congr _ fun x _ => ?_)
  rw [← sum_mul, ← ind_unique]
  split <;> simp [ind, *]

theorem hiddenCheaters : HiddenCheaters := by
  intro T K n f p h0 h1 hf hT hK
  have s0 := single_ne_zero (f := f) h0 h1 (hf.trans hT) hK
  refine ⟨fun x hx => ?_, fun α judge hj => ?_⟩
  · obtain ⟨C, hC, h⟩ := (PMF.mem_support_bind_iff _ _ _).1 (support_given_subset hx)
    obtain ⟨s, hs, h⟩ := (PMF.mem_support_bind_iff _ _ _).1 h
    have one := given_passes s0 hx
    obtain rfl : x = (C, s) := (PMF.mem_support_pure_iff _ _).1 h
    have c := (mem_subset (by simpa using hT) hC).2
    refine ⟨c, one, fun j => ?_⟩
    rw [Attempt.Blocked]
    split
    next h => exact mem_lieHidden h0 h1 hf hT c ((mem_attempt (mem_each hs j)).1 h)
    next h => exact (mem_attempt (mem_each hs j)).2 h
  -- With one pass, a proof can fail only at this attempt.
  have a (j : Fin K) : mean (session T K f p) (fun x => ind (Only j x.2) * named judge x.2) ≤
      mean (session T K f p) fun x => ind (Only j x.2) * visits j (judge fun i => (x.2 i).sent) := by
    simp only [mean_session]
    refine mean_mono _ fun C _ => mean_mono _ fun s hs => ?_
    by_cases o : Only j s
    · refine mul_le_mul_right ((caught_le s _).trans ?_) _
      rw [sum_eq_single j (fun i _ hi => ?_) (by simp)]
      · exact mul_le_of_le_one_right' (ind_le_one _)
      · rw [ind_neg, mul_zero]
        rintro ⟨l, x, y⟩
        rw [(mem_attempt (mem_each hs i)).2 (o.2 i hi), y] at x
        cases x
    · simp [ind_neg o]
  have b (j : Fin K) : few T f p * mean (session T K f p) (fun x => ind (Only j x.2) * visits j (judge fun i => (x.2 i).sent)) ≤
      p ^ T * mean (each K fun _ => flags T p) fun t => ind (∀ i, (refusers (t i)).Nonempty) * visits j (judge t) := by
    simp only [mean_session, fun lie => only_eq h1.le lie j fun v => visits j (judge v)]
    rw [mean_mul, mul_left_comm, hidden_lie h0 h1 hf hT, ← around_back j]
    exact mul_le_mul_right (mean_mono _ fun v _ => mul_le_mul_left (ind_mono fun h => card_pos.1 (mem_Icc.1 h).1) _) _
  have c : few T f p * (single T K f p * mean (onePass T K f p) fun x => named judge x.2) ≤ p ^ T * (noPass T K p * n) := by
    rw [single_mul, mul_sum]
    refine (sum_le_sum fun j _ => (mul_le_mul_right (a j) _).trans (b j)).trans ?_
    rw [← mul_sum, ← mean_sum, ← mean_mul_const]
    exact mul_le_mul_right (mean_mono _ fun t _ => by rw [← mul_sum]; exact mul_le_mul_right (sum_visits (hj t)) _) _
  have w0 : W T f p ≠ 0 := fun z => few_ne_zero h0 h1 hf hT (by rw [← some_mul_W, z, mul_zero])
  have wt : W T f p ≠ ⊤ := event_ne_top _ _
  rw [ENNReal.le_div_iff_mul_le (.inl (mul_ne_zero (by exact_mod_cast (by omega : K ≠ 0)) w0))
    (.inl (ENNReal.mul_ne_top (by simp) wt)),
    ← ENNReal.mul_le_mul_iff_right (mul_ne_zero (pow_ne_zero T h0.ne') (noPass_ne_zero (K := K) h0 h1 (hf.trans hT)))
      (ENNReal.mul_ne_top (ENNReal.pow_ne_top h1.ne_top) (mean_ind_ne_top _ _)), mul_assoc _ _ (n : ℝ≥0∞)]
  refine le_trans (le_of_eq ?_) c
  calc _ = K * (p ^ T * noPass T K p) * W T f p * mean (onePass T K f p) fun x => named judge x.2 := by ring
    _ = _ := by rw [← single_chance (f := f) h1.le, ← some_mul_W]; ring

/-! ## Figures -/

theorem event_by_size (hp : p ≤ 1) (E : ℕ → Prop) : (flags T p).toOuterMeasure {v | E #(refusers v)} =
    ∑ k ∈ range (T + 1), T.choose k * (mass T p k * ind (E k)) := by
  rw [← mean_ind, mean_flags hp]
  simp only [refusers_flagsOf]
  rw [← powerset_univ, sum_powerset_apply_card fun k => mass T p k * ind (E k)]
  simp

theorem pA_lt : pA < 1 := by
  rw [pA, ENNReal.div_lt_iff (by simp) (by simp)]; norm_num

theorem toReal_pA : pA.toReal = 1024 / 1370 := by simp [pA]

theorem toReal_by_size (E : ℕ → Prop) : ((flags T pA).toOuterMeasure {v | E #(refusers v)}).toReal =
    ∑ k ∈ range (T + 1), T.choose k * ((346 / 1370) ^ k * (1024 / 1370) ^ (T - k) * if E k then 1 else 0 : ℝ) := by
  have t : pA ≠ ⊤ := pA_lt.ne_top
  rw [event_by_size pA_lt.le, ENNReal.toReal_sum fun k _ => by simp [mass, ind_ne_top, ENNReal.mul_eq_top, t]]
  refine sum_congr rfl fun k _ => ?_
  have : (1 - pA).toReal = 346 / 1370 := by rw [ENNReal.toReal_sub_of_le pA_lt.le (by simp), toReal_pA]; norm_num
  simp only [mass, ENNReal.toReal_mul, ENNReal.toReal_pow, this, toReal_pA, ENNReal.toReal_natCast, ind]
  split <;> simp

theorem pA_pos : 0 < pA := by simp [pA]

theorem toReal_one_sub (k : ℕ) : (1 - pA ^ k).toReal = 1 - (1024 / 1370) ^ k := by
  rw [ENNReal.toReal_sub_of_le (pow_le_one₀ zero_le pA_lt.le) (by simp), ENNReal.toReal_pow, toReal_pA, ENNReal.toReal_one]

theorem figures : Figures := by
  have h := congrArg ENNReal.toReal (some_mul_W (T := 17) (f := 8) (p := pA))
  have s : some' 17 pA = (flags 17 pA).toOuterMeasure {v | 0 < #(refusers v)} := by simp only [card_pos]
  rw [ENNReal.toReal_mul, s, toReal_by_size (0 < ·), few, toReal_by_size (· ∈ Icc 1 8)] at h
  simp only [sum_range_succ, range_zero, sum_empty, mem_Icc] at h
  norm_num [Nat.choose] at h
  refine ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, fun C hC => ?_, ?_⟩
  · rw [← mean_ind, known_outside pA_pos pA_lt (card_pos.1 (by omega)), hC, ENNReal.toReal_pow, toReal_pA]
    norm_num
  · rw [ENNReal.toReal_sub_of_le (pow_le_one₀ zero_le tsub_le_self) (by simp), ENNReal.toReal_pow, toReal_one_sub,
      ENNReal.toReal_one]
    norm_num

end RimeForced.Bounds
