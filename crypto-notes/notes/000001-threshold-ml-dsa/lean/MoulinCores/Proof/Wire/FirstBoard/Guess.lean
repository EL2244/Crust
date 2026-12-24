import MoulinCores.Proof.Cells

/-! # Equal until a guess on hidden cells is right

A host on cells may come with a *guess* for each call, a test that reads cells. Two hosts are equal until some earlier guess is surely right.
The chance that a guess is right does not change in the mean when cells are read, so each guess costs what it costs when it is made. -/
noncomputable section
namespace MoulinCores.Wire.Guess
open Common Function Classical
open scoped ENNReal
variable {Q Z α β σ σ₀ : Type} {R : Q → Type} {V : Z → Type} {ν : (z : Z) → PMF (V z)}

variable (ν) in
/-- The chance that the test is true, given the cells that stand. -/
def odds (g : Prog Z V Prop) (T : Tab V) : ℝ≥0∞ := mean (lazy ν g T) ind
theorem odds_le_one (g : Prog Z V Prop) (T : Tab V) : odds ν g T ≤ 1 := mean_ind_le_one _ _
theorem odds_pure (a : Prop) (T : Tab V) : odds ν (pure a) T = ind a := mean_pure _ _
theorem odds_seq (x : Prog Z V α) (g : α → Prog Z V Prop) (T : Tab V) :
    odds ν (x >>= g) T = mean (lawWith (ro ν) x T) fun r => odds ν (g r.1) r.2 := by
  simp only [odds, Blur.lazy_seq, mean_bind]
theorem odds_map (x : Prog Z V α) (g : α → Prop) (T : Tab V) : odds ν (g <$> x) T = mean (lawWith (ro ν) x T) fun r => ind (g r.1) := by
  rw [← bind_pure_comp, odds_seq]; simp only [odds_pure]
/-- Reads keep the mean. -/
theorem odds_run (x : Prog Z V α) (g : Prog Z V Prop) (T : Tab V) : mean (lawWith (ro ν) x T) (fun r => odds ν g r.2) = odds ν g T := by
  rw [← odds_seq x fun _ => g, odds, Blur.ignored]; rfl
/-- A test that reads a fresh cell last. -/
theorem odds_fresh {z : Z} {T : Tab V} (h : T z = none) (g : V z → Prop) : odds ν (g <$> call z) T = mean (ν z) fun v => ind (g v) := by
  rw [odds_map, lawWith_call, ro_none ν h, mean_map]
theorem odds_drawn {z : Z} {T : Tab V} {v : V z} (h : T z = some v) (g : V z → Prop) : odds ν (g <$> call z) T = ind (g v) := by
  rw [odds_map, lawWith_call, ro_some ν h, mean_pure]
theorem sure_stays {g : Prog Z V Prop} {T : Tab V} (h : odds ν g T = 1) (x : Prog Z V α) :
    ∀ r ∈ (lawWith (ro ν) x T).support, odds ν g r.2 = 1 := fun r hr => by
  by_contra ne
  have lt : odds ν g r.2 < 1 := lt_of_le_of_ne (odds_le_one _ _) ne
  have e := odds_run x g T (ν := ν)
  rw [h] at e
  have : mean (lawWith (ro ν) x T) (fun r => odds ν g r.2) < mean (lawWith (ro ν) x T) fun _ => 1 := by
    unfold mean
    refine ENNReal.tsum_lt_tsum (i := r) (by rw [show (∑' a, _) = mean (lawWith (ro ν) x T) (fun r => odds ν g r.2) from rfl, e]; simp)
      (fun a => mul_le_mul_right (odds_le_one _ _) _) ?_
    exact ENNReal.mul_lt_mul_right ((PMF.mem_support_iff _ _).1 hr) (PMF.apply_ne_top _ _) lt
  rw [e, mean_const] at this
  exact lt_irrefl _ this

variable (guess : Q → σ → Prog Z V Prop)
variable (ν) in
/-- Some guess in the log is surely right. -/
def Hit (L : List (Q × σ)) (T : Tab V) : Prop := ∃ g ∈ L, odds ν (guess g.1 g.2) T = 1
variable (ν) in
def total (L : List (Q × σ)) (T : Tab V) : ℝ≥0∞ := (L.map fun g => odds ν (guess g.1 g.2) T).sum
theorem hit_le (L : List (Q × σ)) (T : Tab V) : ind (Hit ν guess L T) ≤ total ν guess L T := by
  by_cases h : Hit ν guess L T
  · obtain ⟨g, hg, e⟩ := h
    exact (ind_le_one _).trans (e ▸ List.single_le_sum (fun _ _ => zero_le) _ (List.mem_map_of_mem hg))
  · rw [ind_neg h]; exact zero_le
theorem total_run (x : Prog Z V α) (L : List (Q × σ)) (T : Tab V) :
    mean (lawWith (ro ν) x T) (fun r => total ν guess L r.2) = total ν guess L T := by
  induction L with
  | nil => simp [total]
  | cons g L ih => simp only [total, List.map_cons, List.sum_cons, mean_add, odds_run] at ih ⊢; rw [ih]
/-- The host with a log of its calls and states. -/
def logged (k : (x : Q) → σ → Prog Z V (R x × σ)) (x : Q) (s : σ × List (Q × σ)) : Prog Z V (R x × σ × List (Q × σ)) :=
  (fun r => (r.1, r.2, (x, s.1) :: s.2)) <$> k x s.1

/-- **One hop.** The host `h` is coupled with `k₁` until a guess is surely right, `k₁` is `k` with reads that it ignores, and under `k` a guess at a
marked call is right with chance at most `ε` when it is made. -/
theorem hop {h : (x : Q) → σ₀ → PMF (R x × σ₀)} {k₁ k : (x : Q) → σ → Prog Z V (R x × σ)}
    {Rel : σ₀ → σ → List (Q × σ) → Tab V → Prop} {Inv : σ → Tab V → Prop} {o : Q → Bool} {ε : ℝ≥0∞}
    (step : ∀ x a s L T, Rel a s L T → ¬ Hit ν guess L T → Coupled (fun r r' => Hit ν guess ((x, s) :: L) r'.2 ∨
      r.1 = r'.1.1 ∧ Rel r.2 r'.1.2 ((x, s) :: L) r'.2) 1 0 (h x a) (lawWith (ro ν) (k₁ x s) T))
    (blur : ∀ x s, Blur ν (k₁ x s) (k x s))
    (keeps : ∀ x s T, Inv s T → ∀ r ∈ (lawWith (ro ν) (k x s) T).support, Inv r.1.2 r.2)
    (rare : ∀ x s T, Inv s T → odds ν (guess x s) T ≤ (o x).toNat * ε)
    (D : Prog Q R Prop) {n : ℕ} (hD : Law.Calls o D n) {a : σ₀} {s : σ} {T : Tab V} (h₀ : Rel a s [] T) (i₀ : Inv s T) :
    mean (lawWith h D a) (fun r => ind r.1) ≤ mean (lawWith (under (ro ν) k) D (s, T)) (fun r => ind r.1) + n * ε := by
  -- equal until a hit
  have ends (D : Prog Q R Prop) (s L T) (b : Hit ν guess L T) :
      ∀ r ∈ (lawWith (ro ν) (D.serve (logged k₁) (s, L)) T).support, Hit ν guess r.1.2.2 r.2 := by
    induction D generalizing s L T with
    | ret a => intro r hr; rw [mem_lawWith_pure.1 hr]; exact b
    | draw l f ih =>
      intro r hr
      obtain ⟨y, hy, hr⟩ := mem_lawWith_seq.1 (show r ∈ (lawWith (ro ν) (sample l >>= fun y => (f y).serve (logged k₁) (s, L)) T).support from hr)
      obtain ⟨g, hg, e⟩ := b
      exact ih y.1 s L y.2 ⟨g, hg, sure_stays e _ y hy⟩ r hr
    | ask x f ih =>
      intro r hr
      obtain ⟨y, hy, hr⟩ := mem_lawWith_seq.1
        (show r ∈ (lawWith (ro ν) (logged k₁ x (s, L) >>= fun y => (f y.1).serve (logged k₁) y.2) T).support from hr)
      obtain ⟨g, hg, e⟩ := b
      have := sure_stays e _ y hy
      rw [logged, lawWith_map, PMF.mem_support_map_iff] at hy
      obtain ⟨y, -, rfl⟩ := hy
      exact ih _ _ _ _ ⟨g, List.mem_cons_of_mem _ hg, this⟩ r hr
  have first (D : Prog Q R Prop) (a s L T) (c : Hit ν guess L T ∨ Rel a s L T) : mean (lawWith h D a) (fun r => ind r.1) ≤
      mean (lawWith (ro ν) (D.serve (logged k₁) (s, L)) T) fun r => ind r.1.1 + ind (Hit ν guess r.1.2.2 r.2) := by
    have bad (D : Prog Q R Prop) (a s L T) (b : Hit ν guess L T) : mean (lawWith h D a) (fun r => ind r.1) ≤
        mean (lawWith (ro ν) (D.serve (logged k₁) (s, L)) T) fun r => ind r.1.1 + ind (Hit ν guess r.1.2.2 r.2) :=
      (mean_ind_le_one _ _).trans (le_mean _ fun r hr => (ind_pos (ends D s L T b r hr)).symm.le.trans le_add_self)
    induction D generalizing a s L T with
    | ret y => exact (mean_pure _ _).le.trans (le_self_add.trans (Eq.ge (mean_lawWith_pure ..)))
    | draw l f ih =>
      show _ ≤ mean (lawWith (ro ν) (sample l >>= fun y => (f y).serve (logged k₁) (s, L)) T) _
      rw [mean_lawWith_sample_seq]
      simp only [lawWith, mean_bind]
      exact mean_mono l fun y _ => ih y a s L T c
    | ask x f ih =>
      by_cases b : Hit ν guess L T
      · exact bad _ a s L T b
      show _ ≤ mean (lawWith (ro ν) (logged k₁ x (s, L) >>= fun y => (f y.1).serve (logged k₁) y.2) T) _
      rw [mean_lawWith_seq, logged, mean_lawWith_map]
      simp only [lawWith, mean_bind]
      simpa using step x a s L T (c.resolve_left b) b (fun r => mean (lawWith h (f r.1) r.2) fun r => ind r.1)
        (fun r => mean (lawWith (ro ν) ((f r.1.1).serve (logged k₁) (r.1.2, (x, s) :: L)) r.2) fun r => ind r.1.1 + ind (Hit ν guess r.1.2.2 r.2))
        (fun _ => mean_ind_le_one _ _) fun r r' e => by
          rcases e with e | ⟨e, e'⟩
          · exact (mean_ind_le_one _ _).trans (le_mean _ fun y hy => (ind_pos (ends _ _ _ _ e y hy)).symm.le.trans le_add_self)
          · rw [← e]; exact ih _ _ _ _ _ (.inr e')
  -- the ignored reads go
  have bl : ∀ x s, Blur ν (logged k₁ x s) (logged k x s) := fun x s => by
    simp only [logged, ← bind_pure_comp]; exact (blur x s.1).left _
  have w : mean (lawWith (ro ν) (D.serve (logged k₁) (s, [])) T) (fun r => ind r.1.1) =
      mean (lawWith (ro ν) (D.serve (logged k) (s, [])) T) fun r => ind r.1.1 := by
    have := congrArg (fun l => mean l ind) (Blur.serve bl D (s, []) _ (fun r => pure r.1) T)
    simpa only [← odds.eq_1, odds_seq, odds_pure] using this
  have one (i : ℕ) : mean (lawWith (ro ν) (D.serve (logged k₁) (s, [])) T) (fun r => (r.1.2.2[i]?).elim 0 fun g => odds ν (guess g.1 g.2) r.2) =
      mean (lawWith (ro ν) (D.serve (logged k) (s, [])) T) fun r => (r.1.2.2[i]?).elim 0 fun g => odds ν (guess g.1 g.2) r.2 := by
    have := congrArg (fun l => mean l ind)
      (Blur.serve bl D (s, []) _ (fun r => (r.2.2[i]?).elim (pure False) fun g => guess g.1 g.2) T)
    simp only [← odds.eq_1, odds_seq] at this
    have e (L : List (Q × σ)) (T : Tab V) : odds ν ((L[i]?).elim (pure False) fun g => guess g.1 g.2) T =
        (L[i]?).elim 0 fun g => odds ν (guess g.1 g.2) T := by
      rcases L[i]? with _ | g
      · simp [odds_pure]
      · rfl
    simpa only [e] using this
  have asSum (L : List (Q × σ)) (T : Tab V) : total ν guess L T = ∑' i : ℕ, (L[i]?).elim 0 fun g => odds ν (guess g.1 g.2) T := by
    induction L with
    | nil => simp [total]
    | cons g L ih =>
      rw [tsum_eq_zero_add' ENNReal.summable]
      simp only [total, List.map_cons, List.sum_cons] at ih ⊢
      rw [ih]; rfl
  have t : mean (lawWith (ro ν) (D.serve (logged k₁) (s, [])) T) (fun r => total ν guess r.1.2.2 r.2) =
      mean (lawWith (ro ν) (D.serve (logged k) (s, [])) T) fun r => total ν guess r.1.2.2 r.2 := by
    have swap {γ : Type} (μ : PMF γ) (g : ℕ → γ → ℝ≥0∞) : mean μ (fun c => ∑' i, g i c) = ∑' i, mean μ (g i) := by
      simp only [mean, ← ENNReal.tsum_mul_left]; exact ENNReal.tsum_comm
    simp only [asSum, swap, one]
  -- each guess is rare
  have few (D : Prog Q R Prop) (n) (hD : Law.Calls o D n) (s L T) (i : Inv s T) :
      mean (lawWith (ro ν) (D.serve (logged k) (s, L)) T) (fun r => total ν guess r.1.2.2 r.2) ≤ total ν guess L T + n * ε := by
    induction D generalizing n s L T with
    | ret y => exact (mean_lawWith_pure ..).le.trans le_self_add
    | draw l f ih =>
      show mean (lawWith (ro ν) (sample l >>= fun y => (f y).serve (logged k) (s, L)) T) _ ≤ _
      rw [mean_lawWith_sample_seq]
      exact mean_le _ fun y hy => ih y n (hD y hy) s L T i
    | ask x f ih =>
      show mean (lawWith (ro ν) (logged k x (s, L) >>= fun y => (f y.1).serve (logged k) y.2) T) _ ≤ _
      rw [mean_lawWith_seq, logged, mean_lawWith_map]
      refine (mean_mono _ fun r hr => ih r.1.1 _ (hD.2 _) _ _ _ (keeps x s T i r hr)).trans ?_
      rw [mean_add, total_run, mean_const]
      have e : (n : ℝ≥0∞) = (o x).toNat + (n - (o x).toNat : ℕ) := by rw [← Nat.cast_add, Nat.add_sub_cancel' hD.1]
      simp only [total, List.map_cons, List.sum_cons]
      rw [e, add_mul, add_comm (odds ..), add_assoc]
      gcongr
      exact rare x s T i
  have plain : mean (lawWith (ro ν) (D.serve (logged k) (s, [])) T) (fun r => ind r.1.1) =
      mean (lawWith (under (ro ν) k) D (s, T)) fun r => ind r.1 := by
    rw [mean_lawWith_serve]
    refine le_antisymm ?_ ?_
    · refine Sim.under (Rel := fun u u' => u.1.1 = u'.1 ∧ u.2 = u'.2) ?_ ⟨rfl, rfl⟩ Prop D ind ind_le_one
      rintro x ⟨⟨s, L⟩, T⟩ ⟨_, _⟩ ⟨rfl, rfl⟩
      simp only [under, logged, lawWith_map, PMF.map_comp]
      exact coupled_maps _ fun _ _ => ⟨rfl, rfl, rfl⟩
    · refine Sim.under (Rel := fun u' u => u.1.1 = u'.1 ∧ u.2 = u'.2) ?_ ⟨rfl, rfl⟩ Prop D ind ind_le_one
      rintro x ⟨_, _⟩ ⟨⟨s, L⟩, T⟩ ⟨rfl, rfl⟩
      simp only [under, logged, lawWith_map, PMF.map_comp]
      exact coupled_maps _ fun _ _ => ⟨rfl, rfl, rfl⟩
  refine (first D a s [] T (.inr h₀)).trans ?_
  rw [mean_add, w, plain]
  gcongr
  refine (mean_mono _ fun r _ => hit_le guess _ _).trans (t.le.trans ((few D n hD s [] T i₀).trans ?_))
  simp [total]

end MoulinCores.Wire.Guess
