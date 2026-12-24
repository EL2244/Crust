import LowerBounds.Generic.Dispersed.Proof.Tables
/-! # One hop for each honest key -/
noncomputable section
namespace LowerBounds.Generic.Dispersed
open Classical Finset Function Common LowerBounds.Exact
open scoped ENNReal
variable {K X : Type} {Y : X → Type} [Fintype K] [Nonempty K] [∀ x, Fintype (Y x)] [∀ x, Nonempty (Y x)]
variable {N : ℕ} (F : K → (x : X) → Y x) (C : Finset (Fin N)) (p : (Fin N → K) → Prog (Fin N × X) (fun x => Y x.2) Prop)

/-- The host of the game `mixed`. -/
def mixedHost (n : ℕ) (ks : Fin N → K) (x : Fin N × X) (T : Tab fun x : Fin N × X => Y x.2) :
    PMF (Y x.2 × Tab fun x : Fin N × X => Y x.2) :=
  if x.1 ∉ C ∧ x.1.val < n then ro (fun x : Fin N × X => unif (Y x.2)) x T else PMF.pure (F (ks x.1) x.2, T)
/-- The chance of a true result under that host. -/
def mixedMean (n : ℕ) (ks : Fin N → K) : ℝ≥0∞ := mean (lawWith (mixedHost F C n ks) (p ks) fun _ => none) fun r => ind r.1

theorem pr_mixed (n : ℕ) : Env.closed.Pr (mixed F C p n) = (mean (unif (Fin N → K)) (mixedMean F C p n)).toReal := by
  rw [pr_closed, mixed, mean_lawWith_sample_seq]
  refine congrArg _ (congrArg _ (funext fun ks => ?_))
  rw [mean_aside, lawWith_via]
  refine Match.run (Rel := fun u T => u.1 = T) (fun x u T h => ?_) _ rfl _ _ fun _ _ _ _ => rfl
  subst h
  unfold mixedHost
  split_ifs
  · rw [lawWith_call]
    exact Match.ro (unif _) (o := u.1 x) (s₁ := u) (s₂ := u.1) rfl (fun _ => rfl) rfl (ro_elim _ _ _)
  · exact Match.pure _ rfl

theorem pr_real : Env.closed.Pr (do let ks ← sample (unif (Fin N → K)); (p ks).via fun x : Fin N × X => pure (F (ks x.1) x.2)) =
    (mean (unif (Fin N → K)) (mixedMean F C p 0)).toReal := by
  rw [pr_closed, mean_lawWith_sample_seq]
  refine congrArg _ (congrArg _ (funext fun ks => ?_))
  rw [lawWith_via]
  refine Match.run (Rel := fun _ _ => True) (fun x u T _ => ?_) _ trivial _ _ fun _ _ _ _ => rfl
  rw [mixedHost, if_neg (by simp)]
  exact Match.pure _ trivial

variable {C p} in
theorem toOne_real (hp : ∀ ks ks', (∀ i ∈ C, ks i = ks' i) → p ks = p ks') {i : Fin N} (hi : i ∉ C) :
    Env.closed.Pr (do let k ← sample (unif K); (toOne F C p i).via fun x => pure (F k x)) =
      (mean (unif (Fin N → K)) (mixedMean F C p i)).toReal := by
  rw [pr_closed, mean_lawWith_sample_seq, mean_unif_update i]
  refine congrArg _ (congrArg _ (funext fun k => ?_))
  rw [lawWith_via, toOne, mean_lawWith_sample_seq]
  refine congrArg _ (funext fun ks => ?_)
  rw [mean_aside, lawWith_via, mixedMean, hp (update ks i k) ks fun j hj => update_of_ne (by rintro rfl; exact hi hj) _ _]
  refine Match.run (Rel := fun u T => u.1 = T) (fun x u T h => ?_) _ rfl _ _ fun _ _ _ _ => rfl
  subst h
  unfold mixedHost
  by_cases h1 : x.1 = i
  · rw [if_pos h1, if_neg (by simp [h1]), lawWith_call, h1, update_self]
    simp only [side, lawWith_pure, PMF.pure_map]
    exact Match.pure _ rfl
  · rw [if_neg h1, update_of_ne h1]
    by_cases h2 : x.1 ∉ C ∧ x.1 < i
    · rw [if_pos h2, if_pos (show x.1 ∉ C ∧ x.1.val < i.val from h2), lawWith_call]
      exact Match.ro (unif _) (o := u.1 x) (s₁ := u) (s₂ := u.1) rfl (fun _ => rfl) rfl (ro_elim _ _ _)
    · rw [if_neg h2, if_neg (show ¬ (x.1 ∉ C ∧ x.1.val < i.val) from h2)]
      exact Match.pure _ rfl

variable {C} in
theorem toOne_ideal {i : Fin N} (hi : i ∉ C) :
    (Env.random fun x => unif (Y x)).Pr (toOne F C p i) = (mean (unif (Fin N → K)) (mixedMean F C p (i + 1))).toReal := by
  rw [pr_random, toOne, mean_lawWith_sample_seq]
  refine congrArg _ (congrArg _ (funext fun ks => ?_))
  rw [mean_aside, lawWith_via, mixedMean]
  refine Match.run (Rel := fun u T => ∀ x, T x = if x.1 = i then u.2 x.2 else u.1 x) (fun x u T h => ?_) _
    (fun _ => (ite_self _).symm) _ _ fun _ _ _ _ => rfl
  unfold mixedHost
  by_cases h1 : x.1 = i
  · rw [if_pos h1, if_pos ⟨h1 ▸ hi, by omega⟩, lawWith_call]
    refine Match.ro (unif (Y x.2)) (o := T x) (s₁ := u) (s₂ := T) (g₁ := fun v => (u.1, put u.2 x.2 v)) h
      (fun v y => ?_) ?_ (ro_elim _ _ _)
    · by_cases e : y = x
      · subst e; simp [h1]
      · rw [put_ne _ e, h y]
        split_ifs with h3
        · exact (put_ne _ (fun e' => e (Prod.ext (h3.trans h1.symm) e')) _).symm
        · rfl
    · rw [h x, if_pos h1]
      simp only [side, ro_elim]
      rcases u.2 x.2 with _ | v
      · exact PMF.map_comp _ _ _
      · exact PMF.pure_map _ _
  · rw [if_neg h1]
    have hlt : x.1.val < i.val + 1 ↔ x.1 < i := by
      have : x.1.val ≠ i.val := fun e => h1 (Fin.ext e)
      rw [Fin.lt_def]; omega
    by_cases h2 : x.1 ∉ C ∧ x.1 < i
    · rw [if_pos h2, if_pos ⟨h2.1, hlt.2 h2.2⟩, lawWith_call]
      refine Match.ro (unif (Y x.2)) (o := T x) (s₁ := u) (s₂ := T) (g₁ := fun v => (put u.1 x v, u.2)) h
        (fun v y => ?_) ?_ (ro_elim _ _ _)
      · by_cases e : y = x
        · subst e; simp [h1]
        · rw [put_ne _ e, h y]
          split_ifs with h3
          · rfl
          · exact (put_ne _ e _).symm
      · rw [h x, if_neg h1]; rfl
    · rw [if_neg h2, if_neg fun h3 => h2 ⟨h3.1, hlt.1 h3.2⟩]
      exact Match.pure _ h

omit [Fintype K] [Nonempty K] in
variable {C} in
theorem mixed_corrupt {i : Fin N} (hi : i ∈ C) : mixedMean F C p i = mixedMean F C p (i + 1) := by
  funext ks
  unfold mixedMean
  congr 2
  funext x T
  unfold mixedHost
  refine if_congr (and_congr_right fun h => ?_) rfl rfl
  have : x.1.val ≠ i.val := fun e => h (Fin.ext e ▸ hi)
  omega

/-- If the game reads the keys of corrupt parties alone beside its calls, the real functions give way to random ones at
one advantage for each honest party. -/
theorem manyKeys {N : ℕ} (F : K → (x : X) → Y x) (C : Finset (Fin N))
    (p : (Fin N → K) → Prog (Fin N × X) (fun x => Y x.2) Prop)
    (hp : ∀ ks ks', (∀ i ∈ C, ks i = ks' i) → p ks = p ks') :
    Env.closed.Pr (do let ks ← sample (unif (Fin N → K)); (p ks).via fun x : Fin N × X => pure (F (ks x.1) x.2)) =
      Env.closed.Pr (mixed F C p N) + ∑ i ∈ Cᶜ, keyed F (toOne F C p i) := by
  let g : ℕ → ℝ := fun n => (mean (unif (Fin N → K)) (mixedMean F C p n)).toReal
  have step : ∀ i : Fin N, (if i ∈ Cᶜ then keyed F (toOne F C p i) else 0) = g i - g (i + 1) := fun i => by
    by_cases hi : i ∈ C
    · rw [if_neg (by simpa using hi)]; simp only [g, mixed_corrupt F p hi, sub_self]
    · rw [if_pos (by simpa using hi), keyed, toOne_real F hp hi, toOne_ideal F p hi]
  rw [pr_real F C, pr_mixed, ← Finset.sum_ite_mem_eq Cᶜ, Finset.sum_congr rfl fun i _ => step i,
    Fin.sum_univ_eq_sum_range (fun n => g n - g (n + 1)), Finset.sum_range_sub']
  simp only [g]; ring

end LowerBounds.Generic.Dispersed
