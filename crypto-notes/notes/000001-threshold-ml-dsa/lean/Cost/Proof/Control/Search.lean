import Cost.Proof.Control.Calls
/-! # Control: the chance of a search, and a search that meets the bound

One of N points is marked. Code with n steps names it with mean chance (n + 1)/N at most. Plain exhaustive search
decides whether a point is marked, so the hypothesis of search_costs is met, at about N log N steps. -/
noncomputable section
namespace Cost
open Classical Common Val
open scoped ENNReal
variable {α β Q : Type} {R : Q → Type} {N : ℕ}

theorem sum_found {P : α → ℕ → Prop} (t : ℕ × Val → Val) (out : α → Val) (n : ℕ) (p : Run α) (k : ℕ) (S : Finset (Fin N))
    (h : Tally P p k) (hn : ∀ a ∈ (fixed (answers (fun _ : Fin N => false) t) p).support, ∀ j, P a j → j ≤ n) :
    ∑ i ∈ S, (fixed (answers (fun j => j = i) t) p).toOuterMeasure {a | out a = num i} + k ≤ n + 1 := by
  induction p generalizing k S with
  | ret a =>
    have hk : (k : ℝ≥0∞) ≤ n := Nat.cast_le.2 (hn a (by simp [fixed]) k h)
    have : ∑ i ∈ S, (PMF.pure a).toOuterMeasure {a | out a = num i} ≤ 1 := by
      simp only [PMF.toOuterMeasure_pure_apply, Set.mem_ofPred_eq, Finset.sum_boole, Nat.cast_le_one]
      exact Finset.card_le_one.2 fun i hi j hj => Fin.ext (num.inj
        ((Finset.mem_filter.1 hi).2.symm.trans (Finset.mem_filter.1 hj).2))
    rw [add_comm]; exact add_le_add hk this
  | draw l f ih =>
    simp only [fixed, PMF.toOuterMeasure_bind_apply]
    rw [← Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
    calc _ = ∑' b, l b * (∑ i ∈ S, (fixed (answers (fun j => j = i) t) (f b)).toOuterMeasure {a | out a = num i} + k) := by
          simp only [mul_add, Finset.mul_sum]; rw [ENNReal.tsum_add, ENNReal.tsum_mul_right, l.tsum_coe, one_mul]
      _ ≤ ∑' b, l b * (n + 1) := ENNReal.tsum_le_tsum fun b => by
          by_cases hb : b ∈ l.support
          · exact mul_le_mul_right (ih b k S (h b) fun a ha => hn a ((PMF.mem_support_bind_iff _ _ _).2 ⟨b, hb, ha⟩)) _
          · simp [(PMF.apply_eq_zero_iff l b).2 hb]
      _ = n + 1 := by rw [ENNReal.tsum_mul_right, l.tsum_coe, one_mul]
  | ask x f ih =>
    let T := S.filter fun i : Fin N => x ≠ .inl (num i)
    have step := ih _ (k + 1) T (h (answers (fun _ : Fin N => false) t x)) hn
    have same : ∀ i ∈ T, answers (fun j => j = i) t x = answers (fun _ : Fin N => false) t x := fun i hi => by
      have hi := (Finset.mem_filter.1 hi).2
      rcases x with x | z
      · have : ¬ ∃ j : Fin N, x = num j ∧ j = i := fun ⟨j, e, e'⟩ => hi (e' ▸ e ▸ rfl)
        simp only [answers, decide_eq_true_eq, if_neg this]; simp
      · rfl
    have one : ∑ i ∈ S.filter fun i : Fin N => ¬ x ≠ .inl (num i),
        (fixed (answers (fun j => j = i) t) (.ask x f)).toOuterMeasure {a | out a = num i} ≤ 1 := by
      refine (Finset.sum_le_card_nsmul _ _ 1 fun i _ => ?_).trans ?_
      · exact (PMF.toOuterMeasure_mono _ (Set.subset_univ _)).trans ((PMF.toOuterMeasure_apply_eq_one_iff _ _).2
          (Set.subset_univ _)).le
      · rw [nsmul_one, Nat.cast_le_one]
        refine Finset.card_le_one.2 fun i hi j hj => Fin.ext (num.inj (Sum.inl.inj (α := Val) (β := ℕ × Val) ?_))
        exact (not_not.1 (Finset.mem_filter.1 hi).2).symm.trans (not_not.1 (Finset.mem_filter.1 hj).2)
    rw [← Finset.sum_filter_add_sum_filter_not S fun i : Fin N => x ≠ .inl (num i)]
    have : ∑ i ∈ T, (fixed (answers (fun j => j = i) t) (.ask x f)).toOuterMeasure {a | out a = num i} =
        ∑ i ∈ T, (fixed (answers (fun j => j = i) t) (f (answers (fun _ : Fin N => false) t x))).toOuterMeasure
          {a | out a = num i} := Finset.sum_congr rfl fun i hi => by rw [← same i hi]; rfl
    calc _ ≤ ∑ i ∈ T, _ + 1 + (k : ℝ≥0∞) := by gcongr
      _ ≤ n + 1 := by rw [this, add_assoc, add_comm 1]; exact_mod_cast step
/-- The chances of naming the marked point sum to n + 1 at most, over the N places of the mark. -/
theorem search_chance (E : Library) (hE : E.Fair) (c : Code) (v : Val) (t : ℕ × Val → Val) (n : ℕ)
    (hn : ∀ r ∈ (fixed (answers (fun _ : Fin N => false) t) (run E c v)).support, r.2 ≤ n) :
    ∑ i : Fin N, (fixed (answers (fun j => j = i) t) (run E c v)).toOuterMeasure {r | r.1 = num i} ≤ n + 1 := by
  simpa using sum_found t Prod.fst n _ 0 Finset.univ (calls_le_steps E hE c v 0) fun a ha j hj => by
    have := hn a ha; omega

/-- One round asks at the number i, and stops with the flag 1 or goes on to i + 1. -/
def probe : Code := .ite (.comp .ask .snd) (.pair (.num 0) (.pair (.num 1) .snd))
  (.pair (.num 1) (.pair (.num 0) (.comp (.op .add) (.pair .snd (.num 1)))))
def search : Code := .comp .fst (.loop probe)
theorem fixed_bind (g : (x : Q) → R x) (p : Prog Q R α) (f : α → Prog Q R β) :
    fixed g (p.bind f) = (fixed g p).bind fun a => fixed g (f a) := by
  induction p with
  | ret a => simp [Prog.bind, fixed]
  | draw l k ih => simp [Prog.bind, fixed, ih]
  | ask x k ih => exact ih _
theorem probe_round (E : Library) (G : Val ⊕ ℕ × Val → Val) (i : ℕ) : ∃ m ≤ 2 * i.size + 16,
    fixed G (run E probe (pair (num 0) (num i))) = .pure (if G (.inl (num i)) = num 0 then
      pair (num 1) (pair (num 0) (num (i + 1))) else pair (num 0) (pair (num 1) (num i)), m) := by
  have one : Nat.size 1 = 1 := Nat.size_one
  have zero : Nat.size 0 = 0 := Nat.size_zero
  have e : fixed G (run E probe (pair (num 0) (num i))) = fixed G (Prog.bind (if G (.inl (num i)) = num 0 then
      .ret (pair (num 1) (pair (num 0) (num (i + 1))), Nat.size 1 + 1 +
        (Nat.size 0 + 1 + (1 + (Nat.size 1 + 1) + 1 + (i.size + Nat.size 1 + 1) + 1) + 1) + 1)
      else .ret (pair (num 0) (pair (num 1) (num i)), Nat.size 0 + 1 + (Nat.size 1 + 1 + 1 + 1) + 1))
      fun b => .ret (b.1, 1 + (i.size + 1) + 1 + b.2 + 1)) := rfl
  rw [e]; split
  · exact ⟨_, by rw [one, zero]; omega, rfl⟩
  · exact ⟨_, by rw [one, zero]; omega, rfl⟩
theorem probes (E : Library) (g : Fin N → Bool) (t : ℕ × Val → Val) (n i : ℕ) (h : i + n = N) :
    ∃ w m, fixed (answers g t) (again (run E probe) n (pair (num 0) (num i))) = .pure (w, m) ∧
      (w.fst = num 1 ↔ ∃ j : Fin N, i ≤ j ∧ g j) ∧ m ≤ n * (3 * N.size + 17) + 1 := by
  induction n generalizing i with
  | zero => exact ⟨_, 1, rfl, ⟨fun e => by simp [fst] at e, fun ⟨j, hj, _⟩ => by omega⟩, by omega⟩
  | succ n ih =>
    have s1 := Nat.size_le_size (show i ≤ N by omega); have s2 := Nat.size_le_size (show n + 1 ≤ N by omega)
    obtain ⟨m₀, hm, e₀⟩ := probe_round E (answers g t) i
    have un : fixed (answers g t) (again (run E probe) (n + 1) (pair (num 0) (num i))) =
        (fixed (answers g t) (run E probe (pair (num 0) (num i)))).bind fun r => fixed (answers g t)
          (Prog.bind (if r.1.fst = num 0 then .ret (r.1.snd, 0) else again (run E probe) n r.1.snd)
            fun w => .ret (w.1, r.2 + w.2 + (n + 1).size)) := fixed_bind _ _ _
    rw [un, e₀, PMF.pure_bind]
    by_cases hg : g ⟨i, by omega⟩
    · have a : answers g t (.inl (num i)) ≠ num 0 := by
        simp only [answers]; rw [if_pos ⟨⟨i, by omega⟩, rfl, hg⟩]; simp
      rw [if_neg a, if_pos (by simp [fst])]
      exact ⟨pair (num 1) (num i), m₀ + 0 + (n + 1).size, rfl,
        ⟨fun _ => ⟨⟨i, by omega⟩, le_rfl, hg⟩, fun _ => rfl⟩, by nlinarith⟩
    · have a : answers g t (.inl (num i)) = num 0 := by
        simp only [answers]
        rw [if_neg fun ⟨j, e, hj⟩ => hg (by rwa [show (⟨i, by omega⟩ : Fin N) = j from Fin.ext (num.inj e)])]
      obtain ⟨w, m, e, h1, h2⟩ := ih (i + 1) (by omega)
      rw [if_pos a, if_neg (by simp [fst]), fixed_bind]
      refine ⟨w, m₀ + m + (n + 1).size, ?_, h1.trans ⟨fun ⟨j, hj, b⟩ => ⟨j, by omega, b⟩, fun ⟨j, hj, b⟩ => ⟨j, ?_, b⟩⟩,
        by nlinarith⟩
      · exact (congrArg (PMF.bind · _) e).trans (PMF.pure_bind _ _)
      · by_contra hj'; exact hg (by rwa [show (⟨i, by omega⟩ : Fin N) = j from Fin.ext (by simp only; omega)])
/-- Exhaustive search meets the hypothesis of search_costs. -/
theorem search_decides (E : Library) (t : ℕ × Val → Val) (g : Fin N → Bool) :
    ∀ r ∈ (fixed (answers g t) (run E search (pair (num N) (pair (num 0) (num 0))))).support,
      (r.1 = num 1 ↔ ∃ i, g i) ∧ r.2 ≤ N * (3 * N.size + 17) + 3 := by
  obtain ⟨w, m, e, h1, h2⟩ := probes E g t N 0 (by omega)
  intro r hr
  have : fixed (answers g t) (run E search (pair (num N) (pair (num 0) (num 0)))) = .pure (w.fst, m + 1 + 1) := by
    show fixed _ (Prog.bind (again (run E probe) N (pair (num 0) (num 0))) _) = _
    rw [fixed_bind, e, PMF.pure_bind]; rfl
  rw [this, PMF.mem_support_pure_iff] at hr; subst hr
  exact ⟨h1.trans (by simp), by omega⟩
end Cost
