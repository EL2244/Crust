import LowerBounds.Reductions.Witness.GuessTable
/-! # Witnesses for the loss on many tokens

The host with a table gives the same token `n` times. With `Q = P` it has no error of either kind. If it answers all offers,
it meets the premises on the honest side. If it answers only `ν` offers of the first token, the adversary's run and that of
`M` differ by `ν/(n Q)`, where the bound has `(ν + 2)/(n Q)`. The claims for ML-DSA-65 ask `P = 2 ν`, which these hosts meet at
`Q = 2 ν` alone. -/
noncomputable section
namespace LowerBounds.Reductions.Guess
open Common Classical Finset Function
open scoped ENNReal
variable {m n Q : ℕ} {α β : Type} [NeZero n] [NeZero Q] (start : PMF (Table m Q)) (ans : Table m Q → ℕ → Fin Q → Pair)
attribute [local irreducible] Common.image diagonal

/-- The key and the tokens of the host. -/
def Table.batch (s : Table m Q) (n : ℕ) : Batch m n := ⟨(s.view 0).key, fun _ => (s.view 0).tok⟩
/-- The offers on the tokens other than `t`. -/
def Table.rows (s : Table m Q) (t : Fin n) : Fin n → Fin Q → Offer m := fun a => if a = t then fun _ => ⟨0, 0⟩ else s.2

omit [NeZero n] [NeZero Q] in
theorem law_batch : (table start ans).law (batch n) = start.map fun s => (s.batch n, s) := by
  refine congrArg start.bind (funext fun s => (PMF.pure_bind _ _).trans ?_)
  show (table start ans).run ((each n fun _ => call (R := Reply m _) .token) >>= fun tok =>
    pure (⟨(s.view 0).key, tok⟩ : Batch m n)) s = _
  rw [Host.run_seq, run_each (table start ans) s (fun _ => call (R := Reply m _) .token) (fun _ => (s.view 0).tok)
    fun _ => lawWith_call _ _ _, PMF.pure_bind]
  rfl

omit [NeZero n] [NeZero Q] in
theorem run_allOffers (s : Table m Q) (t : Fin n) : (table start ans).run (offers Q Q t) s = .pure (⟨s.2, s.rows t⟩, s) := by
  rw [offers, Host.run_seq, run_offers, PMF.pure_bind, Host.run_seq, run_each (table start ans) s _ (s.rows t) fun a => ?_,
    PMF.pure_bind]
  · rfl
  · unfold Table.rows
    split_ifs
    exacts [rfl, run_offers ..]

omit [NeZero n] in
theorem mean_table (s : Table m Q) (bx : ℕ) (t : Fin n) (l : List (Fin n)) (φ : (Offers m n Q Q × Prop) × Table m Q → ℝ≥0∞) :
    mean ((table start ans).run (approach Q Q bx (s.batch n) t l) s) φ =
      mean ((table start ans).run (sweep bx (s.batch n) (s.rows t) l) s) fun r => φ ((⟨s.2, s.rows t⟩, r.1), s) := by
  rw [Host.mean_approach, run_allOffers, mean_pure]
  refine mean_congr _ fun r hr => ?_
  rw [lawWith_inv (Inv := (· = s)) (fun x s' e r hr => ?_) _ rfl r hr]
  obtain rfl := (PMF.mem_support_pure_iff _ _).1 hr
  cases x <;> exact e

omit [NeZero n] [NeZero Q] in
theorem view_rows (s : Table m Q) {t a : Fin n} (h : t ≠ a) : (s.batch n).view a (s.rows t a) = s.view a := by
  rw [Table.rows, if_neg h.symm]; rfl

omit [NeZero n] in
theorem mean_target (bx : ℕ) (t : Fin n) (φ : (View m Q × Prop) × Table m Q → ℝ≥0∞) :
    mean ((table start ans).atTarget Q Q bx t) φ = mean start fun s =>
      mean ((table start ans).run (sweep bx (s.batch n) (s.rows t) (others t)) s) fun r => φ ((s.view t, r.1), s) := by
  rw [Host.mean_atTarget, law_batch, mean_map]
  exact mean_congr _ fun s _ => mean_table ..

omit [NeZero n] in
theorem mean_other (bx : ℕ) {t a : Fin n} (h : t ≠ a) (φ : (View m Q × Prop) × Table m Q → ℝ≥0∞) :
    mean ((table start ans).atOther Q Q bx t a) φ = mean start fun s =>
      mean ((table start ans).run (sweep bx (s.batch n) (s.rows t) (before t a)) s) fun r => φ ((s.view a, r.1), s) := by
  rw [Host.mean_atOther, law_batch, mean_map]
  exact mean_congr _ fun s _ => (mean_table ..).trans (by simp only [view_rows _ h])

/-- **No errors.** Under true answers to any set of offers, both errors are zero. -/
theorem errors_met (yes : ℕ → ℕ → Prop) :
    (table (uniformTable m Q) (truly ((50 + 256 * m) * 4) yes)).Errors Q Q ((50 + 256 * m) * 4) 1100 n 0 0 where
  nearTarget t := (statDist_eq_zero.2 ((ext_mean fun g => by
    rw [mean_map, mean_map, mean_target]; exact mean_congr _ fun s _ => mean_const _ (g s.2)).trans uniformTable_offers)).le
  nearOther t a h := (statDist_eq_zero.2 ((ext_mean fun g => by
    rw [mean_map, mean_map, mean_other _ _ _ h]; exact mean_congr _ fun s _ => mean_const _ (g s.2)).trans uniformTable_offers)).le
  nonceTarget t := by
    rw [chance_eq, mean_target, le_zero_iff.1 (mean_le _ fun s hs => mean_le _ fun r _ =>
      (ind_neg fun h => h.2 (truly_oneNonce _ (uniformTable_fits s hs) t)).le), ENNReal.toReal_zero]
  nonceOther t a h := by
    rw [chance_eq, mean_other _ _ _ h, le_zero_iff.1 (mean_le _ fun s hs => mean_le _ fun r _ =>
      (ind_neg fun h => h.2 (truly_oneNonce _ (uniformTable_fits s hs) a)).le), ENNReal.toReal_zero]

/-- **An honest host.** It answers all offers, and the adversary learns its key. -/
theorem honestMany_met : (table (uniformTable m Q) (truly ((50 + 256 * m) * 4) fun _ _ => True)).HonestMany Q Q
    ((50 + 256 * m) * 4) 1100 n tell (fun out => out.1 = some out.2.1.k) 0 where
  target t j := by
    rw [chance_eq, mean_target]
    exact mean_le _ fun s hs => mean_le _ fun r _ => (ind_neg fun h => h.2 ((mem_truly _ (uniformTable_fits s hs)).2 trivial)).le
  other t a i h := by
    rw [chance_eq, mean_other _ _ _ h]
    exact mean_le _ fun s hs => mean_le _ fun r _ => (ind_neg fun h => h.2 ((mem_truly _ (uniformTable_fits s hs)).2 trivial)).le
  signs t r hr := by
    refine not_not.1 ((mean_ind_eq_zero _ fun r : (View m Q × Prop) × Table m Q =>
      ¬ ((∃ k R, Opens 1100 r.1.1.key r.1.1.tok R k) ∧ ∀ (j : Fin Q) R k, Opens 1100 r.1.1.key r.1.1.tok R k →
        ∀ out ∈ (PMF.pure (some k, r.2)).support, out.1 = some out.2.1.k)).1 (le_zero_iff.1 ?_) r hr)
    rw [mean_target]
    refine mean_le _ fun s hs => mean_le _ fun r _ => (ind_neg (not_not.2 ⟨⟨_, _, (uniformTable_fits s hs).opens t⟩,
      fun j R k ho out hout => ?_⟩)).le
    obtain rfl := (PMF.mem_support_pure_iff _ _).1 hout
    exact congrArg some ((uniformTable_fits s hs).unique ho).2

omit [NeZero n] in
theorem sweep_all {bx : ℕ} {yes : ℕ → ℕ → Prop} {s : Table m Q} (h : s.Fits bx) (t : Fin n) (l : List (Fin n))
    (hl : ∀ a ∈ l, t ≠ a ∧ ∀ i, yes a i) (φ : Prop × Table m Q → ℝ≥0∞) :
    mean ((table start (truly bx yes)).run (sweep bx (s.batch n) (s.rows t) l) s) φ = φ (True, s) := by
  induction l with
  | nil => exact mean_pure _ _
  | cons a l ih =>
    have ha := hl a List.mem_cons_self
    rw [Host.mean_sweep_cons, view_rows _ ha.1, ← mean_const (unif (Fin Q)) (φ (True, s))]
    exact mean_congr _ fun i _ => (if_pos ((mem_truly start h).2 (ha.2 i))).trans (ih fun b hb => hl b (List.mem_cons_of_mem _ hb))

section Any
variable (B : Host m fun _ : Empty => Unit) (bx bk ν N : ℕ) (solve : Finset (Offer m × Pair) → Unknowns m ℚ)

theorem many_learns : chance (B.law (guesserMany Q Q bx bk n tell)) (fun out => out.1 ≠ none) =
    mean (B.law (batch n)) fun r => mean (unif (Fin n)) fun t => mean (B.run (approach Q Q bx r.1 t (others t)) r.2) fun r' =>
      ind r'.1.2 * mean (unif (Fin Q)) fun j => ind (j ∈ B.answered bx (r.1.view t r'.1.1.target) r'.2 ∧
        search bk r.1.key (r.1.tok t) ≠ none) := by
  simp only [Host.law_guesserMany, chance_eq, Host.runA, mean_bind]
  refine mean_congr _ fun r _ => mean_congr _ fun t _ => mean_congr _ fun r' _ => ?_
  by_cases h : r'.1.2 <;> simp [h, tell, Host.run_pure, ind_pos, ind_neg]

theorem standInMany_learns : chance (B.standInMany Q Q bx bk solve ν n N tell) (fun out => out.1 ≠ none) ≤
    mean (B.law (batch n)) fun r => mean (unif (Fin n)) fun t => mean (B.run (approach Q Q bx r.1 t (others t)) r.2) fun r' =>
      ind r'.1.2 * mean (unif (Fin Q)) fun j => mean (retry (B.branch Q Q bx bk solve ν r.1 r.2 t) N) fun found =>
        ind (j ∈ B.answered bx (r.1.view t r'.1.1.target) r'.2 ∧
          (found ≠ none ∨ ν < #(B.answered bx (r.1.view t r'.1.1.target) r'.2))) := by
  simp only [Host.standInMany, chance_eq, mean_bind']
  refine mean_mono _ fun r _ => mean_mono _ fun t _ => (mean_comm ..).le.trans (mean_mono _ fun r' _ => ?_)
  by_cases h : r'.1.2
  · simp only [if_pos h, ind_pos h, one_mul, mean_bind', tell, Host.run_pure, mean_pure]
    refine (mean_comm ..).le.trans (mean_mono _ fun j _ => mean_mono _ fun found _ => ind_mono fun hne => ?_)
    by_contra hn
    cases found <;> simp_all
  · simp [h, tell, Host.run_pure, ind_neg]

omit [NeZero Q] in
theorem retry_finds (p : PMF (Option β)) (h : mean p (fun o => ind (¬ o = none)) = 0) : ∀ o ∈ (retry p N).support, o = none := by
  have := (retry_some p (fun _ => True) N).trans (le_of_eq (mul_eq_zero_of_right _
    (le_zero_iff.1 ((mean_mono _ fun o _ => ind_mono (p' := ¬ o = none) (by rintro ⟨b, rfl, -⟩; simp)).trans h.le))))
  intro o ho
  have := (mean_ind_eq_zero _ _).1 (le_zero_iff.1 this) o ho
  cases o <;> simp_all

theorem branch_le (g : Batch m n) (s : B.σ) (a : Fin n) :
    mean (B.branch Q Q bx bk solve ν g s a) (fun o => ind (¬ o = none)) ≤ mean (unif (Fin n)) fun t =>
      mean (B.run (approach Q Q bx g t (before t a)) s) fun r =>
        ind (t ≠ a ∧ ν < #(B.answered bx (g.view a (r.1.1.other a)) r.2)) := by
  simp only [Host.branch, mean_bind', mean_pure']
  exact mean_mono _ fun t _ => mean_mono _ fun r _ => ind_mono fun h => by split_ifs at h with hc; exacts [⟨hc.1, hc.2.2⟩, absurd rfl h]
end Any

/-- **The bound is nearly met.** A host that answers only `ν` offers of the first token has no error (`errors_met`), and the
two runs differ by `ν/(n Q)`. -/
theorem tight_many {ν : ℕ} (hν : ν ≤ Q) (N : ℕ) (solve : Finset (Offer m × Pair) → Unknowns m ℚ) :
    let B := table (uniformTable m Q) (truly ((50 + 256 * m) * 4) fun a i => a ≠ 0 ∨ i < ν)
    (ν / Q / n : ℝ) ≤ statDist (B.law (guesserMany Q Q ((50 + 256 * m) * 4) 1100 n tell))
      (B.standInMany Q Q ((50 + 256 * m) * 4) 1100 solve ν n N tell) := by
  intro B
  have card : ∀ s ∈ (uniformTable m Q).support, #(B.answered ((50 + 256 * m) * 4) (s.view (0 : Fin n)) s) = ν := fun s hs => by
    rw [show B.answered _ (s.view (0 : Fin n)) s = ({i | i.val < ν} : Finset (Fin Q)) from
      Finset.ext fun i => (mem_truly _ (uniformTable_fits s hs)).trans (by simp), Fin.card_filter_val_lt, min_eq_right hν]
  have h : chance (B.standInMany Q Q ((50 + 256 * m) * 4) 1100 solve ν n N tell) (fun out => out.1 ≠ none) + ν / Q / n ≤
      chance (B.law (guesserMany Q Q ((50 + 256 * m) * 4) 1100 n tell)) fun out => out.1 ≠ none := by
    have e : (ν / Q / n : ℝ≥0∞) = mean (unif (Fin n)) fun t => ind (t = 0) * (ν / Q) := by
      rw [mean_mul_const, mean_ind_eq, unif_apply, Fintype.card_fin, mul_comm, div_eq_mul_inv (ν / Q : ℝ≥0∞)]
    refine (add_le_add (standInMany_learns ..) le_rfl).trans ?_
    rw [many_learns, law_batch, mean_map, mean_map, ← mean_add_const, e]
    refine mean_mono _ fun s hs => (mean_add ..).ge.trans (mean_mono _ fun t _ => ?_)
    have key : search 1100 (s.batch n).key ((s.batch n).tok t) = some s.1.k := (uniformTable_fits s hs).search 0
    rw [mean_table, mean_table, key]
    by_cases ht : t = 0
    · subst ht
      have all := sweep_all (uniformTable m Q) (yes := fun a i => a ≠ 0 ∨ i < ν) (uniformTable_fits s hs) (0 : Fin n)
        (others 0) fun a ha => ⟨mem_others.1 ha, fun _ => .inl fun e => mem_others.1 ha (Fin.ext e.symm)⟩
      have none' := retry_finds N _ (le_zero_iff.1 ((branch_le B ((50 + 256 * m) * 4) 1100 ν solve (s.batch n) s 0).trans
        (mean_le _ fun t _ => (mean_table ..).trans_le (mean_le _ fun r _ => (ind_neg fun h => by
          have h2 := h.2
          rw [view_rows _ h.1] at h2
          exact (card s hs).not_gt h2).le))))
      rw [all, all, le_zero_iff.1 (mean_le _ fun j _ => mean_le _ fun o ho =>
        (ind_neg fun h => h.2.elim (· (none' o ho)) (card s hs).not_gt).le), mul_zero, zero_add, ind_pos rfl, one_mul,
        ind_pos trivial, one_mul, mean_unif, Fintype.card_fin, ← card s hs]
      refine ENNReal.div_le_div_right (le_of_eq ?_) _
      simp [ind]
      rfl
    · rw [ind_neg ht, zero_mul, add_zero]
      exact mean_mono _ fun r _ => mul_le_mul_right (mean_mono _ fun j _ => mean_le _ fun o _ =>
        ind_mono fun h => ⟨h.1, Option.some_ne_none _⟩) _
  have h2 := ENNReal.toReal_mono (chance_ne_top _ _) h
  rw [ENNReal.toReal_add (chance_ne_top _ _) (by simp [NeZero.ne n, NeZero.ne Q, ENNReal.div_eq_top])] at h2
  have := gap_le (B.law (guesserMany Q Q ((50 + 256 * m) * 4) 1100 n tell)) _ (fun out => out.1 ≠ none) (chance_ne_top _ _)
    le_rfl (le_refl (chance (B.standInMany Q Q ((50 + 256 * m) * 4) 1100 solve ν n N tell) _))
  simp only [ENNReal.toReal_div, ENNReal.toReal_natCast] at h2
  linarith
end LowerBounds.Reductions.Guess
