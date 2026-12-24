import LowerBounds.Reductions.Proof.GuessSweep
/-! # The loss on many tokens -/
noncomputable section
namespace LowerBounds.Reductions.Guess
open Common Classical Finset Function
open scoped ENNReal
variable {m n : ℕ} {X α β : Type} {Y : X → Type}

namespace Host
variable (B : Host m Y) (Q P : ℕ) [NeZero n] [NeZero Q] [NeZero P] (bx bk : ℕ)
  (solve : Finset (Offer m × Pair) → Unknowns m ℚ) (ν : ℕ) (rest : Key → Option Pair → Adversary m Y α)

omit [NeZero n] [NeZero Q] in
theorem mean_approach (g : Batch m n) (t : Fin n) (l : List (Fin n)) (s : B.σ)
    (φ : (Offers m n Q P × Prop) × B.σ → ℝ≥0∞) : mean (B.run (approach Q P bx g t l) s) φ =
      mean (B.run (offers Q P t) s) fun r => mean (B.run (sweep bx g r.1.other l) r.2) fun r' => φ ((r.1, r'.1), r'.2) := by
  simp only [approach, run_seq, run_pure, mean_bind, mean_pure]

omit [NeZero n] [NeZero Q] in
theorem mean_atTarget (t : Fin n) (φ : (View m Q × Prop) × B.σ → ℝ≥0∞) : mean (B.atTarget Q P bx t) φ =
    mean (B.law (batch n)) fun r => mean (B.run (approach Q P bx r.1 t (others t)) r.2) fun r' =>
      φ ((r.1.view t r'.1.1.target, r'.1.2), r'.2) := by
  simp only [atTarget, law_seq, run_seq, run_pure, mean_bind, mean_pure]

omit [NeZero n] [NeZero Q] in
theorem mean_atOther (t a : Fin n) (φ : (View m P × Prop) × B.σ → ℝ≥0∞) : mean (B.atOther Q P bx t a) φ =
    mean (B.law (batch n)) fun r => mean (B.run (approach Q P bx r.1 t (before t a)) r.2) fun r' =>
      φ ((r.1.view a (r'.1.1.other a), r'.1.2), r'.2) := by
  simp only [atOther, law_seq, run_seq, run_pure, mean_bind, mean_pure]

/-- The adversary's run from the state after the last token, with the target `t`. -/
def runA (g : Batch m n) (s₀ : B.σ) (t : Fin n) : PMF (α × B.σ) :=
  (B.run (approach Q P bx g t (others t)) s₀).bind fun r => if r.1.2 then (unif (Fin Q)).bind fun j =>
    B.run (rest g.key (if j ∈ B.answered bx (g.view t r.1.1.target) r.2 then search bk g.key (g.tok t) else none))
      (B.step (.request t j) r.2).2 else B.run (rest g.key none) r.2

theorem law_guesserMany : B.law (guesserMany Q P bx bk n rest) =
    (B.law (batch n)).bind fun r => (unif (Fin n)).bind fun t => B.runA Q P bx bk rest r.1 r.2 t := by
  simp only [guesserMany, law_seq, run_sample]
  simp only [run_seq, runA, mem_answered]
  refine congrArg _ (funext fun r => congrArg _ (funext fun t => congrArg _ (funext fun r' => ?_)))
  split_ifs
  · simp only [run_sample, run_request]; rfl
  · rfl

/-- More than `ν` offers have valid answers, and the solver misses what the search finds. -/
def Misses {Q : ℕ} (v : View m Q) (s : B.σ) : Prop :=
  ν < #(B.answered bx v s) ∧ B.extract solve bx bk v s ≠ search bk v.key v.tok

variable (g : Batch m n) (s₀ : B.σ)
/-- The chance, with the target `t`, to reach `a` with more than `ν` valid answers. -/
def big (a t : Fin n) : ℝ≥0∞ := mean (B.run (offers Q P t) s₀) fun r => B.reach bx g r.1.other a (others t) r.2 fun s =>
  ind (ν < #(B.answered bx (g.view a (r.1.other a)) s))
/-- The chance, with the target `t`, that all other tokens pass and the request falls among at most `ν` offers. -/
def lucky (t : Fin n) : ℝ≥0∞ := mean (B.run (approach Q P bx g t (others t)) s₀) fun r => ind r.1.2 * mean (unif (Fin Q))
  fun j => ind (j ∈ B.answered bx (g.view t r.1.1.target) r.2 ∧ #(B.answered bx (g.view t r.1.1.target) r.2) ≤ ν)

omit [NeZero Q] in
theorem branch_finds (a : Fin n) : mean (B.branch Q P bx bk solve ν g s₀ a) (fun o => ind (¬ o = none)) =
    mean (unif (Fin n)) (B.big Q P bx ν g s₀ a) := by
  simp only [branch, mean_bind', mean_pure', mean_approach]
  refine mean_congr _ fun t _ => mean_congr _ fun r _ => ?_
  rw [reach, pass, ← mean_mul]
  refine mean_congr _ fun r' _ => ?_
  rw [← ind_and, ← ind_and, mem_others]
  exact ind_congr (by simp)

omit [NeZero Q] in
theorem branch_wrong (a : Fin n) :
    mean (B.branch Q P bx bk solve ν g s₀ a) (fun o => ind (∃ b, o = some b ∧ b ≠ search bk g.key (g.tok a))) ≤
      mean (unif (Fin n)) fun t => ind (t ≠ a) * mean (B.run (approach Q P bx g t (before t a)) s₀) fun r =>
        ind (r.1.2 ∧ B.Misses bx bk solve ν (g.view a (r.1.1.other a)) r.2) := by
  simp only [branch, mean_bind', mean_pure', ← mean_mul, ← ind_and]
  refine mean_mono _ fun t _ => mean_mono _ fun r _ => ind_mono ?_
  rintro ⟨b, hb, hw⟩
  split_ifs at hb with h
  exact ⟨h.1, h.2.1, h.2.2, Option.some.inj hb ▸ hw⟩

theorem per_target (N : ℕ) (t : Fin n) : excess (B.runA Q P bx bk rest g s₀ t)
    ((retry (B.branch Q P bx bk solve ν g s₀ t) N).bind fun found => (B.run (approach Q P bx g t (others t)) s₀).bind fun r =>
      if r.1.2 then (unif (Fin Q)).bind fun j => B.run (rest g.key (if j ∈ B.answered bx (g.view t r.1.1.target) r.2 then
        found.getD (if ν < #(B.answered bx (g.view t r.1.1.target) r.2) then
          B.extract solve bx bk (g.view t r.1.1.target) r.2 else none) else none)) (B.step (.request t j) r.2).2
      else B.run (rest g.key none) r.2) ≤
    N * mean (B.branch Q P bx bk solve ν g s₀ t) (fun o => ind (∃ b, o = some b ∧ b ≠ search bk g.key (g.tok t))) +
      mean (B.branch Q P bx bk solve ν g s₀ t) (fun o => ind (o = none)) ^ N * B.lucky Q P bx ν g s₀ t +
      mean (B.run (approach Q P bx g t (others t)) s₀) fun r =>
        ind (r.1.2 ∧ B.Misses bx bk solve ν (g.view t r.1.1.target) r.2) := by
  rw [← PMF.bind_const (retry (B.branch Q P bx bk solve ν g s₀ t) N) (B.runA Q P bx bk rest g s₀ t), ← retry_none,
    ← mean_mul_const]
  refine (excess_bind_right _ _ _).trans (le_trans ?_ (add_le_add (add_le_add (retry_some _ _ N) le_rfl) le_rfl))
  rw [← mean_add, ← mean_add_const]
  refine mean_mono _ fun found _ => (excess_bind_right _ _ _).trans ?_
  rw [lucky, ← mean_mul, add_assoc, ← mean_add, add_comm, ← mean_add_const]
  refine mean_mono _ fun r _ => ?_
  by_cases hok : r.1.2
  · rw [if_pos hok, if_pos hok, ind_pos hok, one_mul, ← mean_mul, ← mean_add_const, ← mean_add_const]
    refine (excess_bind_right _ _ _).trans (mean_mono _ fun j _ => ?_)
    rw [← ind_and]
    refine (excess_le_ind (fun o => B.run (rest g.key o) (B.step (.request t j) r.2).2) _ _).trans
      ((ind_mono fun hne => ?_).trans ((ind_or_le _ _).trans (add_le_add (ind_or_le _ _) le_rfl)))
    by_cases hj : j ∈ B.answered bx (g.view t r.1.1.target) r.2
    · rw [if_pos hj, if_pos hj] at hne
      cases found with
      | some b => exact .inr ⟨b, rfl, Ne.symm hne⟩
      | none =>
        by_cases hc : ν < #(B.answered bx (g.view t r.1.1.target) r.2)
        · rw [if_pos hc] at hne
          exact .inl (.inr ⟨hok, hc, Ne.symm hne⟩)
        · exact .inl (.inl ⟨rfl, hj, not_lt.1 hc⟩)
    · rw [if_neg hj, if_neg hj] at hne
      exact absurd rfl hne
  · simp [if_neg hok]

omit [NeZero n] in
theorem lucky_le_one (t : Fin n) : B.lucky Q P bx ν g s₀ t ≤ 1 :=
  mean_le_one _ fun _ => mul_le_one' (ind_le_one _) (mean_ind_le_one _ _)

omit [NeZero n] in
theorem lucky_le (hP : P = 2 * ν) (hQ : ν ≤ Q) {T : Finset (Fin n)} {t : Fin n} (ht : t ∈ T) :
    B.lucky Q P bx ν g s₀ t ≤ ν / Q * (1 / 2) ^ (#T - 1) + ∑ a ∈ T, B.big Q P bx ν g s₀ a t := by
  have hc : (ν / Q : ℝ≥0∞) ≤ 1 := ENNReal.div_le_of_le_mul (by rw [one_mul]; exact_mod_cast hQ)
  calc _ ≤ mean (B.run (approach Q P bx g t (others t)) s₀) fun r => ν / Q * (ind r.1.2 * 1) := mean_mono _ fun r _ => by
        rw [mul_one, mul_comm]; exact mul_le_mul_left (few_hit _ _) _
    _ ≤ _ := by
        rw [mean_approach]
        simp only [mean_mul, big, ← mean_sum]
        rw [← mean_mul, add_comm, ← mean_add_const]
        refine mean_mono _ fun r _ => (mul_le_mul_right (B.pass_le bx g r.1.other hP T _ (others_nodup t) r.2) _).trans ?_
        rw [others_count ht, mul_add, add_comm]
        exact add_le_add (mul_le_of_le_one_left' hc) le_rfl

/-- Over a uniform target, `M` seldom finds no branch while the request falls among few offers. -/
theorem no_branch (hP : P = 2 * ν) (hQ : ν ≤ Q) (N : ℕ) (φ : ℝ≥0∞) :
    (mean (unif (Fin n)) fun t => mean (B.branch Q P bx bk solve ν g s₀ t) (fun o => ind (o = none)) ^ N *
      B.lucky Q P bx ν g s₀ t) ≤ (1 - φ) ^ N + ν / Q / n + n * φ := by
  let T : Finset (Fin n) := {a | mean (unif (Fin n)) (B.big Q P bx ν g s₀ a) < φ}
  calc _ ≤ mean (unif (Fin n)) fun t => (1 - φ) ^ N + ind (t ∈ T) * (ν / Q * (1 / 2) ^ (#T - 1)) +
        ∑ a ∈ T, B.big Q P bx ν g s₀ a t := mean_mono _ fun t _ => by
        by_cases ht : t ∈ T
        · rw [ind_pos ht, one_mul, add_assoc]
          exact le_add_left ((mul_le_of_le_one_left' (pow_le_one' (mean_ind_le_one _ _) _)).trans
            (B.lucky_le Q P bx ν g s₀ hP hQ ht))
        · have h1 : φ ≤ mean (B.branch Q P bx bk solve ν g s₀ t) fun o => ind (¬ o = none) := by
            rw [branch_finds]; simpa [T] using ht
          refine le_add_right (le_add_right ((mul_le_of_le_one_right' (B.lucky_le_one Q P bx ν g s₀ t)).trans ?_))
          refine pow_le_pow_left' (ENNReal.le_sub_of_add_le_right (ne_top_of_le_ne_top (mean_ind_ne_top _ _) h1) ?_) N
          exact (add_le_add le_rfl h1).trans (mean_ind_add_not _ _).le
    _ ≤ _ := by
        rw [mean_add, mean_add, mean_const, mean_mul_const, mean_sum]
        refine add_le_add (add_le_add le_rfl ?_) ((sum_le_card_nsmul _ _ φ fun a ha => (mem_filter.1 ha).2.le).trans ?_)
        · calc _ ≤ (#T : ℝ≥0∞) / n * (ν / Q * (1 / 2) ^ (#T - 1)) := mul_le_mul_left (unif_mem_le T le_rfl) _
            _ = ν / Q / n * (#T * (1 / 2) ^ (#T - 1)) := by
                rw [div_eq_mul_inv (#T : ℝ≥0∞), div_eq_mul_inv (ν / Q : ℝ≥0∞)]; ac_rfl
            _ ≤ _ := mul_le_of_le_one_right' (count_halves _)
        · rw [nsmul_eq_mul]
          gcongr
          simpa using card_le_univ T

omit [NeZero Q] in
/-- The solver misses only on a crowded hyperplane or on two nonces. -/
theorem misses_le {solve : Finset (Offer m × Pair) → Unknowns m ℚ} (hs : IsSolver solve) (hm : 1 ≤ m) (hQ : Q ≤ 2 ^ 199)
    (p : PMF ((View m Q × Prop) × B.σ)) {εst εkf : ℝ} (h1 : statDist (p.map (·.1.1.offer)) (ideal m Q) ≤ εst)
    (h2 : (chance p fun r => r.1.2 ∧ ¬ B.OneNonce bx bk r.1.1 r.2).toReal ≤ εkf) :
    mean p (fun r => ind (r.1.2 ∧ B.Misses bx bk solve (5 * m + 10) r.1.1 r.2)) ≤ .ofReal (εst + εkf + 1 / 2 ^ 200) := by
  have h3 := crowded_le (p.map (·.1.1.offer)) hm hQ
  rw [chance_eq, mean_map, ← chance_eq] at h3
  refine (mean_mono _ (g' := fun r => ind (Crowded (5 * m + 10) r.1.1.offer) + ind (r.1.2 ∧ ¬ B.OneNonce bx bk r.1.1 r.2))
    fun r _ => (ind_mono fun h => ?_).trans (ind_or_le _ _)).trans ?_
  · by_contra hn
    push Not at hn
    exact h.2.2 (B.extract_eq hs hn.1 (hn.2 h.1) h.2.1)
  · rw [mean_add, ← chance_eq, ← chance_eq, ← ENNReal.ofReal_toReal (chance_ne_top p _),
      ← ENNReal.ofReal_toReal (chance_ne_top p fun r => r.1.2 ∧ _),
      ← ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg]
    exact ENNReal.ofReal_le_ofReal (by linarith)
end Host

theorem miss_all {n Q N : ℕ} [NeZero n] [NeZero Q] (hN : (n : ℝ) ^ 2 * Q * Real.log (n * Q) ≤ N) :
    (1 - ENNReal.ofReal (1 / (n ^ 2 * Q))) ^ N ≤ .ofReal (1 / (n * Q)) := by
  have hn : (0 : ℝ) < n := by exact_mod_cast NeZero.pos n
  have hQ : (0 : ℝ) < Q := by exact_mod_cast NeZero.pos Q
  set x : ℝ := 1 / (n ^ 2 * Q) with hx
  have h1 : 1 - ENNReal.ofReal x ≤ .ofReal (Real.exp (-x)) := by
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by linarith [Real.add_one_le_exp (-x)])
  refine (pow_le_pow_left' h1 N).trans ?_
  rw [← ENNReal.ofReal_pow (Real.exp_pos _).le, ← Real.exp_nat_mul, one_div, ← Real.exp_log (show (0 : ℝ) < n * Q by positivity),
    ← Real.exp_neg]
  refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
  have : Real.log (n * Q) ≤ N * x := by rw [hx, mul_one_div, le_div_iff₀ (by positivity)]; linarith
  linarith

theorem lossOnTokens : LossOnTokens := fun m n Q P bx bk N _ _ _ X α Y B rest solve εst εkf hs hm hν hQ hP hN hE => by
  have hn : (0 : ℝ) < n := by exact_mod_cast NeZero.pos n
  have hQ0 : (0 : ℝ) < Q := by exact_mod_cast NeZero.pos Q
  have hst : 0 ≤ εst := (statDist_nonneg _ _).trans (hE.nearTarget 0)
  have hkf : 0 ≤ εkf := ENNReal.toReal_nonneg.trans (hE.nonceTarget 0)
  have hQ' : Q ≤ 2 ^ 199 := hQ.trans (Nat.pow_le_pow_right two_pos (by norm_num))
  have hP' : P ≤ 2 ^ 199 := by rw [hP, pow_succ']; exact Nat.mul_le_mul_left 2 (hν.trans hQ)
  set δ : ℝ≥0∞ := .ofReal (εst + εkf + 1 / 2 ^ 200) with hδ
  have h1 : ∀ a : Fin n, (mean (B.law (batch n)) fun r => mean (B.branch Q P bx bk solve (5 * m + 10) r.1 r.2 a)
      fun o => ind (∃ b, o = some b ∧ b ≠ search bk r.1.key (r.1.tok a))) ≤ δ := fun a => by
    refine (mean_mono _ fun r _ => B.branch_wrong Q P bx bk solve _ r.1 r.2 a).trans ?_
    rw [mean_comm]
    refine mean_le _ fun t _ => ?_
    by_cases h : t = a
    · simp [h, ind]
    · simp only [ind_pos h, one_mul]
      exact (B.mean_atOther Q P bx t a _).ge.trans (B.misses_le P bx bk hs hm hP' _ (hE.nearOther t a h) (hE.nonceOther t a h))
  have h2 : ∀ t : Fin n, (mean (B.law (batch n)) fun r => mean (B.run (approach Q P bx r.1 t (others t)) r.2) fun r' =>
      ind (r'.1.2 ∧ B.Misses bx bk solve (5 * m + 10) (r.1.view t r'.1.1.target) r'.2)) ≤ δ := fun t =>
    (B.mean_atTarget Q P bx t _).ge.trans (B.misses_le Q bx bk hs hm hQ' _ (hE.nearTarget t) (hE.nonceTarget t))
  have h : excess (B.law (guesserMany Q P bx bk n rest)) (B.standInMany Q P bx bk solve (5 * m + 10) n N rest) ≤
      N * δ + ((1 - .ofReal (1 / (n ^ 2 * Q))) ^ N + (5 * m + 10 : ℕ) / Q / n + n * .ofReal (1 / (n ^ 2 * Q))) + δ := by
    rw [B.law_guesserMany]
    refine (excess_bind_right _ _ _).trans ((mean_mono _ fun r _ => (excess_bind_right _ _ _).trans
      (mean_mono _ fun t _ => B.per_target Q P bx bk solve (5 * m + 10) rest r.1 r.2 N t)).trans ?_)
    simp only [mean_add, mean_mul]
    refine add_le_add (add_le_add (mul_le_mul_right ?_ _) (mean_le _ fun r _ => B.no_branch Q P bx bk solve _ r.1 r.2 hP hν N _)) ?_
    · rw [mean_comm]; exact mean_le _ fun t _ => h1 t
    · rw [mean_comm]; exact mean_le _ fun t _ => h2 t
  refine (statDist_le_iff (by positivity)).2 (h.trans ((add_le_add (add_le_add le_rfl
    (add_le_add (add_le_add (miss_all hN) le_rfl) le_rfl)) le_rfl).trans (le_of_eq ?_)))
  rw [hδ, ← ENNReal.ofReal_natCast N, ← ENNReal.ofReal_natCast n, ← ENNReal.ofReal_natCast Q, ← ENNReal.ofReal_natCast (5 * m + 10),
    ← ENNReal.ofReal_div_of_pos hQ0, ← ENNReal.ofReal_div_of_pos hn, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  push_cast
  generalize (εst + εkf + 1 / 2 ^ 200 : ℝ) = e
  field_simp
  ring

theorem guesserManyForges : GuesserManyForges := fun m n Q P bx bk _ _ _ X α Y H rest forged ε h => by
  rw [H.law_guesserMany, chance_eq, mean_bind]
  simp only [mean_bind]
  rw [mean_comm]
  refine mean_le _ fun t _ => ?_
  have h1 : (mean (H.law (batch n)) fun r => mean (H.runA Q P bx bk rest r.1 r.2 t) fun out => ind (¬ forged out)) =
      mean (H.atTarget Q P bx t) fun r => mean (if r.1.2 then (unif (Fin Q)).bind fun j => H.run (rest r.1.1.key
        (if j ∈ H.answered bx r.1.1 r.2 then search bk r.1.1.key r.1.1.tok else none)) (H.step (.request t j) r.2).2
        else H.run (rest r.1.1.key none) r.2) fun out => ind (¬ forged out) := by
    rw [H.mean_atTarget]
    simp only [Host.runA, mean_bind]
    rfl
  have h2 : mean (H.atTarget Q P bx t) (fun r => ind (¬ r.1.2)) ≤ ∑ a ∈ univ.erase t, ε := by
    rw [H.mean_atTarget]
    simp only [H.mean_approach]
    refine (mean_mono _ fun r _ => mean_mono _ fun r' _ => H.stop_le bx r.1 r'.1.other _ (others_nodup t) r'.2).trans ?_
    simp only [mean_sum]
    rw [← add_sum_erase _ _ (mem_univ t)]
    refine (add_le_add (le_of_eq ?_) (sum_le_sum fun a ha => ?_)).trans (zero_add _).le
    · simp [Host.reach, mem_others, ind]
    · have hta : t ≠ a := (ne_of_mem_erase ha).symm
      refine le_trans (le_of_eq ?_) (mean_le (unif (Fin P)) fun i _ => (chance_eq _ _).ge.trans (h.other t a i hta))
      rw [← mean_comm, H.mean_atOther]
      simp only [H.mean_approach, Host.reach, Host.pass, ind_pos (mem_others.2 hta), one_mul, ind_and, mean_mul, before]
  rw [h1]
  calc _ ≤ mean (H.atTarget Q P bx t) fun r => ind (¬ r.1.2) +
        mean (unif (Fin Q)) fun j => ind (r.1.2 ∧ j ∉ H.answered bx r.1.1 r.2) := mean_mono _ fun r hr => by
        split_ifs with hok
        · rw [mean_bind]
          refine le_add_left (mean_mono _ fun j _ => ?_)
          by_cases hj : j ∈ H.answered bx r.1.1 r.2
          · obtain ⟨R, hR⟩ := (h.signs t r hr).1.choose_spec
            rw [if_pos hj, search, dif_pos (h.signs t r hr).1]
            exact mean_le _ fun out ho => by rw [ind_neg (not_not.2 ((h.signs t r hr).2 j R _ hR out ho))]; exact zero_le
          · rw [ind_pos (And.intro hok hj)]; exact mean_ind_le_one _ _
        · exact (mean_ind_le_one _ _).trans (ind_pos hok ▸ le_self_add)
    _ ≤ ∑ a ∈ univ.erase t, ε + ε := by
        rw [mean_add, mean_comm]
        exact add_le_add h2 (mean_le _ fun j _ => (chance_eq _ _).ge.trans (h.target t j))
    _ = _ := by rw [sum_erase_add _ (fun _ => ε) (mem_univ t), sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]

theorem lossFactorMany : LossFactorMany :=
    fun m n Q P bx bk N _ _ _ X α ι _ Y H B rest solve forged wins base F εst εkf ε ε₀ hs hm hν hQ hP hN hE hε hF hH hB => by
  have h3 := guesserManyForges m n Q P bx bk X α Y H rest forged _ hH
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg n)] at h3
  have h3 := ENNReal.toReal_le_of_le_ofReal (by positivity) h3
  have h4 := congrArg ENNReal.toReal (event_compl (H.law (guesserMany Q P bx bk n rest)) {a | forged a})
  rw [ENNReal.toReal_add (event_ne_top _ _) (event_ne_top _ _), ENNReal.toReal_one] at h4
  have h5 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => mul_le_mul_of_nonneg_left (advantage_le
    (lossOnTokens m n Q P bx bk N X α Y (B i) rest solve εst εkf hs hm hν hQ hP hN (hE i)) (wins i) (base i)) (hF i)
  refine le_trans ?_ h5
  unfold chance at *
  rw [Set.compl_ofPred] at h4
  linarith
end LowerBounds.Reductions.Guess
