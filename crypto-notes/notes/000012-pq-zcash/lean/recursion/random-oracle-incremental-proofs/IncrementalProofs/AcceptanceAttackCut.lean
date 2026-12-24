import IncrementalProofs.KLBudgetSwap
/-! Message compression, a column as a tree, the budget of the process, the constants. -/
open Classical
set_option linter.unusedSectionVars false
namespace IncrementalProofs
open Law Real
variable {W R A Y H I : Type} [Fintype W] [Fintype R] [Fintype A] [Fintype Y] [Nonempty Y] [Fintype H]
  [Fintype I] [Nonempty I]

theorem compress1 {P u : A → ℝ} (p0 : ∀ a, 0 ≤ P a) (p1 : ∑ a, P a = 1) (ac : ∀ a, 0 < P a → 0 < u a)
    (dec : Y → A) (hd : ∀ a, (unif Y).pr (fun y => dec y = a) = u a) (φ : A → ℝ) (h0 : ∀ a, 0 ≤ φ a)
    (h1 : ∀ a, φ a ≤ 1) {ν : Law H} {h : H → I → Y} (hw : TW ν h 2) {δ κ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hκ : 0 < κ) (hI : 1 ≤ δ * (Fintype.card I * (2:ℝ) ^ (-(κ + 1) / δ))) :
    ∑ a, P a * φ a - 2 * δ - klb P u / κ
      ≤ ∑ η, ν.w η * Finset.univ.sup' Finset.univ_nonempty fun i => φ (dec (h η i)) := by
  have u0 : ∀ a, 0 ≤ u a := fun a => hd a ▸ pr_nonneg _ _
  have u1 : ∑ a, u a = 1 := by simp only [← hd]; exact sum_pr _ _
  have g := div_nonneg (gibbs p0 u0 ac (by rw [p1, u1])) hκ.le
  have m1 : ∑ a, P a * φ a ≤ 1 := p1 ▸ Finset.sum_le_sum fun a _ => mul_le_of_le_one_right (p0 a) (h1 a)
  have s0 : ∀ η, 0 ≤ Finset.univ.sup' Finset.univ_nonempty fun i => φ (dec (h η i)) := fun η =>
    (h0 _).trans (Finset.le_sup' (fun i => φ (dec (h η i))) (Finset.mem_univ (Classical.arbitrary I)))
  by_cases hk : klb P u ≤ κ
  · have mb := mass_bound p0 u0 ac p1 u1 _ hδ (near_mean p0 p1 φ h0 h1 hδ1) hk
    generalize ∑ a, P a * φ a = m at *
    have e : ∑ a ∈ Finset.univ.filter (fun a => m - δ ≤ φ a), u a =
        (Finset.univ.filter fun y => m - δ ≤ φ (dec y)).card / Fintype.card Y := by
      have := (unif Y).sum_push dec fun a => if m - δ ≤ φ a then 1 else 0
      simp only [hd, mul_ite, mul_one, mul_zero, ← Finset.sum_filter] at this
      rw [← this]; simp [unif, div_eq_mul_inv]
    have ms := hw.miss (Finset.univ.filter fun y => m - δ ≤ φ (dec y)) (δ := δ)
      (hI.trans (by rw [← e]; gcongr))
    have : (m - δ) - ν.pr (fun η => ∀ i, h η i ∉ Finset.univ.filter fun y => m - δ ≤ φ (dec y))
        ≤ ∑ η, ν.w η * Finset.univ.sup' Finset.univ_nonempty fun i => φ (dec (h η i)) := by
      refine le_trans (sub_le_sub_right (b := ∑ η, ν.w η * (m - δ))
        (by rw [← Finset.sum_mul, ν.one, one_mul]) _) ?_
      rw [pr, ← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun η _ => ?_
      have := ν.nn η; have := s0 η
      split_ifs with q
      · nlinarith
      · push Not at q
        obtain ⟨i, hi⟩ := q
        have := (Finset.mem_filter.1 hi).2.trans
          (Finset.le_sup' (fun i => φ (dec (h η i))) (Finset.mem_univ i))
        nlinarith
    linarith
  · have : 1 ≤ klb P u / κ := by rw [le_div_iff₀ hκ]; linarith
    have := Finset.sum_nonneg (s := Finset.univ) fun η _ => mul_nonneg (ν.nn η) (s0 η)
    linarith

/-- message compression: mean KL ≤ κδ' (in use: δ' = δ, κδ = 2(p+1)), |i| ≥ (κ+1)/δ + lg(1/δ): three losses δ -/
theorem compress (μ : Law W) (r : W → R) (X : W → A) (u : R → A → ℝ) (up : ∀ w, 0 < u (r w) (X w))
    (dec : R → Y → A) (hd : ∀ ρ a, (unif Y).pr (fun y => dec ρ y = a) = u ρ a) (φ : R × A → ℝ)
    (h0 : ∀ a, 0 ≤ φ a) (h1 : ∀ a, φ a ≤ 1) {ν : Law H} {h : H → I → Y} (hw : TW ν h 2) {δ κ : ℝ}
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hκ : 0 < κ) (hI : 1 ≤ δ * (Fintype.card I * (2:ℝ) ^ (-(κ + 1) / δ)))
    {δ' : ℝ} (hk : mKL μ r X u ≤ κ * δ') :
    ∑ w, μ.w w * φ (r w, X w) - (2 * δ + δ') ≤ ∑ w, μ.w w *
      ∑ η, ν.w η * Finset.univ.sup' Finset.univ_nonempty fun i => φ (r w, dec (r w) (h η i)) := by
  have mar : ∀ ρ, ∑ a, μ.pr (fun w => (r w, X w) = (ρ, a)) = μ.pr (fun w => r w = ρ) := fun ρ => by
    rw [μ.pr_part X (fun w => r w = ρ)]; simp only [Prod.mk.injEq, and_comm]
  have hk' : mKL μ r X u / κ ≤ δ' := by rw [div_le_iff₀ hκ]; linarith
  suffices ∑ w, μ.w w * φ (r w, X w) - 1 * (2 * δ) - mKL μ r X u / κ ≤ _ from le_trans (by linarith) this
  rw [μ.sum_push _ φ, μ.sum_push r fun ρ => ∑ η, ν.w η *
    Finset.univ.sup' Finset.univ_nonempty fun i => φ (ρ, dec ρ (h η i)), mKL, klb, Fintype.sum_prod_type,
    Fintype.sum_prod_type, ← μ.sum_pr r, Finset.sum_mul, Finset.sum_div, ← Finset.sum_sub_distrib,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun ρ _ => ?_
  rcases (μ.pr_nonneg fun w => r w = ρ).eq_or_lt with e | e
  · have : ∀ a, μ.pr (fun w => (r w, X w) = (ρ, a)) = 0 := fun a =>
      le_antisymm (e ▸ μ.pr_mono fun _ q => (Prod.mk.inj q).1) (μ.pr_nonneg _)
    simp only [this, ← e]; simp
  · have := mul_le_mul_of_nonneg_left (compress1
      (P := fun a => μ.pr (fun w => (r w, X w) = (ρ, a)) / μ.pr fun w => r w = ρ)
      (fun a => div_nonneg (μ.pr_nonneg _) e.le) (by rw [← Finset.sum_div, mar, div_self e.ne'])
      (fun a q => (mul_pos_iff_of_pos_left e).1 (mKL_ac μ up (ρ, a) ((div_pos_iff_of_pos_right e).1 q)))
      (dec ρ) (hd ρ) (fun a => φ (ρ, a)) (fun _ => h0 _) (fun _ => h1 _) hw hδ hδ1 hκ hI) e.le
    refine le_trans (le_of_eq ?_) this
    simp only [klb, div_div, div_mul_eq_mul_div, ← Finset.sum_div]
    field_simp

variable {D Ω α Z Vc : Type} [Fintype D] [Fintype Ω] [Nonempty Ω] [Fintype Vc] {O : W → D → Ω}
namespace Rev
variable (μ : Law W) (s : Rev O R) (T : R → Loc D Ω α) (glue : R → Loc D Ω Z)
  (V : R → Z → Vc → Loc D Ω Prop) (β : Law Vc)
/-- column a* as a tree; result: V accepts and misses the table τ -/
noncomputable def col (y : (R × (D → Option Ω)) × Vc) : Loc D Ω Prop :=
  (glue y.1.1).bind fun z => ⟨fun o => (V y.1.1 z y.2).run o ∧
      ∀ x ∈ (V y.1.1 z y.2).pts o, x ∉ (s.run T).tab y.1 \ s.tab y.1.1, (V y.1.1 z y.2).pts,
    fun o o' e => by have := (V y.1.1 z y.2).loc o o' e; rw [this.1, this.2]; exact ⟨rfl, rfl⟩⟩

end Rev

/-- the budget: Φ_0 ≤ S(p+1); a step is a row (gain p+1, spends row i) with probability 1/M, else
spends att i (Phi_mix, Phi_proof, Phi_run).  Means over the cut: 2(p+1), 2δ², < 2.1δ². -/
theorem budget {S M p : ℕ} {δ : ℝ} (hδ : 0 < δ) (h5 : δ < 1/5) (hM : (p + 1) / δ ^ 2 ≤ M) (hS : 0 < S)
    (Φ row att : ℕ → ℝ) (h0 : Φ 0 ≤ S * (p + 1)) (hn : 0 ≤ Φ (S * M)) (r0 : ∀ i, 0 ≤ row i)
    (a0 : ∀ i, 0 ≤ att i)
    (st : ∀ i, Φ (i+1) ≤ 1 / M * (Φ i + (p + 1) - row i) + (1 - 1 / M) * (Φ i - att i)) :
    (∑ i ∈ Finset.range (S * M), row i) / (S * M) ≤ 2 * (p + 1) ∧
    (∑ i ∈ Finset.range (S * M), row i) / (S * M) / M ≤ 2 * δ ^ 2 ∧
    (∑ i ∈ Finset.range (S * M), att i) / (S * M) < 2.1 * δ ^ 2 := by
  rw [div_le_iff₀ (by positivity)] at hM
  have p0 : (0:ℝ) ≤ p := Nat.cast_nonneg p
  have d2 : δ ^ 2 < 1/25 := by nlinarith
  have M25 : (25:ℝ) < M := by by_contra h; nlinarith [sq_nonneg δ]
  have M0 : (0:ℝ) < M := by linarith
  have S0 : (0:ℝ) < S := by exact_mod_cast hS
  have tel : ∀ n, M * Φ n + ∑ i ∈ Finset.range n, row i + (M - 1) * ∑ i ∈ Finset.range n, att i
      ≤ M * Φ 0 + n * (p + 1) := by
    intro n; induction n with
    | zero => simp
    | succ n ih =>
      have := mul_le_mul_of_nonneg_left (st n) M0.le
      rw [show (M:ℝ) * (1 / M * (Φ n + (p + 1) - row n) + (1 - 1 / M) * (Φ n - att n))
        = Φ n + (p + 1) - row n + (M - 1) * (Φ n - att n) by field_simp] at this
      rw [Finset.sum_range_succ, Finset.sum_range_succ]; push_cast; linarith
  have t := tel (S * M)
  have R0 := Finset.sum_nonneg (s := Finset.range (S * M)) fun i _ => r0 i
  have A0 := Finset.sum_nonneg (s := Finset.range (S * M)) fun i _ => a0 i
  push_cast at t
  generalize ∑ i ∈ Finset.range (S * M), row i = r at *
  generalize ∑ i ∈ Finset.range (S * M), att i = a at *
  have t2 : r + (M - 1) * a ≤ 2 * (p + 1) * (S * M) := by
    nlinarith [mul_nonneg M0.le hn, mul_le_mul_of_nonneg_left h0 M0.le]
  have q1 : r / (S * M) ≤ 2 * (p + 1) := by
    rw [div_le_iff₀ (by positivity)]; nlinarith
  refine ⟨q1, by rw [div_le_iff₀ M0]; linarith, ?_⟩
  have q2 : a / (S * M) * (M - 1) ≤ 2 * (p + 1) := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; linarith
  by_contra h
  have := mul_le_mul_of_nonneg_right (not_lt.1 h) (show (0:ℝ) ≤ M - 1 by linarith)
  nlinarith [mul_pos (sub_pos.2 M25) (pow_pos hδ 2), pow_pos hδ 2]

/-- |i| = ceil((κ+1)/δ + lg(1/δ)) bits suffice and fit in Mt bits (t ≥ 3) -/
theorem index_len {p M t n : ℕ} {δ : ℝ} (hδ : 0 < δ) (h5 : δ < 1/5) (hM : (p + 1) / δ ^ 2 ≤ M) (ht : 3 ≤ t) :
    ((2 * (p + 1) / δ + 1) / δ + logb 2 (1 / δ) ≤ n →
      1 ≤ δ * ((2:ℝ) ^ n * (2:ℝ) ^ (-(2 * (p + 1) / δ + 1) / δ))) ∧
    (2 * (p + 1) / δ + 1) / δ + logb 2 (1 / δ) ≤ (M * t : ℕ) := by
  constructor
  · intro h
    rw [← rpow_natCast, ← rpow_add (by norm_num), ← div_le_iff₀' hδ,
      ← logb_le_iff_le_rpow (by norm_num) (by positivity), neg_div]
    linarith
  · have l : logb 2 (1 / δ) ≤ 2 * (1 / δ) := by
      rw [logb, div_le_iff₀ (log_pos (by norm_num))]
      have := log_le_self (show 0 ≤ 1 / δ by positivity)
      nlinarith [log_two_gt_d9, show 0 < 1 / δ by positivity]
    have e : (2 * (p + 1) / δ + 1) / δ = 2 * ((p + 1) / δ ^ 2) + 1 / δ := by field_simp
    have a : 3 * (1 / δ) ≤ (p + 1) / δ ^ 2 := by
      rw [mul_one_div, div_le_div_iff₀ hδ (by positivity)]
      nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) p) hδ.le]
    have t3 : (3:ℝ) ≤ t := by exact_mod_cast ht
    push_cast
    nlinarith [Nat.cast_nonneg (α := ℝ) M]

theorem cut_constants (μ : Law W) (val : W → ℝ) (h1 : ∀ x, val x ≤ 1) {g ε : ℝ} (hg : g ≤ 1/32 + 1/72)
    (ha : 1 - g - 5 * (1/72) ≤ ∑ x, μ.w x * val x) (hε : ε ≤ 1/16) :
    1/2 ≤ μ.pr (fun x => 3/4 ≤ val x) ∧ ε + 2 * (1/72) < 1/8 := by
  have := μ.markov (fun x => 1 - val x) (fun x => by linarith [h1 x]) (c := 1/4)
    (fun x => ¬ 3/4 ≤ val x) fun x hx => by linarith [not_le.1 hx]
  simp only [mul_sub, Finset.sum_sub_distrib, mul_one, μ.one, pr_not] at this
  constructor <;> linarith

#print axioms compress
#print axioms budget
#print axioms index_len
#print axioms cut_constants
end IncrementalProofs
