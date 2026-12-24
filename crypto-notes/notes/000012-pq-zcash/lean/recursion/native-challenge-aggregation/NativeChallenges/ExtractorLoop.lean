import NativeChallenges.UsefulContinuation
import Mathlib.Analysis.SpecialFunctions.Exp
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false
open Finset Classical
noncomputable section
namespace ChallengeRewinding
namespace Model
variable {Ω S C Root Pos Sym : Type} [Fintype Ω] [Fintype C] [Fintype S] [Inhabited Sym]
  (m : Model Ω S C Root Pos Sym)

inductive Res | wit | coll | cap

/-- the extractor's loop at s with table A (the set of useful samples so far) and n samples left -/
def loop (K : ℕ) (s : S) : (n : ℕ) → Finset Ω → (Fin n → Ω) → Res
  | 0, A, _ => if m.Coll K s A then .coll else if m.Undec s A then .cap else .wit
  | n+1, A, x => if m.Coll K s A then .coll else
      if m.Undec s A then loop K s n (insert (x 0) A) (Fin.tail x) else .wit

/-- the result wit means that a string read from the table, or from the table and the samples, decodes -/
lemma loop_wit (K s) : ∀ n A x, m.loop K s n A x = .wit →
    ∃ B ⊆ A ∪ univ.image x, ∃ τ ∈ m.Tups s B, m.dec s (m.look s B τ) := by
  intro n
  induction n with
  | zero =>
    intro A x h; unfold loop at h
    split_ifs at h with h1 h2
    unfold Undec at h2; push Not at h2; exact ⟨A, subset_union_left, h2⟩
  | succ n ih =>
    intro A x h; unfold loop at h
    split_ifs at h with h1 h2
    · obtain ⟨B, hB, r⟩ := ih _ _ h
      refine ⟨B, hB.trans fun a ha => ?_, r⟩
      simp only [mem_union, mem_insert, mem_image, mem_univ, true_and] at ha ⊢
      rcases ha with (rfl | ha) | ⟨i, rfl⟩
      exacts [Or.inr ⟨0, rfl⟩, Or.inl ha, Or.inr ⟨i.succ, rfl⟩]
    · unfold Undec at h2; push Not at h2; exact ⟨A, subset_union_left, h2⟩

/-- a symbol of that string is the default, or was opened by a useful run of the table -/
lemma look_cases (s B τ p) : m.look s B τ p = default ∨
    ∃ a ∈ B, m.U s a ∧ p ∈ m.op s a ∧ m.look s B τ p = m.sy s a p := by
  unfold look; split_ifs with h
  · obtain ⟨h1, h2⟩ := h.choose_spec
    exact Or.inr ⟨_, h1, (m.mem_prs.1 h2).1, (m.mem_prs.1 h2).2.2, rfl⟩
  · exact Or.inl rfl

lemma loop_cap (K s n A x) (h : m.loop K s n A x = .cap) : ¬ m.Coll K s A ∧ m.Undec s A := by
  cases n <;> (unfold loop at h; split_ifs at h with h1 h2; exact ⟨h1, h2⟩)

/-- tail bound for the loop -/
theorem tail (K : ℕ) (s : S) (q : Ω → ℝ) (hq : ∀ ω, 0 ≤ q ω) (q1 : ∑ ω, q ω = 1)
    (hs : ∀ A, m.Undec s A → Pr q (m.Stale K s A) ≤ 1/2) :
    ∀ n A, Pr (iid q) (fun x : Fin n → Ω => m.loop K s n A x = .cap)
      ≤ 3 ^ (K * (m.posns (m.rd s)).card) / 3 ^ (m.Prs s A).card * (2/3) ^ n := by
  have dead : ∀ n A, ¬ (¬ m.Coll K s A ∧ m.Undec s A) →
      Pr (iid q) (fun x : Fin n → Ω => m.loop K s n A x = .cap) = 0 := fun n A h =>
    sum_eq_zero fun x _ => if_neg fun h' => h (m.loop_cap K s n A x h')
  intro n
  induction n with
  | zero =>
    intro A
    by_cases h : ¬ m.Coll K s A ∧ m.Undec s A
    · calc _ ≤ Pr (iid q) (fun x : Fin 0 → Ω => True) := Pr_mono (iid_nonneg hq) fun _ _ => trivial
        _ = 1 := by unfold Pr; simp [iid]
        _ ≤ _ := by
          rw [pow_zero, mul_one, le_div_iff₀ (by positivity), one_mul]
          exact pow_le_pow_right₀ (by norm_num) (m.Prs_card h.1)
    · rw [dead _ _ h]; positivity
  | succ n ih =>
    intro A
    by_cases h : ¬ m.Coll K s A ∧ m.Undec s A
    swap
    · rw [dead _ _ h]; positivity
    set b : ℝ := 3 ^ (K * (m.posns (m.rd s)).card) / 3 ^ (m.Prs s A).card * (2/3) ^ n with hb
    have hb0 : 0 ≤ b := by positivity
    have e : Pr (iid q) (fun x : Fin (n+1) → Ω => m.loop K s (n+1) A x = .cap) =
        ∑ ω, q ω * Pr (iid q) (fun x : Fin n → Ω => m.loop K s n (insert ω A) x = .cap) := by
      rw [Pr_eq, iid_cons]
      refine sum_congr rfl fun ω _ => ?_
      rw [Pr_eq]
      simp only [loop, h.1, h.2, if_true, if_false, Fin.cons_zero, Fin.tail_cons]
    have hsub : ∀ ω, m.Prs s A ⊆ m.Prs s (insert ω A) := fun ω =>
      biUnion_subset_biUnion_of_subset_left _ (subset_insert _ _)
    have step : ∀ ω, Pr (iid q) (fun x : Fin n → Ω => m.loop K s n (insert ω A) x = .cap)
        ≤ b / 3 + (if m.Stale K s A ω then 1 else 0) * (2 * b / 3) := by
      intro ω
      split_ifs with hst
      · refine (ih _).trans ?_
        have : b / 3 + 1 * (2 * b / 3) = b := by ring
        rw [this, hb]
        have := pow_le_pow_right₀ (show (1:ℝ) ≤ 3 by norm_num) (card_le_card (hsub ω))
        gcongr
      · rw [zero_mul, add_zero]
        by_cases hc : m.Coll K s (insert ω A)
        · rw [dead _ _ (fun h => h.1 hc)]; positivity
        · have hn : ¬ m.prs s ω ⊆ m.Prs s A := fun h => hst ⟨hc, h⟩
          have hlt : (m.Prs s A).card + 1 ≤ (m.Prs s (insert ω A)).card :=
            card_lt_card ⟨hsub ω, fun h' => hn fun a ha =>
              h' (mem_biUnion.2 ⟨ω, mem_insert_self _ _, ha⟩)⟩
          refine (ih _).trans ?_
          have : b / 3 = 3 ^ (K * (m.posns (m.rd s)).card) / 3 ^ ((m.Prs s A).card + 1) * (2/3) ^ n := by
            rw [hb, pow_succ]; field_simp
          rw [this]
          have := pow_le_pow_right₀ (show (1:ℝ) ≤ 3 by norm_num) hlt
          gcongr
    rw [e]
    calc _ ≤ ∑ ω, q ω * (b / 3 + (if m.Stale K s A ω then 1 else 0) * (2 * b / 3)) :=
          sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (step ω) (hq ω)
      _ = b / 3 + Pr q (m.Stale K s A) * (2 * b / 3) := by
          simp_rw [mul_add, sum_add_distrib, ← mul_assoc]
          rw [← sum_mul, ← sum_mul, q1, one_mul, Pr_eq]
      _ ≤ b / 3 + 1/2 * (2 * b / 3) := by
          have := hs A h.2; gcongr
      _ = _ := by rw [hb, pow_succ]; ring

lemma U_use {s ω'} (h : m.use s ω') : m.U s = m.use s ∧ m.rd s = 0 := by
  have h1 := m.anc0 h m.rpos
  have h2 := m.σrd _ _ h 0 m.rpos
  rw [m.σ0 _ _ h] at h1 h2
  refine ⟨funext fun ω => propext ?_, h2⟩
  unfold U; rw [h1, h2]
  exact ⟨fun h => h.1, fun h => ⟨h, m.rpos, m.σ0 _ _ h⟩⟩

lemma exists_of_pos {A : Ω → Prop} (h : Pr m.w A ≠ 0) : ∃ ω, A ω := by
  by_contra h'; push Not at h'; exact h (sum_eq_zero fun ω _ => if_neg (h' ω))

/-- probability that, for some used first-round point, the extractor's loop ends in a result satisfying R -/
def ext (K N : ℕ) (R : Res → Prop) : ℝ :=
  ∑ z : m.Tabs (fun _ => N), m.W _ z * Pr m.w (fun ω => ∃ s, m.use s ω ∧ R (m.loop K s N ∅ (z s)))

/-- mass of runs used at some s whose fresh useful continuation y s, also used at s, collides with the tables at a later round -/
def late_pair_mass (K : ℕ) (M : ℕ → ℕ) : ℝ :=
  ∑ t : m.Tabs M, m.W M t * ∑ y : S → Ω, (∏ s, m.smp s (y s)) *
    Pr m.w (fun ω => ∃ s, m.use s ω ∧ m.use s (y s) ∧ m.Late K M s t (y s))

lemma rare_use_bound (K M) : Pr m.w (fun ω => ∃ s, m.use s ω ∧ Pr m.w (m.use s) < 8 * m.beta K M s)
    ≤ 8 * m.late_pair_mass K M := by
  have hy : ∀ y : S → Ω, 0 ≤ ∏ s, m.smp s (y s) := fun y =>
    prod_nonneg fun s _ => cond_nonneg m.hw _ _
  have e : m.late_pair_mass K M = ∑ ω, m.w ω * ∑ t : m.Tabs M, m.W M t * ∑ y : S → Ω, (∏ s, m.smp s (y s)) *
      (if ∃ s, m.use s ω ∧ m.use s (y s) ∧ m.Late K M s t (y s) then 1 else 0) := by
    unfold late_pair_mass
    simp_rw [Pr_eq (w := m.w), mul_sum]
    rw [sum_comm (s := (univ : Finset Ω))]
    refine sum_congr rfl fun t _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun ω _ => sum_congr rfl fun y _ => ?_
    ring
  rw [e, Pr_eq, mul_sum]
  refine sum_le_sum fun ω _ => ?_
  rw [mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (m.hw ω)
  split_ifs with h
  swap
  · refine mul_nonneg (by norm_num) (sum_nonneg fun t _ => mul_nonneg (m.W_nonneg M t)
      (sum_nonneg fun y _ => mul_nonneg (hy y) ?_))
    split_ifs <;> norm_num
  obtain ⟨s, hu, hlt⟩ := h
  let g : ℝ := ∑ t : m.Tabs M, m.W M t * Pr (m.smp s) (fun ω => m.use s ω ∧ m.Late K M s t ω)
  have hb : m.beta K M s = Pr m.w (m.use s) * g := by
    unfold beta; rw [mul_sum]
    refine sum_congr rfl fun t _ => ?_
    rw [mul_left_comm]; congr 1
    unfold smp; rw [(m.U_use hu).1, ← Pr_cond m.hw]; simp
  have hg : 1 ≤ 8 * g := by
    have := Pr_nonneg m.hw (m.use s)
    rw [hb] at hlt
    by_contra h; push Not at h; nlinarith
  refine hg.trans (mul_le_mul_of_nonneg_left (sum_le_sum fun t _ =>
    mul_le_mul_of_nonneg_left ?_ (m.W_nonneg M t)) (by norm_num))
  rw [Pr_eq, ← marginal (T := fun _ => Ω) m.smp (fun s => cond_sum m.w1 _) s]
  refine sum_le_sum fun y _ => mul_le_mul_of_nonneg_left ?_ (hy y)
  split_ifs with h1 h2 <;> try norm_num
  exact h2 ⟨s, hu, h1⟩

/-- the extraction bound for any number of rounds and proofs, under a bound on the sum of the terms mu -/
theorem extraction_prob (K N : ℕ) (M : ℕ → ℕ) (hM : ∑ i ∈ Ico 1 m.r, m.mu K M i ≤ 1/8) :
    m.ext K N (· ≠ .wit) ≤
      4 * (K * ∑ s, m.eps (m.rd s) * Pr m.w (m.vis s))
      + (∑ s, Pr m.w (m.use s)) * (3 ^ (K * (m.posns 0).card) * (2/3) ^ N)
      + m.ext K N (· = .coll) + 8 * m.late_pair_mass K M := by
  let strong : S → Prop := fun s =>
    4 * m.gamma K s ≤ Pr m.w (m.use s) ∧ 8 * m.beta K M s ≤ Pr m.w (m.use s)
  have hg : ∀ s, 0 ≤ m.gamma K s := fun s => sum_nonneg fun u _ =>
    mul_nonneg (by positivity) (mul_nonneg (m.heps _) (Pr_nonneg m.hw _))
  have f1 := weak_points m.hw m.use (m.gamma K) hg 4 (by norm_num)
  have gs : ∑ s, m.gamma K s = K * ∑ s, m.eps (m.rd s) * Pr m.w (m.vis s) := by
    unfold gamma; rw [sum_fiberwise univ (fun s => m.anc s 0), mul_sum]
  rw [gs] at f1
  have f2 := m.rare_use_bound K M
  let cp : ∀ s, (Fin N → Ω) → ℝ := fun s x =>
    Pr m.w (fun ω => m.use s ω ∧ (strong s ∧ m.loop K s N ∅ x = .cap))
  have hz : ∀ z : m.Tabs (fun _ => N),
      Pr m.w (fun ω => ∃ s, m.use s ω ∧ m.loop K s N ∅ (z s) ≠ .wit) ≤
      4 * (K * ∑ s, m.eps (m.rd s) * Pr m.w (m.vis s)) + ∑ s, cp s (z s)
      + Pr m.w (fun ω => ∃ s, m.use s ω ∧ m.loop K s N ∅ (z s) = .coll) + 8 * m.late_pair_mass K M := by
    intro z
    refine le_trans ?_ (add_le_add (add_le_add (add_le_add f1 (Pr_exists m.hw univ _)) le_rfl) f2)
    refine le_trans ?_ (add_le_add (add_le_add (Pr_or m.hw _ _) le_rfl) le_rfl)
    refine le_trans ?_ (add_le_add (Pr_or m.hw _ _) le_rfl)
    refine le_trans ?_ (Pr_or m.hw _ _)
    refine Pr_mono m.hw fun ω ⟨s, hu, hr⟩ => ?_
    by_cases h1 : Pr m.w (m.use s) < 4 * m.gamma K s
    · exact Or.inl (Or.inl (Or.inl ⟨s, hu, h1⟩))
    by_cases h2 : Pr m.w (m.use s) < 8 * m.beta K M s
    · exact Or.inr ⟨s, hu, h2⟩
    cases h : m.loop K s N ∅ (z s) with
    | wit => exact absurd h hr
    | coll => exact Or.inl (Or.inr ⟨s, hu, h⟩)
    | cap => exact Or.inl (Or.inl (Or.inr ⟨s, mem_univ _, hu, ⟨not_lt.1 h1, not_lt.1 h2⟩, h⟩))
  have hcp : ∀ s, ∑ x : Fin N → Ω, iid (m.smp s) x * cp s x ≤
      Pr m.w (m.use s) * (3 ^ (K * (m.posns 0).card) * (2/3) ^ N) := by
    intro s
    have hP := Pr_nonneg m.hw (m.use s)
    by_cases hst : strong s
    swap
    · have : ∀ x, cp s x = 0 := fun x => sum_eq_zero fun ω _ => if_neg fun h => hst h.2.1
      simp only [this, mul_zero, sum_const_zero]; positivity
    have e : ∑ x : Fin N → Ω, iid (m.smp s) x * cp s x = Pr m.w (m.use s) *
        Pr (iid (m.smp s)) (fun x : Fin N → Ω => m.loop K s N ∅ x = .cap) := by
      rw [Pr_eq (w := iid (m.smp s)), mul_sum]
      refine sum_congr rfl fun x _ => ?_
      rw [mul_left_comm]; congr 1
      by_cases h : m.loop K s N ∅ x = .cap
      · simp [cp, h, hst]
      · simp [cp, h, Pr]
    rw [e]
    rcases hP.eq_or_lt with h0 | h0
    · rw [← h0]; simp
    obtain ⟨ω', hu⟩ := m.exists_of_pos h0.ne'
    refine mul_le_mul_of_nonneg_left ?_ hP
    have := m.tail K s (m.smp s) (cond_nonneg m.hw _) (cond_sum m.w1 _) (fun A hA => by
      have o := m.one_step K M s A hA
      rw [Pr_cond m.hw] at o
      unfold smp; rw [(m.U_use hu).1]
      have h3 := mul_le_mul_of_nonneg_right hM hP
      have h4 := hst.1; have h5 := hst.2
      refine le_of_mul_le_mul_left ?_ h0
      linarith) N ∅
    rw [(m.U_use hu).2] at this
    simpa [Prs] using this
  unfold ext
  refine (sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (hz z) (m.W_nonneg _ z)).trans ?_
  simp_rw [mul_add, sum_add_distrib]
  rw [← sum_mul, ← sum_mul, W_sum, one_mul, one_mul]
  refine add_le_add (add_le_add (add_le_add le_rfl ?_) le_rfl) le_rfl
  simp_rw [mul_sum]
  rw [sum_comm, sum_mul]
  refine sum_le_sum fun s _ => ?_
  unfold W
  rw [marginal (fun s (x : Fin N → Ω) => iid (m.smp s) x) (fun s => iid_sum (cond_sum m.w1 _)) s (cp s)]
  exact hcp s
#print axioms tail
#print axioms extraction_prob
end Model
end ChallengeRewinding
