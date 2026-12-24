import NativeChallenges.ForkingModel
import FiniteWeights.ExpectedReruns
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false
open Finset Classical
noncomputable section
namespace ChallengeRewinding
section
variable {Ω : Type*} [Fintype Ω] {w : Ω → ℝ}
lemma iid_cons (M : ℕ) (f : (Fin (M+1) → Ω) → ℝ) :
    ∑ y : Fin (M+1) → Ω, iid w y * f y =
      ∑ ω, w ω * ∑ x : Fin M → Ω, iid w x * f (Fin.cons ω x) := by
  rw [← (Fin.consEquiv fun _ => Ω).sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun ω _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun x _ => ?_
  simp [iid, Fin.consEquiv, Fin.prod_univ_succ, mul_assoc]

lemma Pr_eq (A : Ω → Prop) : Pr w A = ∑ ω, w ω * (if A ω then 1 else 0) := by
  unfold Pr; refine sum_congr rfl fun ω _ => ?_; split_ifs <;> simp

lemma image_cons (M : ℕ) (ω : Ω) (x : Fin M → Ω) :
    univ.image (Fin.cons ω x : Fin (M+1) → Ω) = insert ω (univ.image x) := by
  ext a; simp [Fin.exists_fin_succ, eq_comm]
end

namespace Model
variable {Ω S C Root Pos Sym : Type} [Fintype Ω] [Fintype C] [Fintype S] [Inhabited Sym]
  (m : Model Ω S C Root Pos Sym)

/-- law of a useful continuation from s -/
def smp (s : S) : Ω → ℝ := cond m.w (m.U s)

/-- a fresh useful sample rarely brings a new pair without a collision -/
theorem fresh_sample_bound (K M : ℕ) (s : S) :
    ∑ x : Fin M → Ω, iid (m.smp s) x * Pr m.w (fun ω => m.U s ω ∧
      (¬ m.Coll K s (insert ω (univ.image x)) ∧ ¬ m.prs s ω ⊆ m.Prs s (univ.image x)))
    ≤ (K * (m.posns (m.rd s)).card : ℕ) / (M + 1 : ℝ) * Pr m.w (m.U s) := by
  have hn := cond_nonneg m.hw (m.U s)
  have key := missing_mass (ι := Fin (M+1)) hn (cond_sum m.w1 _) (m.prs s)
    (fun y => ¬ m.Coll K s (univ.image y)) (K * (m.posns (m.rd s)).card)
    (fun σ y h => by
      have : univ.image (y ∘ σ) = univ.image y := by
        rw [← image_image, image_univ_equiv]
      rwa [this])
    (fun y h => by
      have := m.Prs_card h
      unfold Prs at this
      refine le_trans (card_le_card fun a ha => ?_) this
      obtain ⟨i, hi⟩ : ∃ i, a ∈ m.prs s (y i) := by simpa using ha
      exact mem_biUnion.2 ⟨y i, mem_image_of_mem _ (mem_univ i), hi⟩) 0
  rw [Pr_eq, iid_cons] at key
  simp only [Fintype.card_fin, Nat.cast_add, Nat.cast_one] at key
  simp_rw [Pr_cond m.hw (m.U s), mul_left_comm _ (Pr m.w (m.U s))]
  rw [← mul_sum, mul_comm]
  refine mul_le_mul_of_nonneg_right (le_trans ?_ key) (Pr_nonneg m.hw _)
  simp_rw [Pr_eq (w := cond m.w (m.U s)), mul_sum]
  rw [sum_comm]
  refine sum_le_sum fun ω _ => sum_le_sum fun x _ => ?_
  rw [mul_left_comm]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (iid_nonneg hn x)) (hn ω)
  split_ifs with h1 h2 <;> try norm_num
  apply h2
  rw [image_cons]
  refine ⟨?_, h1.1⟩
  obtain ⟨a, ha, hb⟩ := not_subset.1 h1.2
  refine ⟨a, by simpa using ha, fun j hj hm => hb ?_⟩
  obtain ⟨k, rfl⟩ := Fin.exists_succ_eq.2 hj
  exact mem_biUnion.2 ⟨x k, mem_image_of_mem _ (mem_univ k), by simpa using hm⟩

/-- the independent tables: M (rd s) samples for each fork point s -/
abbrev Tabs (M : ℕ → ℕ) := ∀ s : S, Fin (M (m.rd s)) → Ω
def W (M : ℕ → ℕ) (t : m.Tabs M) : ℝ := ∏ s, iid (m.smp s) (t s)

/-- run ω, used at s0, collides with its tables at some later round -/
def Late (K : ℕ) (M : ℕ → ℕ) (s0 : S) (t : m.Tabs M) (ω : Ω) : Prop :=
  ∃ i, 0 < i ∧ i < m.r ∧ m.Coll K (m.σ s0 ω i) (insert ω (univ.image (t (m.σ s0 ω i))))

/-- mass, averaged over the tables, of runs used at s0 that collide with their tables at a later round -/
def beta (K : ℕ) (M : ℕ → ℕ) (s0 : S) : ℝ :=
  ∑ t : m.Tabs M, m.W M t * Pr m.w (fun ω => m.use s0 ω ∧ m.Late K M s0 t ω)

def mu (K : ℕ) (M : ℕ → ℕ) (i : ℕ) : ℝ := (K * (m.posns i).card : ℕ) / (M i + 1 : ℝ)

lemma W_nonneg (M t) : 0 ≤ m.W M t := prod_nonneg fun s _ => iid_nonneg (cond_nonneg m.hw _) _
lemma W_sum (M) : ∑ t, m.W M t = 1 := by
  unfold W
  rw [← Fintype.prod_sum (fun s (x : Fin (M (m.rd s)) → Ω) => iid (m.smp s) x)]
  exact prod_eq_one fun s _ => iid_sum (cond_sum m.w1 _)

lemma U_disj (s0 : S) (i : ℕ) :
    ∑ s ∈ univ.filter (fun s => m.anc s 0 = s0 ∧ m.rd s = i), Pr m.w (m.U s) ≤ Pr m.w (m.use s0) := by
  unfold Pr; rw [sum_comm]
  refine sum_le_sum fun ω _ => ?_
  calc _ ≤ ∑ s ∈ univ.filter (fun s => m.anc s 0 = s0 ∧ m.rd s = i),
        (if m.σ s0 ω i = s then (if m.use s0 ω then m.w ω else 0) else 0) := by
        refine sum_le_sum fun s hs => ?_
        obtain ⟨_, rfl, rfl⟩ := mem_filter.1 hs
        have := m.hw ω
        by_cases h : m.U s ω
        · simp [h, h.1, h.2.2]
        · simp only [h, if_false]; split_ifs <;> simp [this]
    _ ≤ _ := by
        rw [sum_ite_eq]; have := m.hw ω
        split_ifs <;> simp [this]

/-- one step of the extractor: mass of (used and stale) <= gamma + beta + (sum of mu) * Pr[use s0] -/
theorem one_step (K : ℕ) (M : ℕ → ℕ) (s0 : S) (A0 : Finset Ω) (hA : m.Undec s0 A0) :
    Pr m.w (fun ω => m.use s0 ω ∧ m.Stale K s0 A0 ω)
      ≤ m.gamma K s0 + m.beta K M s0 + (∑ i ∈ Ico 1 m.r, m.mu K M i) * Pr m.w (m.use s0) := by
  let I : ℕ → Finset S := fun i => univ.filter (fun s => m.anc s 0 = s0 ∧ m.rd s = i)
  let ms : ∀ s, (Fin (M (m.rd s)) → Ω) → ℝ := fun s x => Pr m.w (fun ω => m.U s ω ∧
      (¬ m.Coll K s (insert ω (univ.image x)) ∧ ¬ m.prs s ω ⊆ m.Prs s (univ.image x)))
  have ht : ∀ t : m.Tabs M, Pr m.w (fun ω => m.use s0 ω ∧ m.Stale K s0 A0 ω) ≤
      m.gamma K s0 + Pr m.w (fun ω => m.use s0 ω ∧ m.Late K M s0 t ω)
        + ∑ i ∈ Ico 1 m.r, ∑ s ∈ I i, ms s (t s) := by
    intro t
    let A : S → Finset Ω := fun s => if s = s0 then A0 else univ.image (t s)
    have c2 := m.stale_tables_bound K s0 A (by simpa [A] using hA)
    have c3 : Pr m.w (fun ω => ∃ i ∈ Ico 1 m.r, ∃ s ∈ I i, m.U s ω ∧
      (¬ m.Coll K s (insert ω (univ.image (t s))) ∧ ¬ m.prs s ω ⊆ m.Prs s (univ.image (t s))))
        ≤ ∑ i ∈ Ico 1 m.r, ∑ s ∈ I i, ms s (t s) :=
      (Pr_exists m.hw _ _).trans (sum_le_sum fun i _ => Pr_exists m.hw _ _)
    refine le_trans ?_ (add_le_add (add_le_add c2 le_rfl) c3)
    refine le_trans ?_ (add_le_add (Pr_or m.hw _ _) le_rfl)
    refine le_trans ?_ (Pr_or m.hw _ _)
    refine Pr_mono m.hw fun ω ⟨hu, hs⟩ => ?_
    by_cases hl : m.Late K M s0 t ω
    · exact Or.inl (Or.inr ⟨hu, hl⟩)
    by_cases hz : ∀ i < m.r, m.Stale K (m.σ s0 ω i) (A (m.σ s0 ω i)) ω
    · exact Or.inl (Or.inl ⟨hu, hz⟩)
    right
    push Not at hz
    obtain ⟨i, hi, hz⟩ := hz
    have hne : m.σ s0 ω i ≠ s0 := fun e => hz (by rw [e]; simpa [A] using hs)
    have hi0 : 0 < i := Nat.pos_of_ne_zero fun e => hne (e ▸ m.σ0 _ _ hu)
    have hc : ¬ m.Coll K (m.σ s0 ω i) (insert ω (univ.image (t (m.σ s0 ω i)))) :=
      fun h => hl ⟨i, hi0, hi, h⟩
    refine ⟨i, mem_Ico.2 ⟨hi0, hi⟩, m.σ s0 ω i,
      mem_filter.2 ⟨mem_univ _, m.anc0 hu hi, m.σrd _ _ hu i hi⟩, m.U_σ hu hi, hc, fun h => hz ?_⟩
    simp only [A, hne, if_false]
    exact ⟨hc, h⟩
  calc _ = ∑ t : m.Tabs M, m.W M t * Pr m.w (fun ω => m.use s0 ω ∧ m.Stale K s0 A0 ω) := by
        rw [← sum_mul, W_sum, one_mul]
    _ ≤ _ := sum_le_sum fun t _ => mul_le_mul_of_nonneg_left (ht t) (m.W_nonneg M t)
    _ ≤ _ := by
        simp_rw [mul_add, sum_add_distrib]
        rw [← sum_mul, W_sum, one_mul]
        refine add_le_add le_rfl ?_
        simp_rw [mul_sum]
        rw [sum_comm, sum_mul]
        refine sum_le_sum fun i _ => ?_
        rw [sum_comm]
        calc _ ≤ ∑ s ∈ I i, m.mu K M i * Pr m.w (m.U s) := by
              refine sum_le_sum fun s hs => ?_
              obtain ⟨_, _, rfl⟩ := mem_filter.1 hs
              unfold W
              rw [marginal (fun s (x : Fin (M (m.rd s)) → Ω) => iid (m.smp s) x)
                (fun s => iid_sum (cond_sum m.w1 _)) s (ms s)]
              exact m.fresh_sample_bound K _ s
          _ ≤ _ := by
              rw [← mul_sum]
              exact mul_le_mul_of_nonneg_left (m.U_disj s0 i) (by unfold mu; positivity)
#print axioms fresh_sample_bound
#print axioms one_step
end Model
end ChallengeRewinding
