import FiniteWeights.FiniteProbability
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false
open Finset Classical
noncomputable section
namespace ChallengeRewinding

/-- transcript prefix of i rounds -/
def tr {A C : Type*} (i : ℕ) (a : ℕ → A) (c : ℕ → C) : List (A × C) :=
  (List.range i).map fun j => (a j, c j)

lemma tr_congr {A C : Type*} {i : ℕ} {a a' : ℕ → A} {c c' : ℕ → C}
    (h : ∀ j < i, a j = a' j) (h' : ∀ j < i, c j = c' j) : tr i a c = tr i a' c' :=
  List.map_congr_left fun j hj => by
    have := List.mem_range.1 hj; rw [h j this, h' j this]

lemma tr_succ {A C : Type*} (i : ℕ) (a : ℕ → A) (c : ℕ → C) :
    tr (i+1) a c = tr i a c ++ [(a i, c i)] := by simp [tr, List.range_succ]

/-- An opening adversary together with an IOP with round-by-round knowledge soundness. Rounds are 0..r-1.
Ω = complete runs, S = fork-point states. -/
structure Model (Ω S C Root Pos Sym : Type) [Fintype Ω] [Fintype C] where
  w : Ω → ℝ
  hw : ∀ ω, 0 ≤ w ω
  w1 : ∑ ω, w ω = 1
  μ : ℕ → C → ℝ
  r : ℕ
  rpos : 0 < r
  rd : S → ℕ
  anc : S → ℕ → S
  ch : S → ℕ → C
  vis : S → Ω → Prop
  rho : S → Ω → C
  fresh : ∀ s (B : C → Prop), Pr w (fun ω => vis s ω ∧ B (rho s ω)) = Pr (μ (rd s)) B * Pr w (vis s)
  posns : ℕ → Finset Pos
  use : S → Ω → Prop
  σ : S → Ω → ℕ → S
  rt : S → Ω → ℕ → Root
  opn : S → Ω → ℕ → Finset Pos
  sym : S → Ω → ℕ → Pos → Sym
  σ0 : ∀ s ω, use s ω → σ s ω 0 = s
  σvis : ∀ s ω, use s ω → ∀ i < r, vis (σ s ω i) ω
  σrd : ∀ s ω, use s ω → ∀ i < r, rd (σ s ω i) = i
  σanc : ∀ s ω, use s ω → ∀ i < r, ∀ j ≤ i, anc (σ s ω i) j = σ s ω j
  σch : ∀ s ω, use s ω → ∀ i < r, ∀ j < i, ch (σ s ω i) j = rho (σ s ω j) ω
  opn_ne : ∀ s ω, use s ω → ∀ i < r, (opn s ω i).Nonempty
  opn_sub : ∀ s ω, use s ω → ∀ i < r, opn s ω i ⊆ posns i
  /-- some last message makes the verifier accept this full transcript -/
  acc : S → List ((Pos → Sym) × C) → Prop
  alive : S → List ((Pos → Sym) × C) → Prop
  dec : S → (Pos → Sym) → Prop
  eps : ℕ → ℝ
  heps : ∀ i, 0 ≤ eps i
  opened_acc : ∀ s ω, use s ω → ∀ a : ℕ → Pos → Sym,
    (∀ i < r, ∀ p ∈ opn s ω i, a i p = sym s ω i p) → acc s (tr r a fun i => rho (σ s ω i) ω)
  rbr1 : ∀ s, ¬ alive s []
  rbr2 : ∀ s a c, acc s (tr r a c) → alive s (tr r a c)
  rbr3 : ∀ s i a c, i < r → ¬ dec s (a 0) → ¬ alive s (tr i a c) →
    Pr (μ i) (fun ρ => alive s (tr i a c ++ [(a i, ρ)])) ≤ eps i

namespace Model
variable {Ω S C Root Pos Sym : Type} [Fintype Ω] [Fintype C] [Fintype S] [Inhabited Sym]
  (m : Model Ω S C Root Pos Sym)

/-- the run is useful for fork point s -/
def U (s : S) (ω : Ω) : Prop :=
  m.use (m.anc s 0) ω ∧ m.rd s < m.r ∧ m.σ (m.anc s 0) ω (m.rd s) = s
def tup (s : S) (ω : Ω) : List Root := (List.range (m.rd s + 1)).map (m.rt (m.anc s 0) ω)
def op (s : S) (ω : Ω) : Finset Pos := m.opn (m.anc s 0) ω (m.rd s)
def sy (s : S) (ω : Ω) : Pos → Sym := m.sym (m.anc s 0) ω (m.rd s)
def prs (s : S) (ω : Ω) : Finset (List Root × Pos) :=
  if m.U s ω then (m.op s ω).image fun p => (m.tup s ω, p) else ∅
def Tups (s : S) (A : Finset Ω) : Finset (List Root) := (A.filter (m.U s)).image (m.tup s)
def Prs (s : S) (A : Finset Ω) : Finset (List Root × Pos) := A.biUnion (m.prs s)
/-- the useful runs in A contain K+1 preimages of the digest, or two openings of one
(root, position) to different symbols -/
def Coll (K : ℕ) (s : S) (A : Finset Ω) : Prop :=
  K < (m.Tups s A).card ∨ ∃ a ∈ A, ∃ b ∈ A, m.U s a ∧ m.U s b ∧ m.tup s a = m.tup s b ∧
    ∃ p ∈ m.op s a, p ∈ m.op s b ∧ m.sy s a p ≠ m.sy s b p
def look (s : S) (A : Finset Ω) (τ : List Root) (p : Pos) : Sym :=
  if h : ∃ a ∈ A, (τ, p) ∈ m.prs s a then m.sy s h.choose p else default
/-- sample ω brings neither a collision nor a new pair -/
def Stale (K : ℕ) (s : S) (A : Finset Ω) (ω : Ω) : Prop :=
  ¬ m.Coll K s (insert ω A) ∧ m.prs s ω ⊆ m.Prs s A

lemma mem_prs {s ω τ p} : (τ, p) ∈ m.prs s ω ↔ m.U s ω ∧ τ = m.tup s ω ∧ p ∈ m.op s ω := by
  unfold prs; split_ifs with h
  · simp only [mem_image, Prod.mk.injEq, h, true_and]
    constructor
    · rintro ⟨q, hq, rfl, rfl⟩; exact ⟨rfl, hq⟩
    · rintro ⟨rfl, hq⟩; exact ⟨p, hq, rfl, rfl⟩
  · simp [h]

lemma Prs_card {K s A} (h : ¬ m.Coll K s A) :
    (m.Prs s A).card ≤ K * (m.posns (m.rd s)).card := by
  have h1 : (m.Tups s A).card ≤ K := by
    by_contra h'; exact h (Or.inl (by omega))
  calc _ ≤ (m.Tups s A ×ˢ m.posns (m.rd s)).card := by
        refine card_le_card fun ⟨τ, p⟩ hx => ?_
        obtain ⟨a, ha, hx⟩ := mem_biUnion.1 hx
        obtain ⟨hU, rfl, hp⟩ := m.mem_prs.1 hx
        exact mem_product.2 ⟨mem_image.2 ⟨a, mem_filter.2 ⟨ha, hU⟩, rfl⟩,
          m.opn_sub _ _ hU.1 _ hU.2.1 hp⟩
    _ ≤ _ := by rw [card_product]; exact Nat.mul_le_mul_right _ h1

lemma stale_look {K s A ω} (hU : m.U s ω) (h : m.Stale K s A ω) {p} (hp : p ∈ m.op s ω) :
    m.look s A (m.tup s ω) p = m.sy s ω p := by
  have hx : ∃ a ∈ A, (m.tup s ω, p) ∈ m.prs s a :=
    mem_biUnion.1 (h.2 (m.mem_prs.2 ⟨hU, rfl, hp⟩))
  unfold look; rw [dif_pos hx]
  obtain ⟨ha, hb⟩ := hx.choose_spec
  obtain ⟨h1, h2, h3⟩ := m.mem_prs.1 hb
  by_contra hne
  exact h.1 (Or.inr ⟨_, mem_insert_of_mem ha, ω, mem_insert_self _ _, h1, hU, h2.symm, p, h3, hp, hne⟩)

lemma stale_tup {K s A ω} (hU : m.U s ω) (h : m.Stale K s A ω) :
    m.tup s ω ∈ m.Tups s A ∧ (m.Tups s A).card ≤ K := by
  constructor
  · obtain ⟨p, hp⟩ := m.opn_ne _ _ hU.1 _ hU.2.1
    obtain ⟨a, ha, hb⟩ := mem_biUnion.1 (h.2 (m.mem_prs.2 ⟨hU, rfl, hp⟩))
    obtain ⟨h1, h2, _⟩ := m.mem_prs.1 hb
    exact mem_image.2 ⟨a, mem_filter.2 ⟨ha, h1⟩, h2.symm⟩
  · by_contra h'
    refine h.1 (Or.inl (lt_of_lt_of_le (not_le.1 h') (card_le_card ?_)))
    exact image_subset_image (filter_subset_filter _ (subset_insert _ _))

lemma anc0 {s ω} (h : m.use s ω) {i} (hi : i < m.r) : m.anc (m.σ s ω i) 0 = s := by
  rw [m.σanc s ω h i hi 0 (Nat.zero_le _), m.σ0 s ω h]

lemma U_σ {s ω} (h : m.use s ω) {i} (hi : i < m.r) : m.U (m.σ s ω i) ω := by
  unfold U; rw [m.anc0 h hi, m.σrd s ω h i hi]; exact ⟨h, hi, rfl⟩

lemma tup_take {s ω} (h : m.use s ω) {i j} (hi : i < m.r) (hj : j ≤ i) :
    (m.tup (m.σ s ω i) ω).take (j+1) = m.tup (m.σ s ω j) ω := by
  have hj' : j < m.r := by omega
  unfold tup
  rw [m.anc0 h hi, m.anc0 h hj', m.σrd s ω h i hi, m.σrd s ω h j hj', ← List.map_take,
    List.take_range, Nat.min_eq_left (by omega)]

/-- K times the sum of eps (rd s) * Pr[vis s] over fork points s that descend from s0 -/
def gamma (K : ℕ) (s0 : S) : ℝ :=
  ∑ s ∈ univ.filter (fun s => m.anc s 0 = s0), K * (m.eps (m.rd s) * Pr m.w (m.vis s))

def Undec (s : S) (A : Finset Ω) : Prop := ∀ τ ∈ m.Tups s A, ¬ m.dec s (m.look s A τ)

/-- Holds for every fixed family of tables A whose table at s0 decodes at no tuple (Undec s0 (A s0)) -/
theorem stale_tables_bound (K : ℕ) (s0 : S) (A : S → Finset Ω) (hA : m.Undec s0 (A s0)) :
    Pr m.w (fun ω => m.use s0 ω ∧ ∀ i < m.r, m.Stale K (m.σ s0 ω i) (A (m.σ s0 ω i)) ω)
      ≤ m.gamma K s0 := by
  let st : S → List Root → ℕ → Pos → Sym :=
    fun s τ j => m.look (m.anc s j) (A (m.anc s j)) (τ.take (j+1))
  let cand : S → Finset (List Root) := fun s =>
    (m.Tups s (A s)).filter fun τ => (m.Tups s (A s)).card ≤ K ∧ m.rd s < m.r ∧
      ¬ m.dec s0 (st s τ 0) ∧ ¬ m.alive s0 (tr (m.rd s) (st s τ) (m.ch s))
  let B : S → List Root → C → Prop := fun s τ ρ =>
    m.alive s0 (tr (m.rd s) (st s τ) (m.ch s) ++ [(st s τ (m.rd s), ρ)])
  calc _ ≤ Pr m.w (fun ω => ∃ s ∈ univ.filter (fun s => m.anc s 0 = s0),
            ∃ τ ∈ cand s, m.vis s ω ∧ B s τ (m.rho s ω)) := by
        refine Pr_mono m.hw fun ω ⟨hu, hs⟩ => ?_
        let a : ℕ → Pos → Sym := fun j =>
          m.look (m.σ s0 ω j) (A (m.σ s0 ω j)) (m.tup (m.σ s0 ω j) ω)
        let c : ℕ → C := fun i => m.rho (m.σ s0 ω i) ω
        have hacc : m.alive s0 (tr m.r a c) := by
          refine m.rbr2 _ _ _ (m.opened_acc s0 ω hu a fun i hi p hp => ?_)
          have := m.stale_look (m.U_σ hu hi) (hs i hi) (p := p)
            (by unfold op; rwa [m.anc0 hu hi, m.σrd _ _ hu i hi])
          rw [show a i p = _ from this]
          unfold sy; rw [m.anc0 hu hi, m.σrd _ _ hu i hi]
        obtain ⟨i, hi, hd, hal⟩ := flip_exists (fun i => m.alive s0 (tr i a c)) m.r
          (by simpa [tr] using m.rbr1 s0) hacc
        have hst : ∀ j ≤ i, st (m.σ s0 ω i) (m.tup (m.σ s0 ω i) ω) j = a j := by
          intro j hj
          simp only [st, a]
          rw [m.σanc _ _ hu i hi j hj, m.tup_take hu hi hj]
        have htr : tr i (st (m.σ s0 ω i) (m.tup (m.σ s0 ω i) ω)) (m.ch (m.σ s0 ω i)) = tr i a c :=
          tr_congr (fun j hj => hst j hj.le) (fun j hj => m.σch _ _ hu i hi j hj)
        have hrd := m.σrd _ _ hu i hi
        have ht := m.stale_tup (m.U_σ hu hi) (hs i hi)
        refine ⟨m.σ s0 ω i, mem_filter.2 ⟨mem_univ _, m.anc0 hu hi⟩, m.tup (m.σ s0 ω i) ω,
          mem_filter.2 ⟨ht.1, ht.2, by omega, ?_, ?_⟩, m.σvis _ _ hu i hi, ?_⟩
        · rw [hst 0 (Nat.zero_le _)]
          have h0 := (m.stale_tup (m.U_σ hu m.rpos) (hs 0 m.rpos)).1
          simp only [a]
          rw [m.σ0 _ _ hu] at h0 ⊢
          exact hA _ h0
        · rw [hrd, htr]; exact hd
        · simp only [B]; rw [hrd, htr, hst i le_rfl]
          rw [tr_succ] at hal; exact hal
    _ ≤ _ := Pr_exists m.hw _ _
    _ ≤ _ := by
        refine sum_le_sum fun s _ => (Pr_exists m.hw _ _).trans ?_
        have hn : 0 ≤ m.eps (m.rd s) * Pr m.w (m.vis s) := mul_nonneg (m.heps _) (Pr_nonneg m.hw _)
        calc _ ≤ ∑ _τ ∈ cand s, m.eps (m.rd s) * Pr m.w (m.vis s) := by
              refine sum_le_sum fun τ hτ => ?_
              obtain ⟨_, _, h1, h2, h3⟩ := mem_filter.1 hτ
              rw [m.fresh s (B s τ)]
              exact mul_le_mul_of_nonneg_right (m.rbr3 s0 _ _ _ h1 h2 h3) (Pr_nonneg m.hw _)
          _ ≤ _ := by
              rw [sum_const, nsmul_eq_mul]
              refine mul_le_mul_of_nonneg_right ?_ hn
              have : (cand s).card ≤ K := by
                rcases (cand s).eq_empty_or_nonempty with h | ⟨τ, hτ⟩
                · simp [h]
                · exact (card_filter_le _ _).trans (mem_filter.1 hτ).2.1
              exact_mod_cast this
#print axioms stale_tables_bound
end Model
end ChallengeRewinding
