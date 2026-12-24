import LowDegreePcd.LinearCodeOracles
/-! The gate step: sound for EVERY polynomial map f of total degree ≤ D. -/
namespace LowDegreeOracle
open Finset Classical
open Polynomial (C natDegree)
open MvPolynomial (aeval)
noncomputable section
variable {K : Type*} [Field K]

theorem roots_card (g : Polynomial K) (hg : g ≠ 0) {d : ℕ} (hd : g.natDegree ≤ d) (R : Finset K) :
    (R.filter fun ρ => g.eval ρ = 0).card ≤ d := by
  refine le_trans (card_le_card (t := g.roots.toFinset) fun ρ h => ?_)
    ((Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' g).trans hd))
  simp [hg, (mem_filter.1 h).2]

theorem union_card {α ι : Type*} (R : Finset α) (I : Finset ι) (B : ι → α → Prop) (n : ℕ)
    (h : ∀ i ∈ I, (R.filter (B i)).card ≤ n) : (R.filter fun a => ∃ i ∈ I, B i a).card ≤ I.card * n := by
  have : (R.filter fun a => ∃ i ∈ I, B i a) = I.biUnion fun i => R.filter (B i) := by
    ext a; simp only [mem_filter, mem_biUnion]; tauto
  rw [this]; exact card_biUnion_le_card_mul _ _ _ h

/-- value of a polynomial at a point -/
abbrev val {σ : Type*} (p : MvPolynomial σ K) (z : σ → K) : K := aeval z p

/-- public data. J outputs, G groups, N nodes a group, A accumulator rows, Cn first coins -/
structure Gate (K : Type*) [Field K] (J G N A Cn : Type*) [Fintype J] [Fintype G] [Fintype A]
    [Fintype Cn] where
  (e1 e2 eW N0 : ℕ)
  b : N → K
  n2 : G ⊕ A → K
  n2_inj : Function.Injective n2
  S2 : Finset K
  n2_mem : ∀ r, n2 r ∈ S2
  used : G ⊕ A → J → Prop
  w : Cn → G ⊕ A → J → K
  w_off : ∀ c r j, ¬ used r j → w c r j = 0
  gen : ∀ E : G ⊕ A → J → K, (∃ r j, used r j ∧ E r j ≠ 0) →
    (univ.filter fun c => ∑ r, ∑ j, w c r j * E r j = 0).card ≤ N0
  W : Cn → J → Polynomial K
  W_deg : ∀ c j, (W c j).natDegree ≤ eW
  W_on : ∀ c j r, (W c j).eval (n2 r) = w c r j
  W_off : ∀ c j s, s ∈ S2 → (∀ r, n2 r ≠ s) → (W c j).eval s = 0

variable {σ J G N A Cn : Type*} [Fintype J] [Fintype G] [Fintype A] [Fintype Cn]

/-- the rows of one candidate trace and its curves (mask points are free nodes of Γ) -/
structure Rows (σ : Type*) (g : Gate K J G N A Cn) where
  x : G → N → σ → K
  y : G → N → J → K
  Z : A → σ → K
  v : A → J → K
  γ : G → σ → Polynomial K
  γ_deg : ∀ k i, (γ k i).natDegree ≤ g.e1
  γ_on : ∀ k a i, (γ k i).eval (g.b a) = x k a i
  Γ : K → σ → Polynomial K
  Γ_deg : ∀ ρ i, (Γ ρ i).natDegree ≤ g.e2
  Γ_grp : ∀ ρ k i, (Γ ρ i).eval (g.n2 (.inl k)) = (γ k i).eval ρ
  Γ_acc : ∀ ρ r i, (Γ ρ i).eval (g.n2 (.inr r)) = Z r i

namespace Rows
variable {g : Gate K J G N A Cn} (t : Rows σ g) (f : J → MvPolynomial σ K)

def ptOf (a : N) : G ⊕ A → σ → K := Sum.elim (fun k => t.x k a) t.Z
def clOf (a : N) : G ⊕ A → J → K := Sum.elim (fun k => t.y k a) t.v
/-- all used row claims hold for f -/
def True' : Prop := (∀ k a j, g.used (.inl k) j → val (f j) (t.x k a) = t.y k a j) ∧
  ∀ r j, g.used (.inr r) j → val (f j) (t.Z r) = t.v r j
def P1 (c : Cn) : Polynomial K := ∑ k, ∑ j, C (g.w c (.inl k) j) * aeval (t.γ k) (f j)
def accF (c : Cn) : K := ∑ r, ∑ j, g.w c (.inr r) j * val (f j) (t.Z r)
def accV (c : Cn) : K := ∑ r, ∑ j, g.w c (.inr r) j * t.v r j
def P2 (c : Cn) (ρ : K) : Polynomial K := ∑ j, g.W c j * aeval (t.Γ ρ) (f j)

/-- the f-free relation that an IOP of proximity proves of ONE (t, p1, p2) -/
structure Fits (D : ℕ) (c : Cn) (p1 : Polynomial K) (ρ1 : K) (p2 : Polynomial K) (ρ2 : K)
    (Z' : σ → K) (Y : J → K) : Prop where
  d1 : p1.natDegree ≤ D * g.e1
  d2 : p2.natDegree ≤ g.eW + D * g.e2
  nodes : ∀ a, p1.eval (g.b a) = ∑ k, ∑ j, g.w c (.inl k) j * t.y k a j
  sum : ∑ s ∈ g.S2, p2.eval s = p1.eval ρ1 + t.accV c
  point : ∀ i, Z' i = (t.Γ ρ1 i).eval ρ2
  value : p2.eval ρ2 = ∑ j, (g.W c j).eval ρ2 * Y j

def bad0 (c : Cn) : Prop := ¬ t.True' f ∧
  ∀ a, ∑ r, ∑ j, g.w c r j * (t.clOf a r j - val (f j) (t.ptOf a r)) = 0
def g1 (c : Cn) (p1 : Polynomial K) : Polynomial K := p1 + C (t.accV c) - (t.P1 f c + C (t.accF f c))
def bad1 (D : ℕ) (c : Cn) (p1 : Polynomial K) (ρ : K) : Prop :=
  p1.natDegree ≤ D * g.e1 ∧ t.g1 f c p1 ≠ 0 ∧ (t.g1 f c p1).eval ρ = 0
def bad2 (D : ℕ) (c : Cn) (ρ1 : K) (p2 : Polynomial K) (ρ : K) : Prop :=
  p2.natDegree ≤ g.eW + D * g.e2 ∧ p2 - t.P2 f c ρ1 ≠ 0 ∧ (p2 - t.P2 f c ρ1).eval ρ = 0

theorem P1_eval (c : Cn) (ρ : K) : (t.P1 f c).eval ρ =
    ∑ k, ∑ j, g.w c (.inl k) j * val (f j) fun i => (t.γ k i).eval ρ := by
  simp only [P1, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C, curve_eval]
theorem P2_eval (c : Cn) (ρ s : K) : (t.P2 f c ρ).eval s =
    ∑ j, (g.W c j).eval s * val (f j) fun i => (t.Γ ρ i).eval s := by
  simp only [P2, Polynomial.eval_finsetSum, Polynomial.eval_mul, curve_eval]
theorem P2_sum (c : Cn) (ρ : K) : ∑ s ∈ g.S2, (t.P2 f c ρ).eval s = (t.P1 f c).eval ρ + t.accF f c := by
  have hs : univ.image g.n2 ⊆ g.S2 := fun s hs => by
    obtain ⟨r, _, rfl⟩ := mem_image.1 hs; exact g.n2_mem r
  rw [← sum_subset hs, sum_image fun a _ b _ h => g.n2_inj h, Fintype.sum_sum_type, P1_eval, accF]
  · simp only [P2_eval, g.W_on, t.Γ_grp, t.Γ_acc]
  · intro s h1 h2
    rw [P2_eval]
    exact sum_eq_zero fun j _ => by
      rw [g.W_off c j s h1 fun r e => h2 (mem_image.2 ⟨r, mem_univ _, e⟩), zero_mul]
variable {D : ℕ} (hf : ∀ j, (f j).totalDegree ≤ D)
include hf in
theorem P1_deg (c : Cn) : (t.P1 f c).natDegree ≤ D * g.e1 :=
  Polynomial.natDegree_sum_le_of_forall_le _ _ fun k _ =>
    Polynomial.natDegree_sum_le_of_forall_le _ _ fun j _ =>
      (Polynomial.natDegree_C_mul_le _ _).trans (curve_deg _ (hf j) _ (t.γ_deg k))
include hf in
theorem P2_deg (c : Cn) (ρ : K) : (t.P2 f c ρ).natDegree ≤ g.eW + D * g.e2 :=
  Polynomial.natDegree_sum_le_of_forall_le _ _ fun j _ =>
    Polynomial.natDegree_mul_le.trans (add_le_add (g.W_deg c j) (curve_deg _ (hf j) _ (t.Γ_deg ρ)))

theorem not_true [Nonempty N] (h : ¬ t.True' f) :
    ∃ a r j, g.used r j ∧ t.clOf a r j - val (f j) (t.ptOf a r) ≠ 0 := by
  by_contra hn
  push Not at hn
  exact h ⟨fun k a j u => (sub_eq_zero.1 (hn a (.inl k) j u)).symm,
    fun r j u => (sub_eq_zero.1 (hn (Classical.arbitrary N) (.inr r) j u)).symm⟩

theorem bad0_card [Nonempty N] : (univ.filter (t.bad0 f)).card ≤ g.N0 := by
  by_cases h : t.True' f
  · rw [filter_eq_empty_iff.2 fun c _ hb => hb.1 h]; simp
  obtain ⟨a, r, j, hu⟩ := t.not_true f h
  refine le_trans (card_le_card fun c hc => ?_)
    (g.gen (fun r j => t.clOf a r j - val (f j) (t.ptOf a r)) ⟨r, j, hu⟩)
  exact mem_filter.2 ⟨mem_univ _, (mem_filter.1 hc).2.2 a⟩
include hf in
theorem bad1_card (c : Cn) (p1 : Polynomial K) (R : Finset K) :
    (R.filter (t.bad1 f D c p1)).card ≤ D * g.e1 := by
  by_cases h : p1.natDegree ≤ D * g.e1 ∧ t.g1 f c p1 ≠ 0
  · refine le_trans (card_le_card fun ρ hρ => ?_) (roots_card _ h.2 (d := D * g.e1) ?_ R)
    · exact mem_filter.2 ⟨(mem_filter.1 hρ).1, (mem_filter.1 hρ).2.2.2⟩
    · refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
      · rw [Polynomial.natDegree_add_C]; exact h.1
      · rw [Polynomial.natDegree_add_C]; exact t.P1_deg f hf c
  · rw [filter_eq_empty_iff.2 fun ρ _ hb => h ⟨hb.1, hb.2.1⟩]; simp
include hf in
theorem bad2_card (c : Cn) (ρ1 : K) (p2 : Polynomial K) (R : Finset K) :
    (R.filter (t.bad2 f D c ρ1 p2)).card ≤ g.eW + D * g.e2 := by
  by_cases h : p2.natDegree ≤ g.eW + D * g.e2 ∧ p2 - t.P2 f c ρ1 ≠ 0
  · refine le_trans (card_le_card fun ρ hρ => ?_) (roots_card _ h.2 (d := g.eW + D * g.e2) ?_ R)
    · exact mem_filter.2 ⟨(mem_filter.1 hρ).1, (mem_filter.1 hρ).2.2.2⟩
    · exact (Polynomial.natDegree_sub_le _ _).trans (max_le h.1 (t.P2_deg f hf c ρ1))
  · rw [filter_eq_empty_iff.2 fun ρ _ hb => h ⟨hb.1, hb.2.1⟩]; simp

/-- end statement for one candidate (no degree hypothesis on f is used here) -/
theorem sound {c : Cn} {p1 p2 : Polynomial K} {ρ1 ρ2 : K} {Z' : σ → K} {Y : J → K}
    (h : t.Fits D c p1 ρ1 p2 ρ2 Z' Y) (acc : ∀ j, val (f j) Z' = Y j)
    (h0 : ¬ t.bad0 f c) (h1 : ¬ t.bad1 f D c p1 ρ1) (h2 : ¬ t.bad2 f D c ρ1 p2 ρ2) : t.True' f := by
  have e2 : p2 = t.P2 f c ρ1 := by
    by_contra hne
    refine h2 ⟨h.d2, sub_ne_zero.2 hne, ?_⟩
    rw [Polynomial.eval_sub, h.value, P2_eval, ← funext h.point]; simp only [acc, sub_self]
  have e1 : t.g1 f c p1 = 0 := by
    by_contra hne
    refine h1 ⟨h.d1, hne, ?_⟩
    have := h.sum
    rw [e2, P2_sum] at this
    simp only [g1, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_C, this, sub_self]
  by_contra hn
  refine h0 ⟨hn, fun a => ?_⟩
  have := congrArg (Polynomial.eval (g.b a)) e1
  simp only [g1, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_C, h.nodes, P1_eval,
    t.γ_on, Polynomial.eval_zero, accV, accF] at this
  simp only [Fintype.sum_sum_type, clOf, ptOf, Sum.elim_inl, Sum.elim_inr, mul_sub, sum_sub_distrib]
  linear_combination this

include hf in
theorem complete (h : t.True' f) (c : Cn) (ρ1 ρ2 : K) :
    t.Fits D c (t.P1 f c) ρ1 (t.P2 f c ρ1) ρ2 (fun i => (t.Γ ρ1 i).eval ρ2)
      fun j => val (f j) fun i => (t.Γ ρ1 i).eval ρ2 where
  d1 := t.P1_deg f hf c
  d2 := t.P2_deg f hf c ρ1
  nodes a := by
    simp only [P1_eval, t.γ_on]
    refine sum_congr rfl fun k _ => sum_congr rfl fun j _ => ?_
    by_cases u : g.used (.inl k) j
    · rw [← h.1 k a j u]
    · simp [g.w_off c _ j u]
  sum := by
    rw [P2_sum, accF, accV]; congr 1
    refine sum_congr rfl fun k _ => sum_congr rfl fun j _ => ?_
    by_cases u : g.used (.inr k) j
    · rw [← h.2 k j u]
    · simp [g.w_off c _ j u]
  point _ := rfl
  value := t.P2_eval f c ρ1 ρ2
end Rows

section lists
variable {g : Gate K J G N A Cn} {Tr : Type*} (rows : Tr → Rows σ g) (f : J → MvPolynomial σ K) (D : ℕ)
def Bad0 (Λ : Finset Tr) (c : Cn) : Prop := ∃ t ∈ Λ, (rows t).bad0 f c
def Bad1 (Λ : Finset Tr) (c : Cn) (Λ1 : Finset (Polynomial K)) (ρ : K) : Prop :=
  ∃ q ∈ Λ ×ˢ Λ1, (rows q.1).bad1 f D c q.2 ρ
def Bad2 (Λ : Finset Tr) (c : Cn) (ρ1 : K) (Λ2 : Finset (Polynomial K)) (ρ : K) : Prop :=
  ∃ q ∈ Λ ×ˢ Λ2, (rows q.1).bad2 f D c ρ1 q.2 ρ

/-- round-by-round soundness of the two-round gate step with lists, for every f -/
theorem gate_rbr [Nonempty N] (hf : ∀ j, (f j).totalDegree ≤ D) (Λ : Finset Tr) :
    (univ.filter (Bad0 rows f Λ)).card ≤ Λ.card * g.N0 ∧
    (∀ c Λ1 (R : Finset K), (R.filter (Bad1 rows f D Λ c Λ1)).card ≤ Λ.card * Λ1.card * (D * g.e1)) ∧
    (∀ c ρ1 Λ2 (R : Finset K),
      (R.filter (Bad2 rows f D Λ c ρ1 Λ2)).card ≤ Λ.card * Λ2.card * (g.eW + D * g.e2)) ∧
    ∀ c Λ1 ρ1 Λ2 ρ2 Z' Y, (∀ j, val (f j) Z' = Y j) → ¬ Bad0 rows f Λ c → ¬ Bad1 rows f D Λ c Λ1 ρ1 →
      ¬ Bad2 rows f D Λ c ρ1 Λ2 ρ2 → ∀ t ∈ Λ, ∀ p1 ∈ Λ1, ∀ p2 ∈ Λ2,
        (rows t).Fits D c p1 ρ1 p2 ρ2 Z' Y → (rows t).True' f := by
  refine ⟨?_, fun c Λ1 R => ?_, fun c ρ1 Λ2 R => ?_, ?_⟩
  · convert union_card univ Λ (fun t c => (rows t).bad0 f c) _ fun t _ => (rows t).bad0_card f
    rfl
  · rw [← card_product]
    convert union_card R (Λ ×ˢ Λ1) (fun q ρ => (rows q.1).bad1 f D c q.2 ρ) _
      fun q _ => (rows q.1).bad1_card f hf c q.2 R
    rfl
  · rw [← card_product]
    convert union_card R (Λ ×ˢ Λ2) (fun q ρ => (rows q.1).bad2 f D c ρ1 q.2 ρ) _
      fun q _ => (rows q.1).bad2_card f hf c ρ1 q.2 R
    rfl
  · intro c Λ1 ρ1 Λ2 ρ2 Z' Y acc h0 h1 h2 t ht p1 hp1 p2 hp2 h
    exact (rows t).sound f h acc (fun b => h0 ⟨t, ht, b⟩)
      (fun b => h1 ⟨(t, p1), mem_product.2 ⟨ht, hp1⟩, b⟩)
      (fun b => h2 ⟨(t, p2), mem_product.2 ⟨ht, hp2⟩, b⟩)
end lists
end
end LowDegreeOracle
#print axioms LowDegreeOracle.gate_rbr
#print axioms LowDegreeOracle.Rows.complete
