import Mathlib
/-! The one-fork extraction lemma for proofs with two-message round-by-round knowledge (extract_bound).
The probability layer (Pr, missing_mass, tail_num) comes first; then the Model with
stale_tables, sample_cover, the step lemmas and rare_use_bound; then the extractor and the bound. -/
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false
open Finset Classical
noncomputable section
namespace OneForkExtraction

section
/-- mass of an event under finite weights -/
def Pr {Ω : Type*} [Fintype Ω] (w : Ω → ℝ) (A : Ω → Prop) : ℝ := ∑ ω, if A ω then w ω else 0

variable {Ω : Type*} [Fintype Ω] {w : Ω → ℝ}

lemma Pr_nonneg (hw : ∀ ω, 0 ≤ w ω) (A) : 0 ≤ Pr w A :=
  sum_nonneg fun ω _ => by split_ifs <;> simp [hw]

lemma Pr_mono (hw : ∀ ω, 0 ≤ w ω) {A B : Ω → Prop} (h : ∀ ω, A ω → B ω) : Pr w A ≤ Pr w B :=
  sum_le_sum fun ω _ => by
    by_cases hA : A ω
    · simp [hA, h ω hA]
    · simp only [hA, if_false]; split_ifs <;> simp [hw]

lemma Pr_or (hw : ∀ ω, 0 ≤ w ω) (A B : Ω → Prop) : Pr w (fun ω => A ω ∨ B ω) ≤ Pr w A + Pr w B := by
  unfold Pr; rw [← sum_add_distrib]
  refine sum_le_sum fun ω _ => ?_
  have := hw ω
  by_cases hA : A ω <;> by_cases hB : B ω <;> simp [hA, hB, this]

lemma Pr_exists {ι : Type*} (hw : ∀ ω, 0 ≤ w ω) (I : Finset ι) (A : ι → Ω → Prop) :
    Pr w (fun ω => ∃ i ∈ I, A i ω) ≤ ∑ i ∈ I, Pr w (A i) := by
  unfold Pr; rw [sum_comm]
  refine sum_le_sum fun ω _ => ?_
  have hn : ∀ i ∈ I, 0 ≤ (if A i ω then w ω else 0) := fun i _ => by split_ifs <;> simp [hw]
  split_ifs with h
  · obtain ⟨i, hi, hA⟩ := h
    have := single_le_sum hn hi
    simpa [hA] using this
  · exact sum_nonneg hn

/-- product weight -/
def iid {ι : Type*} [Fintype ι] (w : Ω → ℝ) (x : ι → Ω) : ℝ := ∏ i, w (x i)

lemma iid_nonneg {ι : Type*} [Fintype ι] (hw : ∀ ω, 0 ≤ w ω) (x : ι → Ω) : 0 ≤ iid w x :=
  prod_nonneg fun i _ => hw _

lemma iid_sum {ι : Type*} [Fintype ι] [DecidableEq ι] (h1 : ∑ ω, w ω = 1) :
    ∑ x : ι → Ω, iid w x = 1 := by
  unfold iid
  rw [← Fintype.prod_sum (fun (_ : ι) ω => w ω)]; simp [h1]

/-- sample i holds an element that no other sample holds -/
def Uniq {ι α : Type*} (F : Ω → Finset α) (x : ι → Ω) (i : ι) : Prop :=
  ∃ a ∈ F (x i), ∀ j, j ≠ i → a ∉ F (x j)

lemma uniq_card {ι α : Type*} [Fintype ι] (F : Ω → Finset α) (x : ι → Ω) :
    (univ.filter (Uniq F x)).card ≤ (univ.biUnion fun i => F (x i)).card := by
  have : ∀ i : (univ.filter (Uniq F x)), ∃ a ∈ F (x i), ∀ j, j ≠ i.1 → a ∉ F (x j) :=
    fun i => (mem_filter.1 i.2).2
  choose f hf hf' using this
  rw [← card_attach]
  refine card_le_card_of_injOn f (fun i _ => by simpa using ⟨i.1, hf i⟩) ?_
  intro i _ j _ h
  by_contra hne
  exact hf' i j.1 (fun e => hne (Subtype.ext e.symm)) (h ▸ hf j)

/-- Missing mass under a permutation-invariant event. -/
theorem missing_mass {ι α : Type*} [Fintype ι] [DecidableEq ι] (hw : ∀ ω, 0 ≤ w ω) (h1 : ∑ ω, w ω = 1)
    (F : Ω → Finset α) (Good : (ι → Ω) → Prop) (B : ℕ)
    (hsym : ∀ (σ : Equiv.Perm ι) x, Good x → Good (x ∘ σ))
    (hB : ∀ x, Good x → (univ.biUnion fun i => F (x i)).card ≤ B) (i : ι) :
    Pr (iid w) (fun x : ι → Ω => Uniq F x i ∧ Good x) ≤ B / Fintype.card ι := by
  have hpos : (0:ℝ) < Fintype.card ι := by
    have : Nonempty ι := ⟨i⟩
    exact_mod_cast Fintype.card_pos
  have hsw : ∀ j, Pr (iid w) (fun x : ι → Ω => Uniq F x i ∧ Good x) ≤
      Pr (iid w) (fun x : ι → Ω => Uniq F x j ∧ Good x) := by
    intro j
    let σ := Equiv.swap i j
    have e : Pr (iid w) (fun x : ι → Ω => Uniq F x j ∧ Good x) =
        Pr (iid w) (fun x : ι → Ω => Uniq F (x ∘ σ) j ∧ Good (x ∘ σ)) := by
      unfold Pr
      symm
      refine Fintype.sum_equiv (Equiv.arrowCongr σ.symm (Equiv.refl Ω)) _ _ fun x => ?_
      have h2 : (Equiv.arrowCongr σ.symm (Equiv.refl Ω)) x = x ∘ σ := by ext; simp
      have h3 : iid w (x ∘ σ) = iid w x := by
        unfold iid; exact Equiv.prod_comp σ (fun k => w (x k))
      rw [h2, h3]
    rw [e]
    refine Pr_mono (iid_nonneg hw) fun x ⟨⟨a, ha, hu⟩, hg⟩ => ⟨⟨a, by simpa [σ] using ha, fun k hk => ?_⟩, hsym σ x hg⟩
    refine hu (σ k) fun h => hk ?_
    have : σ (σ k) = σ i := by rw [h]
    simpa [σ] using this
  rw [le_div_iff₀ hpos]
  calc _ = ∑ _j : ι, Pr (iid w) (fun x : ι → Ω => Uniq F x i ∧ Good x) := by simp [mul_comm]
    _ ≤ ∑ j : ι, Pr (iid w) (fun x : ι → Ω => Uniq F x j ∧ Good x) := sum_le_sum fun j _ => hsw j
    _ ≤ ∑ x : ι → Ω, iid w x * B := by
      unfold Pr; rw [sum_comm]
      refine sum_le_sum fun x _ => ?_
      have hx := iid_nonneg hw x
      by_cases hg : Good x
      · simp only [hg, and_true]
        rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
        have := (uniq_card F x).trans (hB x hg)
        refine mul_le_mul_of_nonneg_left ?_ hx
        exact_mod_cast this
      · simp only [hg, and_false, if_false, sum_const_zero]; positivity
    _ = B := by rw [← sum_mul, iid_sum h1, one_mul]

/-- marginal of a dependent product -/
lemma marginal {S : Type*} [Fintype S] [DecidableEq S] {T : S → Type*} [∀ s, Fintype (T s)]
    (κ : ∀ s, T s → ℝ) (h1 : ∀ s, ∑ y, κ s y = 1) (s : S) (f : T s → ℝ) :
    ∑ t : ∀ s, T s, (∏ u, κ u (t u)) * f (t s) = ∑ y, κ s y * f y := by
  let g : ∀ u, T u → ℝ := Function.update κ s (fun y => κ s y * f y)
  have e : ∀ t : ∀ s, T s, (∏ u, κ u (t u)) * f (t s) = ∏ u, g u (t u) := by
    intro t
    rw [← mul_prod_erase univ _ (mem_univ s), ← mul_prod_erase univ (fun u => g u (t u)) (mem_univ s)]
    have : ∏ u ∈ univ.erase s, g u (t u) = ∏ u ∈ univ.erase s, κ u (t u) :=
      prod_congr rfl fun u hu => by simp [g, Function.update_of_ne (ne_of_mem_erase hu)]
    rw [this]; simp [g]; ring
  simp_rw [e]
  rw [← Fintype.prod_sum, ← mul_prod_erase univ _ (mem_univ s)]
  have : ∏ u ∈ univ.erase s, ∑ y, g u y = 1 :=
    prod_eq_one fun u hu => by simp [g, Function.update_of_ne (ne_of_mem_erase hu), h1]
  rw [this]; simp [g]

/-- a doomed-to-alive flip exists -/
theorem flip_exists (alive : ℕ → Prop) (r : ℕ) (h0 : ¬ alive 0) (hr : alive r) :
    ∃ i < r, ¬ alive i ∧ alive (i+1) := by
  induction r with
  | zero => exact absurd hr h0
  | succ n ih =>
    by_cases h : alive n
    · obtain ⟨i, hi, h'⟩ := ih h; exact ⟨i, by omega, h'⟩
    · exact ⟨n, by omega, h, hr⟩

/-- Union bound for the "weak points" in the proof of Lemma 1: fork points that are seldom used. U s = "s is visited and used", g s = the round errors charged to s. -/
theorem weak_points {S : Type*} [Fintype S] (hw : ∀ ω, 0 ≤ w ω) (U : S → Ω → Prop) (g : S → ℝ)
    (hg : ∀ s, 0 ≤ g s) (c : ℝ) (hc : 0 ≤ c) :
    Pr w (fun ω => ∃ s, U s ω ∧ Pr w (U s) < c * g s) ≤ c * ∑ s, g s := by
  calc _ ≤ Pr w (fun ω => ∃ s ∈ univ, U s ω ∧ Pr w (U s) < c * g s) :=
        Pr_mono hw fun ω ⟨s, h⟩ => ⟨s, mem_univ _, h⟩
    _ ≤ _ := Pr_exists hw _ _
    _ ≤ ∑ s, c * g s := by
        refine sum_le_sum fun s _ => ?_
        by_cases h : Pr w (U s) < c * g s
        · simp only [h, and_true]; exact h.le
        · simp only [h, and_false]; unfold Pr; simp; exact mul_nonneg hc (hg s)
    _ = _ := by rw [mul_sum]

end

section
variable {Ω : Type*} [Fintype Ω] {w : Ω → ℝ}
/-- law of a continuation conditioned on A (arbitrary when A is null) -/
def cond (w : Ω → ℝ) (A : Ω → Prop) (ω : Ω) : ℝ :=
  if Pr w A = 0 then w ω else if A ω then w ω / Pr w A else 0

lemma cond_nonneg (hw : ∀ ω, 0 ≤ w ω) (A ω) : 0 ≤ cond w A ω := by
  unfold cond; have := hw ω; have := Pr_nonneg hw A
  split_ifs <;> positivity

lemma cond_sum (h1 : ∑ ω, w ω = 1) (A) : ∑ ω, cond w A ω = 1 := by
  unfold cond
  by_cases h : Pr w A = 0
  · simp [h, h1]
  · simp only [h, if_false]
    have : ∀ ω, (if A ω then w ω / Pr w A else 0) = (if A ω then w ω else 0) / Pr w A := by
      intro ω; split_ifs <;> simp
    simp_rw [this]; rw [← sum_div]; exact div_self h

lemma Pr_cond (hw : ∀ ω, 0 ≤ w ω) (A B : Ω → Prop) :
    Pr w (fun ω => A ω ∧ B ω) = Pr w A * Pr (cond w A) B := by
  by_cases h : Pr w A = 0
  · rw [h, zero_mul]
    exact le_antisymm (h ▸ Pr_mono hw fun _ h => h.1) (Pr_nonneg hw _)
  · conv_rhs => rw [Pr.eq_def (cond w A), mul_sum]
    unfold cond
    refine sum_congr rfl fun ω _ => ?_
    by_cases hA : A ω <;> by_cases hB : B ω <;> simp [hA, hB, h]
    field_simp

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

/-- numeric form of the tail term -/
theorem tail_num (L N : ℕ) (h : 4 * L ≤ N) : (3:ℝ) ^ L * (2/3) ^ N ≤ Real.exp (-(N:ℝ) / 8) := by
  have e1 : Real.exp (1/8) ≤ 8/7 - 1/200 := by
    have := Real.exp_bound' (x := 1/8) (by norm_num) (by norm_num) (n := 3) (by norm_num)
    refine this.trans ?_
    simp [sum_range_succ, Nat.factorial]; norm_num
  set t := Real.exp (1/8) with ht
  have t0 : 0 < t := Real.exp_pos _
  have e2 : Real.exp (-(N:ℝ) / 8) = (t ^ N)⁻¹ := by
    rw [ht, ← Real.exp_nat_mul, ← Real.exp_neg]; congr 1; ring
  rw [e2, ← one_div, le_div_iff₀ (by positivity), mul_assoc, ← mul_pow]
  have u1 : 2/3 * t ≤ 2/3 * (8/7 - 1/200) := by linarith
  calc _ ≤ 3 ^ L * (2/3 * t) ^ (4 * L) := by
        refine mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by positivity) (by linarith) h) (by positivity)
    _ = (3 * (2/3 * t) ^ 4) ^ L := by rw [mul_pow 3, pow_mul]
    _ ≤ 1 := by
        refine pow_le_one₀ (by positivity) ?_
        have : (2/3 * t) ^ 4 ≤ (2/3 * (8/7 - 1/200)) ^ 4 := pow_le_pow_left₀ (by positivity) u1 4
        norm_num at this ⊢; linarith

/-- grinding: if a query state is asked with mass a s and becomes a fork point with mass
g (rd s) * a s, the main term is at most eps* times the expected number of queries -/
theorem grind_term {S : Type*} [Fintype S] (rd : S → ℕ) (eps g : ℕ → ℝ) (a v : S → ℝ) (e Q : ℝ)
    (ha : ∀ s, 0 ≤ a s) (hv : ∀ s, v s = g (rd s) * a s) (he : ∀ i, eps i * g i ≤ e) (e0 : 0 ≤ e)
    (hQ : ∑ s, a s ≤ Q) : ∑ s, eps (rd s) * v s ≤ Q * e := by
  calc _ ≤ ∑ s, a s * e := sum_le_sum fun s _ => by
        rw [hv, ← mul_assoc, mul_comm]; exact mul_le_mul_of_nonneg_left (he _) (ha s)
    _ ≤ _ := by rw [← sum_mul]; exact mul_le_mul_of_nonneg_right hQ e0

/-- transcript prefix of i rounds -/
def tr {A C : Type*} (i : ℕ) (a : ℕ → A) (c : ℕ → C) : List (A × C) :=
  (List.range i).map fun j => (a j, c j)

lemma tr_congr {A C : Type*} {i : ℕ} {a a' : ℕ → A} {c c' : ℕ → C}
    (h : ∀ j < i, a j = a' j) (h' : ∀ j < i, c j = c' j) : tr i a c = tr i a' c' :=
  List.map_congr_left fun j hj => by
    have := List.mem_range.1 hj; rw [h j this, h' j this]

lemma tr_succ {A C : Type*} (i : ℕ) (a : ℕ → A) (c : ℕ → C) :
    tr (i+1) a c = tr i a c ++ [(a i, c i)] := by simp [tr, List.range_succ]

/-- An opening adversary together with an IOP with a state function
(the round errors are promised separately, in TwoM). Rounds are 0..r-1; round i carries Pi_(i+1) and rho_(i+1).
The instance x is a function of the first fork point s (x is fixed in the first query). default : Sym is the erased symbol.
Ω = complete runs (main line and coins of Out), S = fork-point states. -/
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
  eps : ℕ → ℝ
  heps : ∀ i, 0 ≤ eps i
  opened_acc : ∀ s ω, use s ω → ∀ a : ℕ → Pos → Sym,
    (∀ i < r, ∀ p ∈ opn s ω i, a i p = sym s ω i p) → acc s (tr r a fun i => rho (σ s ω i) ω)
  alive_empty_false : ∀ s, ¬ alive s []
  acc_imp_alive : ∀ s a c, acc s (tr r a c) → alive s (tr r a c)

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
/-- The collision event (the page has K = 1): the useful runs in A contain K+1 preimages of the digest, or two openings of one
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

/-- unconditional mass of gamma(s0) -/
def gamma (K : ℕ) (s0 : S) : ℝ :=
  ∑ s ∈ univ.filter (fun s => m.anc s 0 = s0), K * (m.eps (m.rd s) * Pr m.w (m.vis s))

/-- the transcript of run ω filled from the tables A (missing = erased) -/
def fillA (A : S → Finset Ω) (s0 : S) (ω : Ω) : ℕ → Pos → Sym := fun j =>
  m.look (m.σ s0 ω j) (A (m.σ s0 ω j)) (m.tup (m.σ s0 ω j) ω)
def coins (s0 : S) (ω : Ω) : ℕ → C := fun i => m.rho (m.σ s0 ω i) ω

/-- stale_tables, for EVERY family of tables. ok pre a = "E finds a witness on the prefix (pre, a)";
eps i is promised only when E fails on the prefix. -/
theorem stale_tables (K : ℕ) (s0 : S) (A : S → Finset Ω)
    (ok : List ((Pos → Sym) × C) → (Pos → Sym) → Prop)
    (alive_step_bound : ∀ i a c, i < m.r → ¬ ok (tr i a c) (a i) → ¬ m.alive s0 (tr i a c) →
      Pr (m.μ i) (fun ρ => m.alive s0 (tr i a c ++ [(a i, ρ)])) ≤ m.eps i) :
    Pr m.w (fun ω => m.use s0 ω ∧
      (∀ i < m.r, ¬ ok (tr i (m.fillA A s0 ω) (m.coins s0 ω)) (m.fillA A s0 ω i)) ∧
      ∀ i < m.r, m.Stale K (m.σ s0 ω i) (A (m.σ s0 ω i)) ω)
      ≤ m.gamma K s0 := by
  let st : S → List Root → ℕ → Pos → Sym :=
    fun s τ j => m.look (m.anc s j) (A (m.anc s j)) (τ.take (j+1))
  let cand : S → Finset (List Root) := fun s =>
    (m.Tups s (A s)).filter fun τ => (m.Tups s (A s)).card ≤ K ∧ m.rd s < m.r ∧
      ¬ ok (tr (m.rd s) (st s τ) (m.ch s)) (st s τ (m.rd s)) ∧ ¬ m.alive s0 (tr (m.rd s) (st s τ) (m.ch s))
  let B : S → List Root → C → Prop := fun s τ ρ =>
    m.alive s0 (tr (m.rd s) (st s τ) (m.ch s) ++ [(st s τ (m.rd s), ρ)])
  calc _ ≤ Pr m.w (fun ω => ∃ s ∈ univ.filter (fun s => m.anc s 0 = s0),
            ∃ τ ∈ cand s, m.vis s ω ∧ B s τ (m.rho s ω)) := by
        refine Pr_mono m.hw fun ω ⟨hu, hok, hs⟩ => ?_
        let a : ℕ → Pos → Sym := fun j =>
          m.look (m.σ s0 ω j) (A (m.σ s0 ω j)) (m.tup (m.σ s0 ω j) ω)
        let c : ℕ → C := fun i => m.rho (m.σ s0 ω i) ω
        have hacc : m.alive s0 (tr m.r a c) := by
          refine m.acc_imp_alive _ _ _ (m.opened_acc s0 ω hu a fun i hi p hp => ?_)
          have := m.stale_look (m.U_σ hu hi) (hs i hi) (p := p)
            (by unfold op; rwa [m.anc0 hu hi, m.σrd _ _ hu i hi])
          rw [show a i p = _ from this]
          unfold sy; rw [m.anc0 hu hi, m.σrd _ _ hu i hi]
        obtain ⟨i, hi, hd, hal⟩ := flip_exists (fun i => m.alive s0 (tr i a c)) m.r
          (by simpa [tr] using m.alive_empty_false s0) hacc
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
        · rw [hrd, htr, hst i le_rfl]; exact hok i hi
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
              exact mul_le_mul_of_nonneg_right (alive_step_bound _ _ _ h1 h2 h3) (Pr_nonneg m.hw _)
          _ ≤ _ := by
              rw [sum_const, nsmul_eq_mul]
              refine mul_le_mul_of_nonneg_right ?_ hn
              have : (cand s).card ≤ K := by
                rcases (cand s).eq_empty_or_nonempty with h | ⟨τ, hτ⟩
                · simp [h]
                · exact (card_filter_le _ _).trans (mem_filter.1 hτ).2.1
              exact_mod_cast this

/-- law of a useful continuation from s -/
def smp (s : S) : Ω → ℝ := cond m.w (m.U s)

/-- sample_cover in the model -/
theorem sample_cover (K M : ℕ) (s : S) :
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

/-- the independent tables Fill(s) -/
abbrev Tabs (M : ℕ → ℕ) := ∀ s : S, Fin (M (m.rd s)) → Ω
def W (M : ℕ → ℕ) (t : m.Tabs M) : ℝ := ∏ s, iid (m.smp s) (t s)

/-- run ω, used at s0, collides with its tables at some round ≥ lo (two different openings, or more than K digest preimages) -/
def Late (lo K : ℕ) (M : ℕ → ℕ) (s0 : S) (t : m.Tabs M) (ω : Ω) : Prop :=
  ∃ i, lo ≤ i ∧ i < m.r ∧ m.Coll K (m.σ s0 ω i) (insert ω (univ.image (t (m.σ s0 ω i))))

/-- unconditional mass of beta(s0) -/
def beta (lo K : ℕ) (M : ℕ → ℕ) (s0 : S) : ℝ :=
  ∑ t : m.Tabs M, m.W M t * Pr m.w (fun ω => m.use s0 ω ∧ m.Late lo K M s0 t ω)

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

/-- generic step: rounds ≥ lo use the Fill tables; below lo the event bad itself gives staleness -/
theorem gen_step (lo K : ℕ) (M : ℕ → ℕ) (s0 : S) (A : m.Tabs M → S → Finset Ω)
    (bad : m.Tabs M → Ω → Prop)
    (hA : ∀ t s, lo ≤ m.rd s → A t s = univ.image (t s))
    (hbad : ∀ t ω, m.use s0 ω → bad t ω → ∀ i < m.r, i < lo →
      m.Stale K (m.σ s0 ω i) (A t (m.σ s0 ω i)) ω)
    (hc2 : ∀ t, Pr m.w (fun ω => m.use s0 ω ∧ bad t ω ∧
      ∀ i < m.r, m.Stale K (m.σ s0 ω i) (A t (m.σ s0 ω i)) ω) ≤ m.gamma K s0) :
    ∑ t : m.Tabs M, m.W M t * Pr m.w (fun ω => m.use s0 ω ∧ bad t ω)
      ≤ m.gamma K s0 + m.beta lo K M s0 + (∑ i ∈ Ico lo m.r, m.mu K M i) * Pr m.w (m.use s0) := by
  let I : ℕ → Finset S := fun i => univ.filter (fun s => m.anc s 0 = s0 ∧ m.rd s = i)
  let ms : ∀ s, (Fin (M (m.rd s)) → Ω) → ℝ := fun s x => Pr m.w (fun ω => m.U s ω ∧
      (¬ m.Coll K s (insert ω (univ.image x)) ∧ ¬ m.prs s ω ⊆ m.Prs s (univ.image x)))
  have ht : ∀ t : m.Tabs M, Pr m.w (fun ω => m.use s0 ω ∧ bad t ω) ≤
      m.gamma K s0 + Pr m.w (fun ω => m.use s0 ω ∧ m.Late lo K M s0 t ω)
        + ∑ i ∈ Ico lo m.r, ∑ s ∈ I i, ms s (t s) := by
    intro t
    have c2 := hc2 t
    have c3 : Pr m.w (fun ω => ∃ i ∈ Ico lo m.r, ∃ s ∈ I i, m.U s ω ∧
      (¬ m.Coll K s (insert ω (univ.image (t s))) ∧ ¬ m.prs s ω ⊆ m.Prs s (univ.image (t s))))
        ≤ ∑ i ∈ Ico lo m.r, ∑ s ∈ I i, ms s (t s) :=
      (Pr_exists m.hw _ _).trans (sum_le_sum fun i _ => Pr_exists m.hw _ _)
    refine le_trans ?_ (add_le_add (add_le_add c2 le_rfl) c3)
    refine le_trans ?_ (add_le_add (Pr_or m.hw _ _) le_rfl)
    refine le_trans ?_ (Pr_or m.hw _ _)
    refine Pr_mono m.hw fun ω ⟨hu, hs⟩ => ?_
    by_cases hl : m.Late lo K M s0 t ω
    · exact Or.inl (Or.inr ⟨hu, hl⟩)
    by_cases hz : ∀ i < m.r, m.Stale K (m.σ s0 ω i) (A t (m.σ s0 ω i)) ω
    · exact Or.inl (Or.inl ⟨hu, hs, hz⟩)
    right
    push Not at hz
    obtain ⟨i, hi, hz⟩ := hz
    have hi0 : lo ≤ i := by
      by_contra hlt; exact hz (hbad t ω hu hs i hi (by omega))
    have hc : ¬ m.Coll K (m.σ s0 ω i) (insert ω (univ.image (t (m.σ s0 ω i)))) :=
      fun h => hl ⟨i, hi0, hi, h⟩
    refine ⟨i, mem_Ico.2 ⟨hi0, hi⟩, m.σ s0 ω i,
      mem_filter.2 ⟨mem_univ _, m.anc0 hu hi, m.σrd _ _ hu i hi⟩, m.U_σ hu hi, hc, fun h => hz ?_⟩
    rw [hA t _ (by rw [m.σrd _ _ hu i hi]; exact hi0)]
    exact ⟨hc, h⟩
  calc _ ≤ _ := sum_le_sum fun t _ => mul_le_mul_of_nonneg_left (ht t) (m.W_nonneg M t)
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
              exact m.sample_cover K _ s
          _ ≤ _ := by
              rw [← mul_sum]
              exact mul_le_mul_of_nonneg_left (m.U_disj s0 i) (by unfold mu; positivity)

lemma U_use {s ω'} (h : m.use s ω') : m.U s = m.use s ∧ m.rd s = 0 := by
  have h1 := m.anc0 h m.rpos
  have h2 := m.σrd _ _ h 0 m.rpos
  rw [m.σ0 _ _ h] at h1 h2
  refine ⟨funext fun ω => propext ?_, h2⟩
  unfold U; rw [h1, h2]
  exact ⟨fun h => h.1, fun h => ⟨h, m.rpos, m.σ0 _ _ h⟩⟩

lemma exists_of_pos {A : Ω → Prop} (h : Pr m.w A ≠ 0) : ∃ ω, A ω := by
  by_contra h'; push Not at h'; exact h (sum_eq_zero fun ω _ => if_neg (h' ω))

/-- probability that, with Fill tables and one fresh useful continuation y s per point s, some point used by the run has a continuation that collides with its tables at a round ≥ lo -/
def a2 (lo K : ℕ) (M : ℕ → ℕ) : ℝ :=
  ∑ t : m.Tabs M, m.W M t * ∑ y : S → Ω, (∏ s, m.smp s (y s)) *
    Pr m.w (fun ω => ∃ s, m.use s ω ∧ m.use s (y s) ∧ m.Late lo K M s t (y s))

lemma rare_use_bound (lo K M) : Pr m.w (fun ω => ∃ s, m.use s ω ∧ Pr m.w (m.use s) < 8 * m.beta lo K M s)
    ≤ 8 * m.a2 lo K M := by
  have hy : ∀ y : S → Ω, 0 ≤ ∏ s, m.smp s (y s) := fun y =>
    prod_nonneg fun s _ => cond_nonneg m.hw _ _
  have e : m.a2 lo K M = ∑ ω, m.w ω * ∑ t : m.Tabs M, m.W M t * ∑ y : S → Ω, (∏ s, m.smp s (y s)) *
      (if ∃ s, m.use s ω ∧ m.use s (y s) ∧ m.Late lo K M s t (y s) then 1 else 0) := by
    unfold a2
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
  let g : ℝ := ∑ t : m.Tabs M, m.W M t * Pr (m.smp s) (fun ω => m.use s ω ∧ m.Late lo K M s t ω)
  have hb : m.beta lo K M s = Pr m.w (m.use s) * g := by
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

end Model

/-- 2m-RBR: extractor E(x, Pi_1, rho_1, Pi_2); round 1 has error eps for EVERY Pi_1;
a later round has error eps whenever E's output is no witness; Pi_2 is read in full. -/
structure TwoM {Ω S C Root Pos Sym : Type} [Fintype Ω] [Fintype C]
    (m : Model Ω S C Root Pos Sym) (Wit : Type) where
  Rel : S → Wit → Prop
  E : S → (Pos → Sym) → C → (Pos → Sym) → Wit
  first : ∀ s a, Pr (m.μ 0) (fun ρ => m.alive s [(a, ρ)]) ≤ m.eps 0
  later : ∀ s i a c, 0 < i → i < m.r → ¬ Rel s (E s (a 0) (c 0) (a 1)) → ¬ m.alive s (tr i a c) →
    Pr (m.μ i) (fun ρ => m.alive s (tr i a c ++ [(a i, ρ)])) ≤ m.eps i
  /-- Pi_2 is read in full -/
  full : ∀ s ω, m.use s ω → 1 < m.r → m.posns 1 ⊆ m.opn s ω 1
  /-- Pi_2 is a string on posns 1 -/
  loc : ∀ s a c b b', (∀ p ∈ m.posns 1, b p = b' p) → E s a c b = E s a c b'

inductive Res (Wit : Type) | wit (u : Wit) | coll | cap
def Res.isWit {Wit : Type} : Res Wit → Prop
  | .wit _ => True
  | _ => False

namespace TwoM
variable {Ω S C Root Pos Sym Wit : Type} [Fintype Ω] [Fintype C] [Fintype S] [Inhabited Sym]
  {m : Model Ω S C Root Pos Sym} (e : TwoM m Wit)

/-- E on (table A read at the sample's root, missing = erased; the sample's rho_1, Pi_2) -/
def out (s : S) (A : Finset Ω) (ω : Ω) : Wit :=
  e.E s (m.look s A (m.tup s ω)) (m.rho s ω) (m.sym s ω 1)
def Win (s : S) (A : Finset Ω) (ω : Ω) : Prop := e.Rel s (e.out s A ω)

/-- the promise as a predicate of the prefix -/
def ok (s : S) : List ((Pos → Sym) × C) → (Pos → Sym) → Prop
  | [], _ => False
  | [x], b => e.Rel s (e.E s x.1 x.2 b)
  | x :: y :: _, _ => e.Rel s (e.E s x.1 x.2 y.1)

lemma ok_tr (s i) (a : ℕ → Pos → Sym) (c : ℕ → C) :
    e.ok s (tr i a c) (a i) ↔ 0 < i ∧ e.Rel s (e.E s (a 0) (c 0) (a 1)) := by
  rcases i with _ | _ | i
  · simp [tr, ok]
  · simp [tr, ok]
  · simp [tr, ok, List.range_succ_eq_map]

/-- stale_tables for 2m-RBR: the mass of (used, no witness, stale at every round) is ≤ gamma for EVERY table family -/
theorem stale_tables_2m (K : ℕ) (s0 : S) (A : S → Finset Ω) :
    Pr m.w (fun ω => m.use s0 ω ∧ ¬ e.Win s0 (A s0) ω ∧
      ∀ i < m.r, m.Stale K (m.σ s0 ω i) (A (m.σ s0 ω i)) ω) ≤ m.gamma K s0 := by
  refine le_trans (Pr_mono m.hw fun ω ⟨hu, hw, hs⟩ => ⟨hu, fun i hi h => hw ?_, hs⟩)
    (m.stale_tables K s0 A (e.ok s0) fun i a c hi h1 h2 => ?_)
  swap
  · obtain ⟨h0, h⟩ := (e.ok_tr s0 i _ _).1 h
    have h1 : 1 < m.r := by omega
    unfold Win out
    rw [e.loc s0 _ _ (m.sym s0 ω 1) (m.fillA A s0 ω 1)]
    · simpa only [Model.fillA, Model.coins, m.σ0 _ _ hu] using h
    · intro p hp
      have := m.stale_look (m.U_σ hu h1) (hs 1 h1) (p := p)
        (by unfold Model.op; rw [m.anc0 hu h1, m.σrd _ _ hu 1 h1]; exact e.full _ _ hu h1 hp)
      unfold Model.fillA; rw [this]
      unfold Model.sy; rw [m.anc0 hu h1, m.σrd _ _ hu 1 h1]
  · rcases Nat.eq_zero_or_pos i with rfl | h0
    · simpa [tr] using e.first s0 (a 0)
    · exact e.later s0 i a c h0 hi (fun h => h1 ((e.ok_tr s0 i a c).2 ⟨h0, h⟩)) h2

/-- one step: mass of (used, no new pair, no collision, no witness) ≤ gamma + beta + mu P, EVERY table A0 -/
theorem one_step (K : ℕ) (M : ℕ → ℕ) (s0 : S) (A0 : Finset Ω) :
    Pr m.w (fun ω => m.use s0 ω ∧ (m.Stale K s0 A0 ω ∧ ¬ e.Win s0 A0 ω))
      ≤ m.gamma K s0 + m.beta 1 K M s0 + (∑ i ∈ Ico 1 m.r, m.mu K M i) * Pr m.w (m.use s0) := by
  let A : m.Tabs M → S → Finset Ω := fun t s => if m.rd s = 0 then A0 else univ.image (t s)
  have := m.gen_step 1 K M s0 A (fun _ ω => m.Stale K s0 A0 ω ∧ ¬ e.Win s0 A0 ω)
    (fun t s h => if_neg (by omega))
    (fun t ω hu hb i hi h1 => by
      obtain rfl : i = 0 := by omega
      rw [m.σ0 _ _ hu]; simp only [A, (m.U_use hu).2, if_true]; exact hb.1)
    (fun t => le_trans (Pr_mono m.hw fun ω ⟨hu, hb, hs⟩ => ⟨hu, by
      simp only [A, (m.U_use hu).2, if_true]; exact hb.2, hs⟩) (e.stale_tables_2m K s0 (A t)))
  rwa [← sum_mul, Model.W_sum, one_mul] at this

/-- the extractor's loop at s: table A (set of useful samples so far), n samples left. E runs on each new
sample BEFORE its openings are added. -/
def loop (K : ℕ) (s : S) : (n : ℕ) → Finset Ω → (Fin n → Ω) → Res Wit
  | 0, A, _ => if m.Coll K s A then .coll else .cap
  | n+1, A, x => if m.Coll K s A then .coll else
      if e.Win s A (x 0) then .wit (e.out s A (x 0)) else loop K s n (insert (x 0) A) (Fin.tail x)

/-- what the loop returns is a witness for the instance of s -/
theorem loop_wit (K s) : ∀ n A x u, e.loop K s n A x = .wit u → e.Rel s u := by
  intro n
  induction n with
  | zero => intro A x u h; unfold loop at h; split_ifs at h
  | succ n ih =>
    intro A x u h; unfold loop at h
    split_ifs at h with h1 h2
    · cases h; exact h2
    · exact ih _ _ _ h

/-- what the loop returns is the decoder's output on one sample and a table of samples that it holds -/
theorem loop_out (K s) : ∀ n A x u, e.loop K s n A x = .wit u →
    ∃ (B : Finset Ω) (i : Fin n), (∀ ω ∈ B, ω ∈ A ∨ ∃ j, x j = ω) ∧ u = e.out s B (x i) := by
  intro n
  induction n with
  | zero => intro A x u h; unfold loop at h; split_ifs at h
  | succ n ih =>
    intro A x u h; unfold loop at h
    split_ifs at h with h1 h2
    · cases h; exact ⟨A, 0, fun _ h => .inl h, rfl⟩
    · obtain ⟨B, i, hB, hu⟩ := ih _ _ _ h
      refine ⟨B, i.succ, fun ω hω => ?_, hu⟩
      rcases hB ω hω with h | ⟨j, h⟩
      · exact (mem_insert.1 h).elim (fun h => .inr ⟨0, h.symm⟩) .inl
      · exact .inr ⟨j.succ, h⟩

/-- the loop reports a collision only if the samples that it holds contain one -/
theorem loop_coll (K s) : ∀ n A x, e.loop K s n A x = .coll →
    ∃ B : Finset Ω, (∀ ω ∈ B, ω ∈ A ∨ ∃ i, x i = ω) ∧ m.Coll K s B := by
  intro n
  induction n with
  | zero => intro A x h; unfold loop at h; split_ifs at h with h1; exact ⟨A, fun _ h => .inl h, h1⟩
  | succ n ih =>
    intro A x h; unfold loop at h
    split_ifs at h with h1 h2
    · exact ⟨A, fun _ h => .inl h, h1⟩
    · obtain ⟨B, hB, hc⟩ := ih _ _ h
      refine ⟨B, fun ω hω => ?_, hc⟩
      rcases hB ω hω with h | ⟨i, h⟩
      · exact (mem_insert.1 h).elim (fun h => .inr ⟨0, h.symm⟩) .inl
      · exact .inr ⟨i.succ, h⟩

lemma loop_cap (K s n A x) (h : e.loop K s n A x = .cap) : ¬ m.Coll K s A := by
  intro hc
  cases n <;> (unfold loop at h; rw [if_pos hc] at h; cases h)

/-- tail bound for the loop -/
theorem tail (K : ℕ) (s : S) (q : Ω → ℝ) (hq : ∀ ω, 0 ≤ q ω) (q1 : ∑ ω, q ω = 1)
    (hs : ∀ A, Pr q (fun ω => m.Stale K s A ω ∧ ¬ e.Win s A ω) ≤ 1/2) :
    ∀ n A, Pr (iid q) (fun x : Fin n → Ω => e.loop K s n A x = .cap)
      ≤ 3 ^ (K * (m.posns (m.rd s)).card) / 3 ^ (m.Prs s A).card * (2/3) ^ n := by
  have dead : ∀ n A, ¬ (¬ m.Coll K s A) →
      Pr (iid q) (fun x : Fin n → Ω => e.loop K s n A x = .cap) = 0 := fun n A h =>
    sum_eq_zero fun x _ => if_neg fun h' => h (e.loop_cap K s n A x h')
  intro n
  induction n with
  | zero =>
    intro A
    by_cases h : ¬ m.Coll K s A
    · calc _ ≤ Pr (iid q) (fun x : Fin 0 → Ω => True) := Pr_mono (iid_nonneg hq) fun _ _ => trivial
        _ = 1 := by unfold Pr; simp [iid]
        _ ≤ _ := by
          rw [pow_zero, mul_one, le_div_iff₀ (by positivity), one_mul]
          exact pow_le_pow_right₀ (by norm_num) (m.Prs_card h)
    · rw [dead _ _ h]; positivity
  | succ n ih =>
    intro A
    by_cases h : ¬ m.Coll K s A
    swap
    · rw [dead _ _ h]; positivity
    set b : ℝ := 3 ^ (K * (m.posns (m.rd s)).card) / 3 ^ (m.Prs s A).card * (2/3) ^ n with hb
    have hb0 : 0 ≤ b := by positivity
    have e1 : Pr (iid q) (fun x : Fin (n+1) → Ω => e.loop K s (n+1) A x = .cap) =
        ∑ ω, q ω * (if e.Win s A ω then 0 else
          Pr (iid q) (fun x : Fin n → Ω => e.loop K s n (insert ω A) x = .cap)) := by
      rw [Pr_eq, iid_cons]
      refine sum_congr rfl fun ω _ => ?_
      rw [Pr_eq]
      by_cases hw : e.Win s A ω
      · simp [loop, h, hw]
      · simp only [loop, h, hw, if_false, Fin.cons_zero, Fin.tail_cons]
    have hsub : ∀ ω, m.Prs s A ⊆ m.Prs s (insert ω A) := fun ω =>
      biUnion_subset_biUnion_of_subset_left _ (subset_insert _ _)
    have step : ∀ ω, Pr (iid q) (fun x : Fin n → Ω => e.loop K s n (insert ω A) x = .cap)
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
        · rw [dead _ _ (fun h => h hc)]; positivity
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
    have step2 : ∀ ω, (if e.Win s A ω then 0 else
          Pr (iid q) (fun x : Fin n → Ω => e.loop K s n (insert ω A) x = .cap))
        ≤ b / 3 + (if m.Stale K s A ω ∧ ¬ e.Win s A ω then 1 else 0) * (2 * b / 3) := by
      intro ω
      by_cases hw : e.Win s A ω
      · simp only [hw, if_true, not_true, and_false, if_false]; positivity
      · simpa only [hw, if_false, not_false_iff, and_true] using step ω
    rw [e1]
    calc _ ≤ ∑ ω, q ω * (b / 3 + (if m.Stale K s A ω ∧ ¬ e.Win s A ω then 1 else 0) * (2 * b / 3)) :=
          sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (step2 ω) (hq ω)
      _ = b / 3 + Pr q (fun ω => m.Stale K s A ω ∧ ¬ e.Win s A ω) * (2 * b / 3) := by
          simp_rw [mul_add, sum_add_distrib, ← mul_assoc]
          rw [← sum_mul, ← sum_mul, q1, one_mul, Pr_eq]
          congr!
      _ ≤ b / 3 + 1/2 * (2 * b / 3) := by
          have := hs A; gcongr
      _ = _ := by rw [hb, pow_succ]; ring

/-- probability that, for some used first-round point, the extractor's loop ends in a result satisfying R -/
def ext (K N : ℕ) (R : Res Wit → Prop) : ℝ :=
  ∑ z : m.Tabs (fun _ => N), m.W _ z * Pr m.w (fun ω => ∃ s, m.use s ω ∧ R (e.loop K s N ∅ (z s)))

/-- extract_bound, probability part, any number of rounds and proofs -/
theorem extract_bound_raw (K N : ℕ) (M : ℕ → ℕ) (hM : ∑ i ∈ Ico 1 m.r, m.mu K M i ≤ 1/8) :
    e.ext K N (fun r => ¬ r.isWit) ≤
      4 * (K * ∑ s, m.eps (m.rd s) * Pr m.w (m.vis s))
      + (∑ s, Pr m.w (m.use s)) * (3 ^ (K * (m.posns 0).card) * (2/3) ^ N)
      + e.ext K N (· = .coll) + 8 * m.a2 1 K M := by
  let strong : S → Prop := fun s =>
    4 * m.gamma K s ≤ Pr m.w (m.use s) ∧ 8 * m.beta 1 K M s ≤ Pr m.w (m.use s)
  have hg : ∀ s, 0 ≤ m.gamma K s := fun s => sum_nonneg fun u _ =>
    mul_nonneg (by positivity) (mul_nonneg (m.heps _) (Pr_nonneg m.hw _))
  have f1 := weak_points m.hw m.use (m.gamma K) hg 4 (by norm_num)
  have gs : ∑ s, m.gamma K s = K * ∑ s, m.eps (m.rd s) * Pr m.w (m.vis s) := by
    unfold Model.gamma; rw [sum_fiberwise univ (fun s => m.anc s 0), mul_sum]
  rw [gs] at f1
  have f2 := m.rare_use_bound 1 K M
  let cp : ∀ s, (Fin N → Ω) → ℝ := fun s x =>
    Pr m.w (fun ω => m.use s ω ∧ (strong s ∧ e.loop K s N ∅ x = .cap))
  have hz : ∀ z : m.Tabs (fun _ => N),
      Pr m.w (fun ω => ∃ s, m.use s ω ∧ ¬ (e.loop K s N ∅ (z s)).isWit) ≤
      4 * (K * ∑ s, m.eps (m.rd s) * Pr m.w (m.vis s)) + ∑ s, cp s (z s)
      + Pr m.w (fun ω => ∃ s, m.use s ω ∧ e.loop K s N ∅ (z s) = .coll) + 8 * m.a2 1 K M := by
    intro z
    refine le_trans ?_ (add_le_add (add_le_add (add_le_add f1 (Pr_exists m.hw univ _)) le_rfl) f2)
    refine le_trans ?_ (add_le_add (add_le_add (Pr_or m.hw _ _) le_rfl) le_rfl)
    refine le_trans ?_ (add_le_add (Pr_or m.hw _ _) le_rfl)
    refine le_trans ?_ (Pr_or m.hw _ _)
    refine Pr_mono m.hw fun ω ⟨s, hu, hr⟩ => ?_
    by_cases h1 : Pr m.w (m.use s) < 4 * m.gamma K s
    · exact Or.inl (Or.inl (Or.inl ⟨s, hu, h1⟩))
    by_cases h2 : Pr m.w (m.use s) < 8 * m.beta 1 K M s
    · exact Or.inr ⟨s, hu, h2⟩
    cases h : e.loop K s N ∅ (z s) with
    | wit u => exact absurd (by rw [h]; trivial) hr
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
    have e1 : ∑ x : Fin N → Ω, iid (m.smp s) x * cp s x = Pr m.w (m.use s) *
        Pr (iid (m.smp s)) (fun x : Fin N → Ω => e.loop K s N ∅ x = .cap) := by
      rw [Pr_eq (w := iid (m.smp s)), mul_sum]
      refine sum_congr rfl fun x _ => ?_
      rw [mul_left_comm]; congr 1
      by_cases h : e.loop K s N ∅ x = .cap
      · simp [cp, h, hst]
      · simp [cp, h, Pr]
    rw [e1]
    rcases hP.eq_or_lt with h0 | h0
    · rw [← h0]; simp
    obtain ⟨ω', hu⟩ := m.exists_of_pos h0.ne'
    refine mul_le_mul_of_nonneg_left ?_ hP
    have := e.tail K s (m.smp s) (cond_nonneg m.hw _) (cond_sum m.w1 _) (fun A => by
      have o := e.one_step K M s A
      rw [Pr_cond m.hw] at o
      unfold Model.smp; rw [(m.U_use hu).1]
      have h3 := mul_le_mul_of_nonneg_right hM hP
      have h4 := hst.1; have h5 := hst.2
      refine le_of_mul_le_mul_left ?_ h0
      linarith) N ∅
    rw [(m.U_use hu).2] at this
    simpa [Model.Prs] using this
  unfold ext
  refine (sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (hz z) (m.W_nonneg _ z)).trans ?_
  simp_rw [mul_add, sum_add_distrib]
  rw [← sum_mul, ← sum_mul, Model.W_sum, one_mul, one_mul]
  refine add_le_add (add_le_add (add_le_add le_rfl ?_) le_rfl) le_rfl
  simp_rw [mul_sum]
  rw [sum_comm, sum_mul]
  refine sum_le_sum fun s _ => ?_
  unfold Model.W
  rw [marginal (fun s (x : Fin N → Ω) => iid (m.smp s) x) (fun s => iid_sum (cond_sum m.w1 _)) s (cp s)]
  exact hcp s

/-- The one-fork bound: N ≥ 4K·#(posns 0) samples in the first round, and M i + 1 ≥ 8(r − 1)K·#(posns i) in each later round i. -/
theorem extract_bound (K N : ℕ) (M : ℕ → ℕ)
    (hN : 4 * (K * (m.posns 0).card) ≤ N)
    (hM : ∀ i ∈ Ico 1 m.r, 8 * (m.r - 1) * (K * (m.posns i).card) ≤ M i + 1) :
    e.ext K N (fun r => ¬ r.isWit) ≤
      4 * (K * ∑ s, m.eps (m.rd s) * Pr m.w (m.vis s))
      + (∑ s, Pr m.w (m.use s)) * Real.exp (-(N:ℝ) / 8)
      + e.ext K N (· = .coll) + 8 * m.a2 1 K M := by
  have hmu : ∑ i ∈ Ico 1 m.r, m.mu K M i ≤ 1/8 := by
    rcases Nat.eq_zero_or_pos (m.r - 1) with h | h
    · rw [Ico_eq_empty (by omega)]; simp
    have hr : (0:ℝ) < (m.r - 1 : ℕ) := by exact_mod_cast h
    calc _ ≤ ∑ _i ∈ Ico 1 m.r, 1 / (8 * ((m.r - 1 : ℕ):ℝ)) := by
          refine sum_le_sum fun i hi => ?_
          unfold Model.mu
          rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, mul_comm]
          exact_mod_cast hM i hi
      _ = _ := by rw [sum_const, Nat.card_Ico, nsmul_eq_mul]; field_simp
  refine (e.extract_bound_raw K N M hmu).trans ?_
  have := mul_le_mul_of_nonneg_left (tail_num _ _ hN)
    (sum_nonneg fun s (_ : s ∈ univ) => Pr_nonneg m.hw (m.use s))
  linarith

/-- the form in terms of queries: 4 K Q eps* + n e^(-N/8) + a_1 + 8 a_2; a s = mass of asking the query of s,
g i = 2^-b_i, Q ≥ expected number of queries, eps* ≥ eps_i g_i -/
theorem extract_bound_queries (K N : ℕ) (M : ℕ → ℕ)
    (hN : 4 * (K * (m.posns 0).card + 1) ≤ N)
    (hM : ∀ i ∈ Ico 1 m.r, 8 * (m.r - 1) * (K * (m.posns i).card) ≤ M i + 1)
    (g : ℕ → ℝ) (a : S → ℝ) (es Q : ℝ) (ha : ∀ s, 0 ≤ a s)
    (hv : ∀ s, Pr m.w (m.vis s) = g (m.rd s) * a s) (he : ∀ i, m.eps i * g i ≤ es) (e0 : 0 ≤ es)
    (hQ : ∑ s, a s ≤ Q) :
    e.ext K N (fun r => ¬ r.isWit) ≤ 4 * K * Q * es
      + (∑ s, Pr m.w (m.use s)) * Real.exp (-(N:ℝ) / 8)
      + e.ext K N (· = .coll) + 8 * m.a2 1 K M := by
  have h1 := e.extract_bound K N M (by omega) hM
  have h2 := grind_term m.rd m.eps g a (fun s => Pr m.w (m.vis s)) es Q ha hv he e0 hQ
  have h3 := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α := ℝ) K)
  nlinarith

/-- the two collision terms vanish if no set of runs holds a collision -/
theorem collision_terms (K N : ℕ) (M : ℕ → ℕ) (h : ∀ s A, ¬ m.Coll K s A) :
    e.ext K N (· = .coll) = 0 ∧ m.a2 1 K M = 0 := by
  have c : ∀ s n A x, e.loop K s n A x ≠ .coll := fun s n A x hc => (e.loop_coll K s n A x hc).elim fun B hB => h s B hB.2
  constructor
  · simp [ext, Pr, c]
  · simp [Model.a2, Model.Late, Pr, h]
end TwoM

namespace Model
variable {Ω S C Root Pos Sym : Type} [Fintype Ω] [Fintype C] [Fintype S] [Inhabited Sym]
  (m : Model Ω S C Root Pos Sym)

/-- Coll is a (K+1)-collision of the digest in the query of s, or two accepted openings of one
(root, position) to different symbols -/
theorem coll_is_collision {D Prf : Type} (H : List Root → D) (d : S → D)
    (V : Root → Pos → Sym → Prf → Prop) (prf : S → Ω → Pos → Prf)
    (hH : ∀ s ω, m.U s ω → H (m.tup s ω) = d s)
    (hV : ∀ s ω, m.U s ω → ∀ p ∈ m.op s ω, V (m.rt (m.anc s 0) ω (m.rd s)) p (m.sy s ω p) (prf s ω p))
    {K s A} (h : m.Coll K s A) :
    (∃ T : Finset (List Root), K < T.card ∧ ∀ τ ∈ T, H τ = d s ∧ ∃ a ∈ A, τ = m.tup s a) ∨
    ∃ a ∈ A, ∃ b ∈ A, ∃ rt p, V rt p (m.sy s a p) (prf s a p) ∧ V rt p (m.sy s b p) (prf s b p) ∧
      m.sy s a p ≠ m.sy s b p := by
  rcases h with h | ⟨a, ha, b, hb, ua, ub, ht, p, pa, pb, hne⟩
  · refine Or.inl ⟨_, h, fun τ hτ => ?_⟩
    obtain ⟨a, ha, rfl⟩ := mem_image.1 hτ
    exact ⟨hH _ _ (mem_filter.1 ha).2, a, (mem_filter.1 ha).1, rfl⟩
  · refine Or.inr ⟨a, ha, b, hb, _, p, hV s a ua p pa, ?_, hne⟩
    have : m.rt (m.anc s 0) a (m.rd s) = m.rt (m.anc s 0) b (m.rd s) :=
      List.map_inj_left.1 ht _ (List.mem_range.2 (Nat.lt_succ_self _))
    rw [this]; exact hV s b ub p pb
end Model

/-! A small example of the hypotheses (ThreeRound.lean has one for hashed columns), with eps = 0 and every run used: r = 2, Pi_2 depends on rho_1,
E needs Pi_1, rho_1 and Pi_2. none = erased. -/
def toyE (a : Unit → Option Bool) (c : Bool) (b : Unit → Option Bool) : Option Bool :=
  match a (), b () with
  | some x, some y => some (xor x (xor y c))
  | _, _ => none
def toyAl : List ((Unit → Option Bool) × Bool) → Prop
  | [x, y] => toyE x.1 x.2 y.1 = some true
  | _ => False

def toy : Model (Bool × Bool) (Option Bool) Bool Bool Unit (Option Bool) where
  w _ := 1/4
  hw _ := by norm_num
  w1 := by simp
  μ _ _ := 1/2
  r := 2
  rpos := by norm_num
  rd s := if s = none then 0 else 1
  anc s j := if j = 0 then none else s
  ch s _ := s.getD false
  vis s ω := s = none ∨ s = some ω.1
  rho s ω := if s = none then ω.1 else ω.2
  fresh s B := by
    rcases s with _ | _ | _ <;> by_cases h1 : B true <;> by_cases h2 : B false <;>
      simp [Pr, Fintype.sum_prod_type, h1, h2] <;> norm_num
  posns _ := {()}
  use s _ := s = none
  σ _ ω i := if i = 0 then none else some ω.1
  rt _ ω i := if i = 0 then true else ω.1
  opn _ _ _ := {()}
  sym _ ω i _ := if i = 0 then some true else some ω.1
  σ0 s ω h := by simp [h]
  σvis s ω h i hi := by by_cases i = 0 <;> simp [*]
  σrd s ω h i hi := by interval_cases i <;> simp
  σanc s ω h i hi j hj := by interval_cases i <;> interval_cases j <;> simp
  σch s ω h i hi j hj := by interval_cases i <;> interval_cases j <;> simp
  opn_ne _ _ _ _ _ := by simp
  opn_sub _ _ _ _ _ := by simp
  acc _ := toyAl
  alive _ := toyAl
  eps _ := 0
  heps _ := le_rfl
  opened_acc s ω h a ha := by
    have h0 := ha 0 (by norm_num) () (by simp)
    have h1 := ha 1 (by norm_num) () (by simp)
    simp at h0 h1
    simp [tr, List.range_succ, toyAl, toyE, h0, h1]
  alive_empty_false _ := by simp [toyAl]
  acc_imp_alive _ _ _ h := h

def toy2m : TwoM toy (Option Bool) where
  Rel _ u := u = some true
  E _ := toyE
  first s a := by simp [toy, toyAl, Pr]
  later s i a c h0 hi h1 h2 := by
    have : i = 1 := by simp only [toy] at hi; omega
    subst this
    simp [toy, toyAl, Pr, tr, h1]
  full _ _ _ _ := by simp [toy]
  loc s a c b b' h := by
    have : b = b' := funext fun p => h p (by simp [toy])
    rw [this]

#print axioms missing_mass
#print axioms tail_num
#print axioms grind_term
#print axioms Model.sample_cover
#print axioms Model.stale_tables
#print axioms Model.gen_step
#print axioms Model.rare_use_bound
#print axioms TwoM.stale_tables_2m
#print axioms TwoM.one_step
#print axioms TwoM.loop_wit
#print axioms TwoM.loop_out
#print axioms TwoM.loop_coll
#print axioms TwoM.collision_terms
#print axioms TwoM.tail
#print axioms TwoM.extract_bound_raw
#print axioms TwoM.extract_bound
#print axioms TwoM.extract_bound_queries
#print axioms Model.coll_is_collision
#print axioms toy
#print axioms toy2m
end OneForkExtraction
