/-
Framework: uniform probability on finite types, adaptive adversaries as decision
trees, oracles whose answers may depend on the history of queries.
-/
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Basic.Real.Basic
import Mathlib.Data.List.Infix
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

open Classical Finset
namespace DecisionTreeGames

/-- Mean over the uniform distribution on a finite type. -/
noncomputable def avg {Ω : Type*} [Fintype Ω] (f : Ω → ℝ) : ℝ := (∑ ω, f ω) / Fintype.card Ω
noncomputable def ind (p : Prop) : ℝ := if p then 1 else 0
/-- Probability under the uniform distribution on a finite type. -/
noncomputable def Pr {Ω : Type*} [Fintype Ω] (p : Ω → Prop) : ℝ := avg fun ω => ind (p ω)

theorem ind_nonneg (p : Prop) : 0 ≤ ind p := by unfold ind; split_ifs <;> norm_num
theorem ind_pos {p : Prop} (h : p) : ind p = 1 := by simp [ind, h]
theorem ind_neg {p : Prop} (h : ¬ p) : ind p = 0 := by simp [ind, h]
theorem ind_mono {p q : Prop} (h : p → q) : ind p ≤ ind q := by
  by_cases hp : p
  · rw [ind_pos hp, ind_pos (h hp)]
  · rw [ind_neg hp]; exact ind_nonneg _
theorem ind_and (p q : Prop) : ind (p ∧ q) = ind p * ind q := by
  by_cases hp : p <;> by_cases hq : q <;> simp [ind, hp, hq]
theorem ind_or (p q : Prop) : ind (p ∨ q) ≤ ind p + ind q := by
  by_cases hp : p <;> by_cases hq : q <;> simp [ind, hp, hq]
theorem sum_ind {I : Type*} [Fintype I] (p : I → Prop) :
    ∑ i, ind (p i) = ((univ.filter p).card : ℝ) := by
  simp [ind]

section
variable {Ω : Type*} [Fintype Ω]

theorem Pr_eq (p : Ω → Prop) : Pr p = ((univ.filter p).card : ℝ) / Fintype.card Ω := by
  unfold Pr avg; rw [sum_ind]
theorem avg_mono {f g : Ω → ℝ} (h : ∀ ω, f ω ≤ g ω) : avg f ≤ avg g := by
  unfold avg; gcongr with ω; exact h ω
theorem avg_add (f g : Ω → ℝ) : avg (fun ω => f ω + g ω) = avg f + avg g := by
  unfold avg; rw [sum_add_distrib, add_div]
theorem avg_sum {I : Type*} [Fintype I] (f : I → Ω → ℝ) :
    avg (fun ω => ∑ i, f i ω) = ∑ i, avg (f i) := by
  unfold avg; rw [sum_comm, sum_div]
theorem avg_mul (f : Ω → ℝ) (c : ℝ) : avg (fun ω => f ω * c) = avg f * c := by
  unfold avg; rw [← sum_mul]; ring
theorem avg_const [Nonempty Ω] (c : ℝ) : avg (fun _ : Ω => c) = c := by
  unfold avg
  have : (Fintype.card Ω : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp
theorem Pr_mono {p q : Ω → Prop} (h : ∀ ω, p ω → q ω) : Pr p ≤ Pr q :=
  avg_mono fun ω => ind_mono (h ω)
theorem Pr_or (p q : Ω → Prop) : Pr (fun ω => p ω ∨ q ω) ≤ Pr p + Pr q := by
  unfold Pr; rw [← avg_add]; exact avg_mono fun ω => ind_or _ _
theorem Pr_exists {I : Type*} [Fintype I] (p : I → Ω → Prop) :
    Pr (fun ω => ∃ i, p i ω) ≤ ∑ i, Pr (p i) := by
  unfold Pr; rw [← avg_sum]
  refine avg_mono fun ω => ?_
  by_cases h : ∃ i, p i ω
  · obtain ⟨i, hi⟩ := h
    rw [ind_pos ⟨i, hi⟩, ← ind_pos hi]
    exact single_le_sum (f := fun i => ind (p i ω)) (fun _ _ => ind_nonneg _) (mem_univ i)
  · rw [ind_neg h]; exact sum_nonneg fun _ _ => ind_nonneg _

/-- Resampling one component of a uniform sample leaves it uniform. -/
theorem avg_resample {A : Type*} [Fintype A] [Nonempty A] (get : Ω → A) (set : Ω → A → Ω)
    (gs : ∀ ω a, get (set ω a) = a) (ss : ∀ ω a, set (set ω a) (get ω) = ω) (g : Ω → ℝ) :
    avg g = avg fun ω => avg fun a => g (set ω a) := by
  have hA : (Fintype.card A : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have inv : Function.Involutive (fun z : Ω × A => (set z.1 z.2, get z.1)) := by
    intro z; simp [gs, ss]
  have h := Equiv.sum_comp inv.toPerm (fun z : Ω × A => g z.1)
  simp only [Function.Involutive.coe_toPerm, Fintype.sum_prod_type, sum_const, card_univ,
    nsmul_eq_mul] at h
  unfold avg
  rw [← sum_div, h, ← mul_sum]
  congr 1; field_simp

theorem avg_marginal [Nonempty Ω] {A : Type*} [Fintype A] [Nonempty A] (get : Ω → A)
    (set : Ω → A → Ω) (gs : ∀ ω a, get (set ω a) = a) (ss : ∀ ω a, set (set ω a) (get ω) = ω)
    (g : A → ℝ) : avg (fun ω => g (get ω)) = avg g := by
  rw [avg_resample get set gs ss]; simp only [gs]; exact avg_const _

/-- If the bad event forces a resampled component to one value, it costs a factor 1/|A|. -/
theorem Pr_guess {A : Type*} [Fintype A] [Nonempty A] (get : Ω → A) (set : Ω → A → Ω)
    (gs : ∀ ω a, get (set ω a) = a) (ss : ∀ ω a, set (set ω a) (get ω) = ω)
    (B T : Ω → Prop) (tgt : Ω → A) (h : ∀ ω a, B (set ω a) → T ω ∧ a = tgt ω) :
    Pr B ≤ avg fun ω => ind (T ω) * (1 / Fintype.card A) := by
  unfold Pr
  rw [avg_resample get set gs ss]
  refine avg_mono fun ω => ?_
  refine (avg_mono fun a => ind_mono (h ω a)).trans (le_of_eq ?_)
  unfold avg
  simp only [ind_and, ← mul_sum]
  have : ∑ a, ind (a = tgt ω) = 1 := by simp [ind]
  rw [this]; ring

/-- Game hop: an injection from the good samples of one game into the losing samples of another. -/
theorem Pr_hop (Θ : Ω → Ω) (Bad Win : Ω → Prop)
    (inj : ∀ a b, ¬ Bad a → ¬ Bad b → Θ a = Θ b → a = b) (lose : ∀ a, ¬ Bad a → ¬ Win (Θ a)) :
    Pr Win ≤ Pr Bad := by
  rw [Pr_eq, Pr_eq]
  have h : (univ.filter fun a => ¬ Bad a).card ≤ (univ.filter fun a => ¬ Win a).card := by
    apply card_le_card_of_injOn Θ
    · intro a ha; simp at ha ⊢; exact lose a ha
    · intro a ha b hb e; simp at ha hb; exact inj a b ha hb e
  have h1 := card_filter_add_card_filter_not (s := (univ : Finset Ω)) Bad
  have h2 := card_filter_add_card_filter_not (s := (univ : Finset Ω)) Win
  have : (univ.filter Win).card ≤ (univ.filter Bad).card := by omega
  gcongr
end

/-- A deterministic adaptive algorithm with oracle access: a decision tree. -/
inductive Tree (D : Type) (R : D → Type) (α : Type) : Type
  | ret : α → Tree D R α
  | ask : (d : D) → (R d → Tree D R α) → Tree D R α

/-- An oracle may look at the earlier queries (newest first). -/
abbrev Orc (D : Type) (R : D → Type) := List D → (d : D) → R d

namespace Tree
variable {D : Type} {R : D → Type} {α β : Type}

def out (O : Orc D R) : List D → Tree D R α → α
  | _, ret a => a
  | h, ask d k => out O (d :: h) (k (O h d))
/-- All queries made, newest first. -/
def hist (O : Orc D R) : List D → Tree D R α → List D
  | h, ret _ => h
  | h, ask d k => hist O (d :: h) (k (O h d))
def bind : Tree D R α → (α → Tree D R β) → Tree D R β
  | ret a, f => f a
  | ask d k, f => ask d fun r => bind (k r) f

theorem out_bind (O : Orc D R) (t : Tree D R α) (f : α → Tree D R β) (h : List D) :
    out O h (t.bind f) = out O (hist O h t) (f (out O h t)) := by
  induction t generalizing h with
  | ret a => rfl
  | ask d k ih => exact ih _ _
theorem hist_bind (O : Orc D R) (t : Tree D R α) (f : α → Tree D R β) (h : List D) :
    hist O h (t.bind f) = hist O (hist O h t) (f (out O h t)) := by
  induction t generalizing h with
  | ret a => rfl
  | ask d k ih => exact ih _ _

theorem suffix_hist (O : Orc D R) (t : Tree D R α) (h : List D) : h <:+ hist O h t := by
  induction t generalizing h with
  | ret a => exact List.suffix_rfl
  | ask d k ih => exact (List.suffix_cons d h).trans (ih _ _)

/-- Identical until bad. -/
theorem agree (O O' : Orc D R) (t : Tree D R α) (h : List D)
    (H : ∀ g d, d :: g <:+ hist O h t → O g d = O' g d) :
    hist O' h t = hist O h t ∧ out O' h t = out O h t := by
  induction t generalizing h with
  | ret a => exact ⟨rfl, rfl⟩
  | ask d k ih =>
    have e : O h d = O' h d := H h d (suffix_hist O _ _)
    simp only [hist, out, ← e]
    exact ih _ _ H

/-- A query depends only on the answers given before it. -/
theorem pre (O O' : Orc D R) (t : Tree D R α) (h g : List D) (d : D)
    (hd : d :: g <:+ hist O h t) (H : ∀ g' d', d' :: g' <:+ g → O g' d' = O' g' d') :
    d :: g <:+ hist O' h t := by
  induction t generalizing h with
  | ret a => exact hd
  | ask d0 k ih =>
    rcases List.suffix_or_suffix_of_suffix hd (suffix_hist O (k (O h d0)) (d0 :: h)) with h1 | h1
    · exact h1.trans (suffix_hist O' _ _)
    · rcases List.suffix_cons_iff.1 h1 with h2 | h2
      · rw [← h2]; exact suffix_hist O' _ _
      · simp only [hist, ← H h d0 h2]; exact ih _ _ hd

/-- Whether a set of points is touched does not depend on the answers on that set. -/
theorem touch (O O' : Orc D R) (t : Tree D R α) (h : List D) (S : D → Prop)
    (H : ∀ g d, ¬ S d → O g d = O' g d) (hd : ∃ d ∈ hist O h t, S d) :
    ∃ d ∈ hist O' h t, S d := by
  by_contra hn
  have := (agree O' O t h fun g d hs =>
    (H g d fun s => hn ⟨d, hs.subset List.mem_cons_self, s⟩).symm).1
  rw [this] at hd; exact hn hd
end Tree

theorem mem_suffix {D : Type} {d : D} {l : List D} (h : d ∈ l) : ∃ g, d :: g <:+ l := by
  obtain ⟨s, t, rfl⟩ := List.append_of_mem h
  exact ⟨t, List.suffix_append _ _⟩

theorem sum_ind_mem_le {I : Type} [Fintype I] (l : List I) : ∑ i, ind (i ∈ l) ≤ l.length := by
  rw [sum_ind]
  have : (univ.filter fun i => i ∈ l) = l.toFinset := by ext; simp
  have h2 := List.toFinset_card_le l
  rw [← this] at h2
  convert (Nat.cast_le (α := ℝ)).2 h2

/-- Number of hash queries (left summand) in a history. -/
def nHash {I J : Type} (l : List (I ⊕ J)) : ℕ := (l.filterMap Sum.getLeft?).length

theorem charge {I J : Type} [Fintype I] (l : List (I ⊕ J)) (c : I → ℝ) (ε : ℝ) (Q : ℕ)
    (h0 : 0 ≤ ε) (hc : ∀ i, c i ≤ ε) (hQ : nHash l ≤ Q) :
    ∑ i, ind (Sum.inl i ∈ l) * c i ≤ Q * ε := by
  calc ∑ i, ind (Sum.inl i ∈ l) * c i ≤ ∑ i, ind (i ∈ l.filterMap Sum.getLeft?) * ε := by
        refine sum_le_sum fun i _ => ?_
        have : (i ∈ l.filterMap Sum.getLeft?) = (Sum.inl i ∈ l) := by simp
        rw [this]
        exact mul_le_mul_of_nonneg_left (hc i) (ind_nonneg _)
    _ ≤ Q * ε := by
        rw [← sum_mul]
        refine mul_le_mul_of_nonneg_right ((sum_ind_mem_le _).trans ?_) h0
        exact_mod_cast hQ

theorem sum_ind_le_one {I : Type} [Fintype I] (p : I → Prop) (h : ∀ i j, p i → p j → i = j) :
    ∑ i, ind (p i) ≤ 1 := by
  rw [sum_ind]
  have : (univ.filter p).card ≤ 1 := card_le_one.2 fun a ha b hb =>
    h a b (mem_filter.1 ha).2 (mem_filter.1 hb).2
  exact_mod_cast this

end DecisionTreeGames
#print axioms DecisionTreeGames.Pr_guess
#print axioms DecisionTreeGames.Pr_hop
#print axioms DecisionTreeGames.Tree.agree
#print axioms DecisionTreeGames.Tree.pre
#print axioms DecisionTreeGames.Tree.touch
