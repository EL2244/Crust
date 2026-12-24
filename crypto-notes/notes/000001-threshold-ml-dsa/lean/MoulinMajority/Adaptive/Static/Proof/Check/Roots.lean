-- Counterpart under static corruption: `MoulinMajority.Proof.Check.Roots`.
import Moulin.Proof.Majority.Check.Roots
import MoulinMajority.Adaptive.Static.Model.CheckTerms
open Moulin MoulinMajority.Check
noncomputable section
variable [MoulinMajority.Adaptive.Bad]
namespace MoulinMajority.Adaptive
open Classical Finset Moulin.Proof
open Moulin.Engine (nth)
open MoulinMajority.Check (Sums)
open MoulinMajority.Check.Chk (mem_all card_roots_le sum_getElem?)
attribute [local irreducible] instFintypeF4

theorem sum_flatMap_map {α β M : Type} [AddCommMonoid M] (L : List α) (f : α → List β) (g : β → M) :
    ((L.flatMap f).map g).sum = (L.map fun a => ((f a).map g).sum).sum := by
  induction L with
  | nil => simp
  | cons a L ih => simp [List.flatMap_cons, List.sum_append, ih]
theorem sum_zipIdx_fst {α M : Type} [AddCommMonoid M] (f : α → M) (l : List α) (s : ℕ) :
    ((l.zipIdx s).map fun y => f y.1).sum = (l.map f).sum := by
  induction l generalizing s with
  | nil => simp
  | cons a l ih => simp [List.zipIdx_cons, ih]
theorem sum_zipIdx_fin {α M : Type} [AddCommMonoid M] (F : α → ℕ → M) (l : List α) (s : ℕ) :
    ((l.zipIdx s).map fun y => F y.1 y.2).sum = ∑ k : Fin l.length, F l[k] (s + k) := by
  induction l generalizing s with
  | nil => simp
  | cons a l ih =>
    rw [List.zipIdx_cons, List.map_cons, List.sum_cons, ih]
    change _ = ∑ k : Fin (l.length + 1), F (a :: l)[k] (s + k)
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, add_zero, Fin.val_succ]
    congr 1
    exact sum_congr rfl fun k _ => by rw [show s + ((k : ℕ) + 1) = s + 1 + k by omega]; rfl

def prods (l : List OpenedRelation) : List (ℕ × (Affine × Affine)) := l.zipIdx.flatMap fun y => y.1.1.1.map (y.2, ·)
theorem length_prods (l : List OpenedRelation) : (prods l).length = products l := by
  rw [prods, List.length_flatMap, products]
  simpa using sum_zipIdx_fst (fun y : OpenedRelation => y.1.1.length) l 0
theorem claim1_z (v : Dealt) (l : List OpenedRelation) (r : Kp) :
    (claim1 v l r).z = (l.zipIdx.map fun y => (y.1.2 - read v y.1.1.2) • r ^ (y.2 + 1)).sum := rfl
variable {P : Plan} (hS : P.Sized) (v : Dealt) {l : List OpenedRelation} (hl : MoulinMajority.Adaptive.products l ≤ P.products)
  (r₀ : Kp) (τ₂ : Sums) (r₁ : Kp) (τ₄ : Sums) (r₂ : Kp)
include hS hl in
theorem Plan.gap1_eq : P.gap1 v l r₀ = (l.zipIdx.map fun y => (y.1.2 - onPoints (read v) y.1.1) • r₀ ^ (y.2 + 1)).sum := by
  have e : ∑ i ∈ Ico 0 (P.k1 * P.k2), (claim1 v l r₀).x i * (claim1 v l r₀).y i =
      ((prods l).map fun z => (read v z.2.1 * read v z.2.2) • r₀ ^ (z.1 + 1)).sum := by
    rw [← sum_getElem? _ _ ((length_prods l).le.trans (hl.trans hS.1))]
    refine sum_congr rfl fun i _ => ?_
    simp only [claim1, combined]
    change (prods l)[i]?.elim 0 _ * (prods l)[i]?.elim 0 _ = _
    cases (prods l)[i]? with
    | none => simp
    | some z => simp only [Option.elim_some, Algebra.smul_def, map_mul]; ring
  have e' : P.gap1 v l r₀ = (claim1 v l r₀).z - ∑ i ∈ Ico 0 (P.k1 * P.k2), (claim1 v l r₀).x i * (claim1 v l r₀).y i := by
    simp only [Plan.gap1, Fold.gap, InnerProduct.gap, Plan.second, zero_mul]
  rw [e', e, prods, sum_flatMap_map, claim1_z, sub_eq_iff_eq_add, ← List.sum_map_add]
  refine congrArg List.sum (List.map_congr_left fun y _ => ?_)
  simp only [List.map_map, Function.comp_def]
  have h : (y.1.1.1.map fun x => (read v x.1 * read v x.2) • r₀ ^ (y.2 + 1)).sum =
      (y.1.1.1.map fun x => read v x.1 * read v x.2).sum • r₀ ^ (y.2 + 1) := by
    rw [List.sum_smul, List.map_map]; rfl
  rw [h, ← add_smul, onPoints]
  congr 1
  ring
include hS hl in
theorem Plan.gap1_fin : P.gap1 v l r₀ = ∑ k : Fin l.length, (l[k].2 - onPoints (read v) l[k].1) • r₀ ^ (k.val + 1) := by
  rw [Plan.gap1_eq hS v hl, sum_zipIdx_fin (fun (y : OpenedRelation) (k : ℕ) => (y.2 - onPoints (read v) y.1) • r₀ ^ (k + 1)) l 0]
  simp only [zero_add]
theorem Plan.mem_bad0 {r : Kp} : r ∈ P.Bad0 v l ↔ ¬ Met v l ∧ P.gap1 v l r = 0 := mem_all
theorem Plan.mem_bad1 {r : Kp} : r ∈ P.Bad1 v l r₀ τ₂ ↔ P.gap1 v l r₀ ≠ 0 ∧ P.gap3 v l r₀ τ₂ r = 0 := mem_all
theorem Plan.mem_bad2 {r : Kp} : r ∈ P.Bad2 v l r₀ τ₂ r₁ τ₄ ↔ P.gap3 v l r₀ τ₂ r₁ ≠ 0 ∧ P.gap5 v l r₀ τ₂ r₁ τ₄ r = 0 :=
  mem_all
include hS hl in
theorem Plan.Met.gap1 (h : Met v l) : P.gap1 v l r₀ = 0 := by
  rw [Plan.gap1_fin hS v hl]
  refine sum_eq_zero fun k _ => ?_
  have hk : l[k].2 - onPoints (read v) l[k].1 = 0 := sub_eq_zero.2 (h _ (List.getElem_mem k.2)).symm
  rw [hk, zero_smul]
include hS hl in
theorem Plan.card_bad0 : #(P.Bad0 v l) ≤ l.length := by
  by_cases h : Met v l
  · rw [eq_empty_of_forall_notMem fun r hr => ((Plan.mem_bad0 v).1 hr).1 h]; exact Nat.zero_le _
  simp only [Met, not_forall] at h
  obtain ⟨y, hy, hne⟩ := h
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hy
  let d (k : Fin l.length) : Kp := algebraMap Fp Kp (l[k].2 - onPoints (read v) l[k].1)
  let p : Polynomial Kp := ∑ k : Fin l.length, Polynomial.monomial (k.val + 1) (d k)
  have hp : p ≠ 0 := fun h0 => by
    have := congrArg (Polynomial.coeff · (k + 1)) h0
    simp only [p, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Polynomial.coeff_zero, add_left_inj] at this
    rw [sum_eq_single ⟨k, hk⟩ (fun j _ hj => if_neg fun e => hj (Fin.ext e)) (fun h => absurd (mem_univ _) h), if_pos rfl] at this
    exact hne (sub_eq_zero.1 ((algebraMap Fp Kp).injective (this.trans (map_zero _).symm))).symm
  refine (card_roots_le hp fun r hr => ?_).trans
    (Polynomial.natDegree_sum_le_of_forall_le _ _ fun j _ => (Polynomial.natDegree_monomial_le _).trans j.2)
  rw [← ((Plan.mem_bad0 v).1 hr).2, Plan.gap1_fin hS v hl, Polynomial.eval_finsetSum]
  exact sum_congr rfl fun j _ => by rw [Polynomial.eval_monomial, Algebra.smul_def]
theorem Plan.gap3_eq : P.gap3 v l r₀ τ₂ r₁ = (P.second.folded (claim1 v l r₀) (P.mask2 v) τ₂ r₁).gap 0 P.second.size := by
  rw [← InnerProduct.gap_cons _ (P.x₀ v) (P.y₀ v)]
  simp only [Plan.gap3, Fold.gap, Plan.fourth, mul_one]
  rfl
include hS in
theorem Plan.card_bad1 : #(P.Bad1 v l r₀ τ₂) ≤ 2 * P.k1 - 2 := by
  by_cases h : P.gap1 v l r₀ = 0
  · rw [eq_empty_of_forall_notMem fun r hr => ((Plan.mem_bad1 v r₀ τ₂).1 hr).1 h]; exact Nat.zero_le _
  exact Fold.roots_of hS.2.1 h (P.mask2 v) τ₂ fun r hr =>
    (Plan.gap3_eq v r₀ τ₂ r).symm.trans ((Plan.mem_bad1 v r₀ τ₂).1 hr).2
include hS in
theorem Plan.card_bad2 : #(P.Bad2 v l r₀ τ₂ r₁ τ₄) ≤ 2 * P.k2 := by
  by_cases h : P.gap3 v l r₀ τ₂ r₁ = 0
  · rw [eq_empty_of_forall_notMem fun r hr => ((Plan.mem_bad2 v r₀ τ₂ r₁ τ₄).1 hr).1 h]; exact Nat.zero_le _
  exact (Fold.roots_of hS.2.2.1 h (P.mask4 v) τ₄ fun r hr =>
    ((Plan.mem_bad2 v r₀ τ₂ r₁ τ₄).1 hr).2).trans (by simp only [Plan.fourth]; omega)
theorem Plan.gap5_eq : P.gap5 v l r₀ τ₂ r₁ τ₄ r₂ =
    P.ends v l r₀ τ₂ r₁ τ₄ r₂ 2 - P.ends v l r₀ τ₂ r₁ τ₄ r₂ 0 * P.ends v l r₀ τ₂ r₁ τ₄ r₂ 1 := by
  simp [Plan.gap5, InnerProduct.gap, Plan.ends]
theorem Plan.bad_of_pass (h : ¬ Met v l)
    (hp : P.ends v l r₀ τ₂ r₁ τ₄ r₂ 0 * P.ends v l r₀ τ₂ r₁ τ₄ r₂ 1 = P.ends v l r₀ τ₂ r₁ τ₄ r₂ 2) :
    r₀ ∈ P.Bad0 v l ∨ r₁ ∈ P.Bad1 v l r₀ τ₂ ∨ r₂ ∈ P.Bad2 v l r₀ τ₂ r₁ τ₄ := by
  by_cases h1 : P.gap1 v l r₀ = 0
  · exact .inl ((Plan.mem_bad0 v).2 ⟨h, h1⟩)
  by_cases h3 : P.gap3 v l r₀ τ₂ r₁ = 0
  · exact .inr (.inl ((Plan.mem_bad1 v r₀ τ₂).2 ⟨h1, h3⟩))
  exact .inr (.inr ((Plan.mem_bad2 v r₀ τ₂ r₁ τ₄).2 ⟨h3, by rw [Plan.gap5_eq, hp, sub_self]⟩))
include hS hl in
theorem Plan.complete (h : Met v l) (h₂ : ∀ m < 2 * P.k1 - 2, nth τ₂ m = P.field2 v l r₀ m)
    (h₄ : ∀ m < 2 * P.k2, nth τ₄ m = P.field4 v l r₀ τ₂ r₁ m) :
    P.ends v l r₀ τ₂ r₁ τ₄ r₂ 0 * P.ends v l r₀ τ₂ r₁ τ₄ r₂ 1 = P.ends v l r₀ τ₂ r₁ τ₄ r₂ 2 := by
  have h3 : P.gap3 v l r₀ τ₂ r₁ = 0 :=
    (Plan.gap3_eq v r₀ τ₂ r₁).trans (Fold.complete hS.2.1 (Plan.Met.gap1 hS v hl r₀ h) h₂ r₁)
  have h5 : P.gap5 v l r₀ τ₂ r₁ τ₄ r₂ = 0 :=
    Fold.complete hS.2.2.1 h3 (fun m hm => h₄ m (by simp only [Plan.fourth] at hm; omega)) r₂
  rw [Plan.gap5_eq] at h5
  exact (sub_eq_zero.1 h5).symm
end MoulinMajority.Adaptive
