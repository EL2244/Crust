import Moulin.Proof.Majority.Check.Round
open Moulin.Engine
noncomputable section
namespace MoulinMajority.Check
open Classical Finset
attribute [local irreducible] instFintypeF4

theorem Chk.mem_all {K : Type} {_ : Fintype K} {p : K → Prop} {_ : DecidablePred p} {r : K} : r ∈ univ.filter p ↔ p r := by
  simp
theorem Chk.inter_ne {R : Fold} (hR : R.Ok) {g : Kp} (hg : g ≠ 0) (d : ℕ → Kp) :
    Chk.inter (range (2 * R.len - 1)) R.at (Chk.errOf R g d) ≠ 0 := fun h0 => hg (by
  have := hR.1
  rw [← Chk.sum_errOf hR g d]
  refine sum_eq_zero fun j hj => ?_
  have hj' : j ∈ range (2 * R.len - 1) := mem_range.2 (by have := (mem_Ico.1 hj).2; omega)
  rw [← Chk.through_at (K := Kp) hR.2.1 (Chk.errOf R g d) hj', Chk.inter_eval, h0, Polynomial.eval_zero])
theorem Fold.roots_of {R : Fold} (hR : R.Ok) {c : InnerProduct} (hc : R.gap c ≠ 0) (ρ : ℕ → Kp) (τ : Sums) {Z : Finset Kp}
    (hZ : ∀ r ∈ Z, (R.folded c ρ τ r).gap 0 R.size = 0) : #Z ≤ 2 * R.len - 2 := by
  have h1 := Chk.card_roots_le (Chk.inter_ne hR hc fun m => nth τ m - R.masked c ρ m) (Z := Z) fun r hr => by
    rw [← Chk.inter_eval, ← Chk.folded_gap c hR, hZ r hr]
  have h2 := Chk.inter_degree hR.2.1 (Chk.errOf R (R.gap c) fun m => nth τ m - R.masked c ρ m)
  rw [card_range] at h2
  omega
theorem Fold.same {R : Fold} (hR : R.Ok) {c c' : InnerProduct} (hc : R.gap c' = R.gap c) {ρ ρ' : ℕ → Kp}
    (hρ : ∀ m < 2 * R.len - 2, R.masked c' ρ' m = R.masked c ρ m) (τ : Sums) (r : Kp) :
    (R.folded c' ρ' τ r).gap 0 R.size = (R.folded c ρ τ r).gap 0 R.size := by
  rw [Chk.folded_gap c hR, Chk.folded_gap c' hR, hc]
  exact sum_congr rfl fun n hn => by rw [Chk.errOf_congr hR _ (fun m hm => by rw [hρ m hm]) (mem_range.1 hn)]
theorem Fold.complete {R : Fold} (hR : R.Ok) {c : InnerProduct} (hc : R.gap c = 0) {ρ : ℕ → Kp} {τ : Sums}
    (hτ : ∀ m < 2 * R.len - 2, nth τ m = R.masked c ρ m) (r : Kp) : (R.folded c ρ τ r).gap 0 R.size = 0 := by
  rw [Chk.folded_gap c hR, hc]
  refine sum_eq_zero fun n hn => ?_
  rw [Chk.errOf_congr hR 0 (d := fun _ => 0) (fun m hm => by rw [hτ m hm, sub_self]) (mem_range.1 hn)]
  simp [Chk.errOf]
theorem InnerProduct.gap_cons (c : InnerProduct) (x₀ y₀ : Kp) (n : ℕ) : (c.cons x₀ y₀).gap 1 (n + 1) = c.gap 0 n := by
  rw [gap, gap, ← sum_Ico_add' (fun i => (c.cons x₀ y₀).x i * (c.cons x₀ y₀).y i) 0 n 1]
  rfl
theorem Chk.sum_getElem? {α M : Type} [AddCommMonoid M] (l : List α) (g : α → M) {n : ℕ} (hn : l.length ≤ n) :
    ∑ i ∈ Ico 0 n, l[i]?.elim 0 g = (l.map g).sum := by
  rw [← range_eq_Ico, ← sum_subset (range_subset_range.2 hn) fun i _ hi => by
    rw [List.getElem?_eq_none (not_lt.1 (mt mem_range.2 hi)), Option.elim_none]]
  rw [← Fin.sum_univ_eq_sum_range (fun i => l[i]?.elim 0 g), ← List.sum_ofFn]
  exact congrArg List.sum (List.ext_getElem (by simp) fun i h1 h2 => by simp)
end MoulinMajority.Check
