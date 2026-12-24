-- Counterpart under static corruption: `MoulinHelped.Proof.Soundness.Count`.
import Moulin.Proof.Majority.Check.Round
import MoulinMajority.Proof.AlgVals
import MoulinHelped.Adaptive.Static.Proof.FlowBase
open Common Moulin MoulinMajority MoulinMajority.Check
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
namespace MoulinHelped.Adaptive
open Classical Finset Moulin.Proof
open MoulinMajority.Check (Sums)
open scoped ENNReal
variable {G : Setup}
attribute [local irreducible] instFintypeF4 instFintypeF8

theorem Stop.products_zip (c : List (Relation Affine)) (m : List Affine) (y : List Fp) :
    products ((List.zipWith (fun c r => (c.pairs, c.v - r)) c m).zip y) ≤ (c.map (·.pairs.length)).sum ∧
    ((List.zipWith (fun c r => (c.pairs, c.v - r)) c m).zip y).length ≤ c.length := by
  induction c generalizing m y with
  | nil => simp [products]
  | cons a c ih =>
    cases m with
    | nil => simp [products]
    | cons b m =>
      cases y with
      | nil => simp [products]
      | cons x y =>
        have := ih m y
        simp only [products, List.zipWith_cons_cons, List.zip_cons_cons, List.map_cons, List.sum_cons, List.length_cons] at this ⊢
        omega
theorem Stop.products_append (l l' : List OpenedRelation) : products (l ++ l') = products l + products l' := by
  simp [products]
theorem Stop.walk_len {β : Type} {top : Bool → ℕ} {last : β → Prop} (p : Program Affine β) :
    ∀ (n : Bool → ℕ) (s cl pr : ℕ) (seen : List OpenedRelation) (γ : List (Broadcast G)) y,
    p.Within top last n s cl pr → walk p n seen γ = some y →
    y.2.1.length ≤ seen.length + cl ∧ products y.2.1 ≤ products seen + pr := by
  induction p with
  | done b =>
    intro n s cl pr seen γ y _ h
    simp only [walk, Option.some.injEq] at h
    subst h
    exact ⟨Nat.le_add_right _ _, Nat.le_add_right _ _⟩
  | fail => intro n s cl pr seen γ y _ h; cases γ <;> simp [walk] at h
  | step c k ih =>
    intro n s cl pr seen γ y hw h
    cases γ with
    | nil => simp [walk] at h
    | cons r γ =>
      simp only [walk] at h
      obtain ⟨-, hc, -, hp, -, -, hk⟩ := hw
      have hy : ((List.range c.length).map fun j => (r.sum j).1).length = c.length := by simp
      have e := ih _ _ _ _ _ _ _ _ (hk _ hy) h
      have z := Stop.products_zip c (assign c n).1 ((List.range c.length).map fun j => (r.sum j).1)
      rw [List.length_append, Stop.products_append] at e
      omega

theorem Stop.trace_len {P : Plan} {d : Transcript G} (hF : P.Fits d.task) {y} (h : P.trace d = some y) :
    y.2.1.length ≤ 2 ^ 22 ∧ products y.2.1 ≤ P.products := by
  unfold Plan.trace at h
  split_ifs at h with h3
  have e := Stop.walk_len _ _ _ _ _ _ _ _ (hF.within (d.reply 3).sum (d.reply 3)) h
  have hl : ((List.range P.signs).map fun n => (([(cell false n, cell false n)], 0), ((d.reply 3).sum n).1) :
      List OpenedRelation).length = P.signs := by simp
  have hp : products ((List.range P.signs).map fun n => (([(cell false n, cell false n)], 0), ((d.reply 3).sum n).1) :
      List OpenedRelation) = P.signs := by simp [products, Function.comp_def, List.map_const']
  rw [hl, hp] at e
  have := hF.counts
  omega

theorem Stop.fitSum_fst (n : ℕ × ℕ) (r : Kp × Kq) (v : Vals) :
    (wide (fitSum n r v)).1 = ofCoords (fun c => (v (n.1 + c)).1) + ∑ k ∈ range n.1, (v k).1 • r.1 ^ (k + 1) := by
  rw [fitSum, wide_narrow, Prod.fst_add]
  rfl
theorem Stop.fitSum_snd (n : ℕ × ℕ) (r : Kp × Kq) (v : Vals) :
    (wide (fitSum n r v)).2 = coordsq.symm (fun c => (v (n.2 + c)).2) + ∑ k ∈ range n.2, (v k).2 • r.2 ^ (k + 1) := by
  rw [fitSum, wide_narrow, Prod.snd_add]
  rfl

theorem Stop.card_zero_poly {K : Type} [Field K] [Fintype K] (N : ℕ) (b : K) (a : ℕ → K) (h : b ≠ 0 ∨ ∃ k < N, a k ≠ 0) :
    #({r | b + ∑ k ∈ range N, a k * r ^ (k + 1) = 0} : Finset K) ≤ N := by
  let p : Polynomial K := Polynomial.C b + ∑ k ∈ range N, Polynomial.monomial (k + 1) (a k)
  have ev : ∀ r, p.eval r = b + ∑ k ∈ range N, a k * r ^ (k + 1) := fun r => by
    simp [p, Polynomial.eval_finsetSum, Polynomial.eval_monomial]
  have hp : p ≠ 0 := by
    intro h0
    rcases h with hb | ⟨n, hn, ha⟩
    · have := congrArg (Polynomial.coeff · 0) h0
      simp [p, Polynomial.coeff_monomial] at this
      exact hb this
    · have := congrArg (Polynomial.coeff · (n + 1)) h0
      simp [p, Polynomial.coeff_monomial, hn] at this
      exact ha this
  refine (Chk.card_roots_le hp fun r hr => by rw [ev]; simpa using hr).trans ?_
  refine (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) ?_)
  exact Polynomial.natDegree_sum_le_of_forall_le _ _ fun k hk =>
    (Polynomial.natDegree_monomial_le _).trans (by simp only [mem_range] at hk; omega)
theorem Stop.card_zeroP (N N2 : ℕ) (r' : Kq) (e : Vals) {n : ℕ} (hn : n < N + 8) (he : (e n).1 ≠ 0) :
    #({r | (wide (fitSum (N, N2) (r, r') e)).1 = 0} : Finset Kp) ≤ N := by
  refine le_trans (card_le_card fun r hr => ?_) (Stop.card_zero_poly N (ofCoords fun c => (e (N + c)).1)
    (fun k => algebraMap Fp Kp (e k).1) ?_)
  · simp only [mem_filter, mem_univ, true_and] at hr ⊢
    rw [Stop.fitSum_fst] at hr
    simpa [Algebra.smul_def] using hr
  · by_cases hk : n < N
    · exact .inr ⟨n, hk, fun h0 => he ((algebraMap Fp Kp).injective (h0.trans (map_zero _).symm))⟩
    · refine .inl fun h0 => he ?_
      have h1 := congrFun ((map_eq_zero_iff ofCoords ofCoords.injective).1 h0) ⟨n - N, by omega⟩
      simpa [show N + (n - N) = n by omega] using h1
theorem Stop.card_zeroQ (N N2 : ℕ) (r' : Kp) (e : Vals) {n : ℕ} (hn : n < N2 + 16) (he : (e n).2 ≠ 0) :
    #({r | (wide (fitSum (N, N2) (r', r) e)).2 = 0} : Finset Kq) ≤ N2 := by
  refine le_trans (card_le_card fun r hr => ?_) (Stop.card_zero_poly N2 (coordsq.symm fun c => (e (N2 + c)).2)
    (fun k => algebraMap Fq Kq (e k).2) ?_)
  · simp only [mem_filter, mem_univ, true_and] at hr ⊢
    rw [Stop.fitSum_snd] at hr
    simpa [Algebra.smul_def] using hr
  · by_cases hk : n < N2
    · exact .inr ⟨n, hk, fun h0 => he ((algebraMap Fq Kq).injective (h0.trans (map_zero _).symm))⟩
    · refine .inl fun h0 => he ?_
      have h1 := congrFun ((map_eq_zero_iff coordsq.symm coordsq.symm.injective).1 h0) ⟨n - N2, by omega⟩
      simpa [show N2 + (n - N2) = n by omega] using h1
end MoulinHelped.Adaptive
