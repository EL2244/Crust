import Refine.RangeKeys.Proof.Gauss
import Mathlib.LinearAlgebra.Lagrange
/-! # The mathematics of decoding -/
noncomputable section
namespace Refine.RangeKeys
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust range_keys Spec Classical
open Finset Polynomial

theorem get_inj {x : Vals} (hd : x.Nodup) {i j : ℕ} (hi : i < x.length) (hj : j < x.length) (e : x[i]! = x[j]!) : i = j := by
  rw [getElem!_pos x i hi, getElem!_pos x j hj] at e
  exact (hd.getElem_inj_iff).1 e
/-- A polynomial with more roots among the distinct points than its degree is zero. -/
theorem many_roots {x : Vals} (hd : x.Nodup) {T : List ℕ} (hT : T.Nodup) (hin : ∀ j ∈ T, j < x.length) {P : Fq[X]}
    (hP : P.natDegree < T.length) (h : ∀ j ∈ T, P.eval x[j]! = 0) : P = 0 := by
  refine P.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' (T.map (x[·]!)).toFinset (fun y hy => ?_) ?_
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hy)
    exact h j hj
  · rwa [List.toFinset_card_of_nodup (hT.map_on fun i hi j hj e => get_inj hd (hin i hi) (hin j hj) e), List.length_map]
/-- The polynomial with the first n values of u as coefficients. -/
def polyOf (u : ℕ → Fq) (n : ℕ) : Fq[X] := ∑ k ∈ range n, C (u k) * X ^ k
theorem polyOf_eval (u : ℕ → Fq) (n : ℕ) (y : Fq) : (polyOf u n).eval y = ∑ k ∈ range n, u k * y ^ k := by
  simp [polyOf, eval_finsetSum]
theorem polyOf_degree (u : ℕ → Fq) (n : ℕ) : (polyOf u (n + 1)).natDegree ≤ n :=
  natDegree_sum_le_of_forall_le _ _ fun k hk => (natDegree_C_mul_X_pow_le _ _).trans (by have := mem_range.1 hk; omega)
theorem polyOf_coeff (u : ℕ → Fq) {n k : ℕ} (h : k < n) : (polyOf u n).coeff k = u k := by
  simp [polyOf, coeff_X_pow, h]

theorem solve_length (rows : List Vals) (m : ℕ) : (solve rows m).length = m := by simp [solve]
theorem locator_length (x y : Vals) (f e : ℕ) : (locator x y f e).length = e + 1 := by
  simp [locator, solve_length]; omega
theorem locator_top (x y : Vals) (f e : ℕ) : (locator x y f e)[e]! = 1 := by
  rw [getElem!_pos _ e (by simp [locator_length])]
  simp only [locator]
  rw [List.getElem_append_right (by simp [solve_length]; omega)]
  simp
theorem locator_low (x y : Vals) (f : ℕ) {e k : ℕ} (h : k < e) : (locator x y f e)[k]! =
    (solve (List.zipWith (equation · · f e) x y) (2 * e + f + 1))[e + f + 1 + k]! := by
  rw [getElem!_pos _ k (by rw [locator_length]; omega), getElem!_pos _ (e + f + 1 + k) (by rw [solve_length]; omega)]
  simp only [locator]
  rw [List.getElem_append_left (by simp [solve_length]; omega), List.getElem_drop]
theorem locator_eval (x y : Vals) (f e : ℕ) (z : Fq) :
    evaluate (locator x y f e) z = (polyOf ((locator x y f e)[·]!) (e + 1)).eval z := by
  rw [polyOf_eval, evaluate, locator_length]
theorem split_length (l : List ℕ) (p : ℕ → Prop) [DecidablePred p] :
    l.length = (l.filter fun j => p j).length + (l.filter fun j => ¬ p j).length := by
  simpa using List.length_eq_length_filter_add (l := l) fun j => decide (p j)

/-- The locator is monic of degree e, so it vanishes at e of the distinct points at most. -/
theorem off_roots (x y : Vals) (f e : ℕ) (hd : x.Nodup) :
    x.length ≤ ((List.range x.length).filter fun j => evaluate (locator x y f e) x[j]! ≠ 0).length + e := by
  have s := split_length (List.range x.length) fun j => evaluate (locator x y f e) x[j]! ≠ 0
  rw [List.length_range] at s
  by_contra c
  have z := many_roots hd (T := (List.range x.length).filter fun j => ¬ evaluate (locator x y f e) x[j]! ≠ 0)
    (List.nodup_range.filter _) (fun j hj => List.mem_range.1 (List.mem_of_mem_filter hj))
    ((polyOf_degree ((locator x y f e)[·]!) e).trans_lt (by omega))
    fun j hj => by rw [← locator_eval]; simpa using (List.mem_filter.1 hj).2
  have := polyOf_coeff ((locator x y f e)[·]!) (Nat.lt_succ_self e)
  rw [z, locator_top] at this
  exact zero_ne_one this
theorem agreeing_sublist {x y : Vals} {f : ℕ} {S : List ℕ} (h : agreeing x y f = some S) :
    S.Sublist (List.range x.length) := by
  simp only [agreeing] at h
  split_ifs at h <;> exact Option.some.inj h ▸ List.filter_sublist
/-- The places found rise, lie in range and are at least 2f + 1. -/
theorem agreeing_some {x y : Vals} {f : ℕ} {S : List ℕ} (h : agreeing x y f = some S) :
    S.Pairwise (· < ·) ∧ (∀ j ∈ S, j < x.length) ∧ 2 * f + 1 ≤ S.length := by
  have := agreeing_sublist h
  refine ⟨List.pairwise_lt_range.sublist this, fun j hj => List.mem_range.1 (this.subset hj), ?_⟩
  simp only [agreeing] at h
  generalize (if _ < 2 * f + 1 then onCurve x y f _ else _) = F at h
  split_ifs at h with c
  cases h; omega
/-- If the system has a solution, solve gives one. -/
theorem solve_solves (rows : List Vals) (m : ℕ) (hl : ∀ r ∈ rows, r.length = m + 1) (u : Vals)
    (hu : ∀ r ∈ rows, ∑ k ∈ Finset.range m, r[k]! * u[k]! = r[m]!) :
    ∀ r ∈ rows, ∑ k ∈ Finset.range m, r[k]! * (solve rows m)[k]! = r[m]! := by
  intro r hr
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hr
  have := solve_gap rows m hl (u[·]!) (fun j hj => by
    simp only [gap, entry, getElem!_pos rows j hj]; exact sub_eq_zero.2 (hu _ (List.getElem_mem _))) i hi
  simp only [gap, entry, getElem!_pos rows i hi] at this
  exact sub_eq_zero.1 this

/-- The Lagrange weights evaluate the polynomial through the points. -/
theorem interpolant (p v : Vals) (hd : p.Nodup) (n : ℕ) (hn : p.length = n + 1) : ∃ L : Fq[X], L.natDegree ≤ n ∧
    (∀ k < n + 1, L.eval p[k]! = v[k]!) ∧ ∀ z, inner (lagrange p z) v = L.eval z := by
  have inj : Set.InjOn (p[·]!) (range (n + 1) : Finset ℕ) := fun i hi j hj e =>
    get_inj hd (by simpa [hn] using hi) (by simpa [hn] using hj) e
  refine ⟨Lagrange.interpolate (range (n + 1)) (p[·]!) (v[·]!), ?_, fun k hk => ?_, fun z => ?_⟩
  · have := Lagrange.degree_interpolate_le (r := (v[·]!)) inj
    rw [card_range] at this
    exact natDegree_le_of_degree_le this
  · exact Lagrange.eval_interpolate_at_node _ inj (mem_range.2 hk)
  · rw [Spec.inner, lagrange_length, hn, Lagrange.interpolate_apply, eval_finsetSum]
    refine sum_congr rfl fun k hk => ?_
    rw [getElem!_pos _ k (by simpa [hn] using hk), eval_mul, eval_C, mul_comm]
    simp only [lagrange, List.getElem_map, List.getElem_range, hn, Lagrange.basis, Lagrange.basisDivisor, eval_prod, eval_mul,
      eval_C, eval_sub, eval_X, prod_mul_distrib, prod_inv_distrib]
    ring
theorem pick_get {α : Type} [Inhabited α] (l : List α) (t : List ℕ) {k : ℕ} (h : k < t.length) : (pick l t)[k]! = l[t[k]]! := by
  rw [getElem!_pos _ k (by simpa using h)]; simp only [pick, List.getElem_map]
/-- The places on the curve are those on one polynomial of degree f, which passes the first f + 1 listed places. -/
theorem onCurve_eq {x : Vals} (y : Vals) (hd : x.Nodup) {f : ℕ} {t : List ℕ} (ht : t.Nodup) (hin : ∀ j ∈ t, j < x.length)
    (hl : f + 1 ≤ t.length) : ∃ L : Fq[X], L.natDegree ≤ f ∧ (∀ j ∈ t.take (f + 1), L.eval x[j]! = y[j]!) ∧
      onCurve x y f t = (List.range x.length).filter fun j => L.eval x[j]! = y[j]! := by
  obtain ⟨L, h1, h2, h3⟩ := interpolant (pick x (t.take (f + 1))) (pick y (t.take (f + 1)))
    ((ht.sublist (List.take_sublist ..)).map_on fun i hi j hj e =>
      get_inj hd (hin i (List.mem_of_mem_take hi)) (hin j (List.mem_of_mem_take hj)) e) f (by simp [hl])
  refine ⟨L, h1, fun j hj => ?_, by simp only [onCurve, h3]⟩
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hj
  have := h2 k (by simp at hk; omega)
  rwa [pick_get _ _ hk, pick_get _ _ hk] at this

theorem equation_length (x y : Fq) (f e : ℕ) : (equation x y f e).length = 2 * e + f + 1 + 1 := by simp [equation]; omega
theorem equation_gap (x y : Fq) (f e : ℕ) (u : ℕ → Fq) : gap (2 * e + f + 1) u ((equation x y f e)[·]!) =
    ∑ k ∈ range (e + f + 1), u k * x ^ k - y * (∑ k ∈ range e, u (e + f + 1 + k) * x ^ k + x ^ e) := by
  have a : ∀ k < e + f + 1, (equation x y f e)[k]! = x ^ k := fun k hk => by
    simp [equation, List.getElem?_append_left, hk]
  have b : ∀ k < e, (equation x y f e)[e + f + 1 + k]! = -(y * x ^ k) := fun k hk => by
    simp [equation, List.getElem?_append_left, List.getElem?_append_right, hk]
  have c : (equation x y f e)[e + f + 1 + e]! = y * x ^ e := by simp [equation]
  rw [gap, show 2 * e + f + 1 = e + f + 1 + e by omega, sum_range_add, c, sum_congr rfl fun k hk => by rw [a k (mem_range.1 hk)],
    sum_congr (s₁ := range e) rfl fun k hk => by rw [b k (mem_range.1 hk)], mul_add, mul_sum]
  simp only [neg_mul, sum_neg_distrib, mul_comm (u _), mul_assoc]
  ring

/-- With at most e points off p, and more than e + f on it, the locator vanishes at each point off p. -/
theorem locator_finds (x y : Vals) (f e : ℕ) (hd : x.Nodup) (hl : y.length = x.length) (p : Fq[X]) (hp : p.natDegree ≤ f)
    (h1 : ((List.range x.length).filter fun j => ¬ p.eval x[j]! = y[j]!).length ≤ e)
    (h2 : e + f < ((List.range x.length).filter fun j => p.eval x[j]! = y[j]!).length) :
    ∀ j < x.length, evaluate (locator x y f e) x[j]! ≠ 0 → p.eval x[j]! = y[j]! := by
  generalize hB : ((List.range x.length).filter fun j => ¬ p.eval x[j]! = y[j]!) = B at h1
  let W : Fq[X] := (B.map fun j => X - C x[j]!).prod
  have wm : W.Monic := by
    simpa [W] using monic_multiset_prod_of_monic (B : Multiset ℕ) (fun j => X - C x[j]!) fun j _ => monic_X_sub_C _
  have wd : W.natDegree = B.length := by
    simpa [W, Function.comp_def] using natDegree_multiset_prod_X_sub_C_eq_card ((B : Multiset ℕ).map (x[·]!))
  let E := W * X ^ (e - B.length)
  have em : E.Monic := wm.mul (monic_X_pow _)
  have ed : E.natDegree = e := by rw [wm.natDegree_mul (monic_X_pow _), wd, natDegree_X_pow]; omega
  have qd : (p * E).natDegree < e + f + 1 := natDegree_mul_le.trans_lt (by omega)
  let rows := List.zipWith (equation · · f e) x y
  have lr : rows.length = x.length := by simp [rows, hl]
  have row : ∀ j < x.length, entry rows j = ((equation x[j]! y[j]! f e)[·]!) := fun j hj => funext fun k => by
    rw [entry, getElem!_pos rows j (by omega), getElem!_pos x j hj, getElem!_pos y j (by omega)]
    simp only [rows, List.getElem_zipWith]
  have sol := solve_gap rows (2 * e + f + 1) (fun r hr => by
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hr
      simp only [rows, List.getElem_zipWith, equation_length])
    (fun k => if k < e + f + 1 then (p * E).coeff k else E.coeff (k - (e + f + 1))) fun j hj => by
      rw [lr] at hj
      rw [row j hj, equation_gap, sum_congr rfl fun k hk => by rw [if_pos (mem_range.1 hk)], ← eval_eq_sum_range' qd,
        sum_congr rfl fun k _ => by rw [if_neg (by omega), Nat.add_sub_cancel_left]]
      have : E.eval x[j]! = ∑ k ∈ range e, E.coeff k * x[j]! ^ k + x[j]! ^ e := by
        rw [eval_eq_sum_range, ed, sum_range_succ, ← ed, em.coeff_natDegree, one_mul]
      rw [← this, eval_mul, ← sub_mul]
      by_cases c : p.eval x[j]! = y[j]!
      · rw [c, sub_self, zero_mul]
      · have : W.eval x[j]! = 0 := by
          rw [eval_list_prod, List.prod_eq_zero_iff, List.map_map]
          exact List.mem_map.2 ⟨j, hB ▸ List.mem_filter.2 ⟨List.mem_range.2 hj, by simpa using c⟩, by simp⟩
        rw [eval_mul, this, zero_mul, mul_zero]
  let Q := polyOf ((solve rows (2 * e + f + 1))[·]!) (e + f + 1)
  let F := polyOf ((locator x y f e)[·]!) (e + 1)
  have key : ∀ j < x.length, Q.eval x[j]! = y[j]! * F.eval x[j]! := fun j hj => by
    have := sol j (lr ▸ hj)
    rw [row j hj, equation_gap, sub_eq_zero] at this
    rw [polyOf_eval, this, polyOf_eval, sum_range_succ, locator_top, one_mul,
      sum_congr (s₁ := range e) rfl fun k hk => by rw [← locator_low x y f (mem_range.1 hk)]]
  have fd : F.natDegree ≤ e := polyOf_degree _ e
  have z : Q - p * F = 0 := many_roots hd (List.nodup_range.filter _) (fun j hj => List.mem_range.1 (List.mem_of_mem_filter hj))
    (lt_of_le_of_lt ((natDegree_sub_le _ _).trans (max_le (polyOf_degree _ _)
      (natDegree_mul_le.trans (by omega)))) h2) fun j hj => by
      obtain ⟨a, b⟩ := List.mem_filter.1 hj
      rw [eval_sub, key j (List.mem_range.1 a), eval_mul, of_decide_eq_true b, sub_self]
  intro j hj ne
  have := key j hj
  rw [sub_eq_zero.1 z, eval_mul] at this
  exact mul_right_cancel₀ (by rwa [locator_eval] at ne) this

/-- With 2f + 1 points on a polynomial of degree f and at most f points off it, the decoder finds the points on it. -/
theorem agreeing_finds (x y : Vals) (f : ℕ) (hd : x.Nodup) (hl : y.length = x.length) (p : Polynomial Fq)
    (hp : p.natDegree ≤ f) (S : List ℕ) (hS : S = (List.range x.length).filter fun j => p.eval x[j]! = y[j]!)
    (h1 : 2 * f + 1 ≤ S.length) (h2 : x.length ≤ S.length + f) : agreeing x y f = some S := by
  have s := split_length (List.range x.length) fun j => p.eval x[j]! = y[j]!
  rw [← hS, List.length_range] at s
  have same : ∀ {L : Fq[X]} {T : List ℕ}, L.natDegree ≤ f → T.Nodup → (∀ j ∈ T, j < x.length) → f + 1 ≤ T.length →
      (∀ j ∈ T, L.eval x[j]! = y[j]! ∧ p.eval x[j]! = y[j]!) → L = p := fun hL hT hin hf h =>
    sub_eq_zero.1 (many_roots hd hT hin (((natDegree_sub_le _ _).trans (max_le hL hp)).trans_lt hf) fun j hj => by
      rw [eval_sub, (h j hj).1, (h j hj).2, sub_self])
  have found : (if (onCurve x y f (List.range x.length)).length < 2 * f + 1 then onCurve x y f ((List.range x.length).filter
      fun j => evaluate (locator x y f ((x.length - f - 1) / 2)) x[j]! ≠ 0) else onCurve x y f (List.range x.length)) = S := by
    split
    · have a := off_roots x y f ((x.length - f - 1) / 2) hd
      have b := locator_finds x y f ((x.length - f - 1) / 2) hd hl p hp (by omega) (by rw [← hS]; omega)
      generalize hT : ((List.range x.length).filter fun j => evaluate (locator x y f ((x.length - f - 1) / 2)) x[j]! ≠ 0) = T at a
      have nd : T.Nodup := hT ▸ List.nodup_range.filter _
      have hin : ∀ j ∈ T, j < x.length := fun j hj => List.mem_range.1 (List.mem_of_mem_filter (hT ▸ hj))
      have off : ∀ j ∈ T, p.eval x[j]! = y[j]! := fun j hj => b j (hin j hj) (by
        rw [← hT] at hj; simpa using (List.mem_filter.1 hj).2)
      obtain ⟨L, l1, l2, l3⟩ := onCurve_eq y hd nd hin (f := f) (by omega)
      rw [l3, hS, same l1 (nd.sublist (List.take_sublist (f + 1) T)) (fun j hj => hin j (List.mem_of_mem_take hj))
        (by simp; omega) fun j hj => ⟨l2 j hj, off j (List.mem_of_mem_take hj)⟩]
    · rename_i c
      obtain ⟨L, l1, -, l3⟩ := onCurve_eq y hd (List.nodup_range (n := x.length)) (fun j => List.mem_range.1) (f := f)
        (by simp; omega)
      rw [l3] at c ⊢
      have t := split_length ((List.range x.length).filter fun j => L.eval x[j]! = y[j]!) fun j => p.eval x[j]! = y[j]!
      have u := (List.filter_sublist.filter (fun j => ¬ p.eval x[j]! = y[j]!) (l₂ := List.range x.length)
        (l₁ := (List.range x.length).filter fun j => L.eval x[j]! = y[j]!)).length_le
      rw [hS, same l1 ((List.nodup_range.filter _).filter _) (fun j hj =>
        List.mem_range.1 (List.mem_of_mem_filter (List.mem_of_mem_filter hj))) (by omega) fun j hj =>
          ⟨of_decide_eq_true (List.mem_filter.1 (List.mem_of_mem_filter hj)).2, of_decide_eq_true (List.mem_filter.1 hj).2⟩]
  simp only [agreeing, found]
  rw [if_neg (by omega)]

end Refine.RangeKeys
