import Refine.Gyre.Proof.Poly
/-! # The algebra of decoding: interpolation, linear systems, and the method of Berlekamp and Welch -/
noncomputable section
namespace Refine.Gyre
open Common Finset Polynomial Classical
open _root_.Gyre.Party (weight)

theorem points_inj {P : List ℕ} (hd : P.Nodup) (hq : ∀ p ∈ P, p < q) :
    Set.InjOn (fun j => ((P.getD j 0 : ℕ) : Fq)) (range P.length : Finset ℕ) := fun i hi j hj h => by
  have hi : i < P.length := by simpa using hi
  have hj : j < P.length := by simpa using hj
  simp only [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj] at h
  have := congrArg ZMod.val h
  rw [ZMod.val_natCast_of_lt (hq _ (List.getElem_mem hi)), ZMod.val_natCast_of_lt (hq _ (List.getElem_mem hj))] at this
  exact (hd.getElem_inj_iff).1 this
theorem lagrange_places {F : Type} [Field F] {n : ℕ} {s : ℕ → F} (inj : Set.InjOn s (range n : Finset ℕ)) (v : ℕ → F) :
    ∃ T : F[X], T.degree < n ∧ (∀ x, ∑ j ∈ range n, (∏ k ∈ range n, if k = j then 1 else x - s k) *
      (∏ k ∈ range n, if k = j then 1 else s j - s k)⁻¹ * v j = T.eval x) ∧ (∀ k < n, T.eval (s k) = v k) ∧
    ∀ Q : F[X], Q.degree < n → (∀ k < n, Q.eval (s k) = v k) → Q = T := by
  refine ⟨Lagrange.interpolate (range n) s v, by simpa using Lagrange.degree_interpolate_lt v inj, fun x => ?_,
    fun k hk => Lagrange.eval_interpolate_at_node v inj (mem_range.2 hk),
    fun Q h1 h2 => Lagrange.eq_interpolate_of_eval_eq v inj (by simpa using h1) fun i hi => h2 i (mem_range.1 hi)⟩
  rw [Lagrange.interpolate_apply, eval_finset_sum]
  refine sum_congr rfl fun j hj => ?_
  rw [eval_mul, eval_C, Lagrange.basis, eval_prod, mul_comm, ← prod_inv_distrib, ← prod_mul_distrib, ← prod_erase (a := j) _ (by simp)]
  congr 1
  refine prod_congr rfl fun k hk => ?_
  simp [Lagrange.basisDivisor, (mem_erase.1 hk).1, mul_comm]
/-- The weighted sum of values at distinct points is the value of the one polynomial of low degree through them. -/
theorem interp {P : List ℕ} (hd : P.Nodup) (hq : ∀ p ∈ P, p < q) (v : ℕ → Fq) : ∃ T : Fq[X], T.degree < P.length ∧
    (∀ x : ℕ, ∑ j ∈ range P.length, weight P x (P.getD j 0) * v j = T.eval (x : Fq)) ∧ (∀ k < P.length, T.eval (P.getD k 0 : Fq) = v k) ∧
    ∀ Q : Fq[X], Q.degree < P.length → (∀ k < P.length, Q.eval (P.getD k 0 : Fq) = v k) → Q = T := by
  obtain ⟨T, h1, h2, h3, h4⟩ := lagrange_places (points_inj hd hq) v
  exact ⟨T, h1, fun x => (sum_congr rfl fun j hj => by rw [weight_places hd _ (mem_range.1 hj)]).trans (h2 x), h3, h4⟩

/-- `x` solves the `m` equations in `u` unknowns whose rows hold the coefficients and then the right side. -/
def Sol (A : ℕ → ℕ → Fq) (m u : ℕ) (x : ℕ → Fq) : Prop := ∀ i < m, ∑ k ∈ range u, A i k * x k = A i u
/-- Row `r` is scaled to 1 in column `c`, and that column is cleared in the other rows. -/
def elim (A : ℕ → ℕ → Fq) (r c i k : ℕ) : Fq := if i = r then A r k * (A r c)⁻¹ else A i k - A i c * (A r k * (A r c)⁻¹)
def swapped (A : ℕ → ℕ → Fq) (a b i k : ℕ) : Fq := if i = a then A b k else if i = b then A a k else A i k
theorem sol_elim {A : ℕ → ℕ → Fq} {m u r c : ℕ} (hr : r < m) (h0 : A r c ≠ 0) (x : ℕ → Fq) : Sol (elim A r c) m u x ↔ Sol A m u x := by
  have e1 : ∑ k ∈ range u, A r k * (A r c)⁻¹ * x k = (∑ k ∈ range u, A r k * x k) * (A r c)⁻¹ := by
    rw [sum_mul]; exact sum_congr rfl fun k _ => by ring
  have e2 (i : ℕ) : ∑ k ∈ range u, (A i k - A i c * (A r k * (A r c)⁻¹)) * x k =
      ∑ k ∈ range u, A i k * x k - A i c * ((∑ k ∈ range u, A r k * x k) * (A r c)⁻¹) := by
    rw [← e1, mul_sum, ← sum_sub_distrib]; exact sum_congr rfl fun k _ => by ring
  constructor
  · intro h
    have hrow : ∑ k ∈ range u, A r k * x k = A r u := by
      have := h r hr
      simp only [elim, if_true, e1] at this
      exact mul_right_cancel₀ (inv_ne_zero h0) this
    intro i hi
    by_cases e : i = r
    · rw [e, hrow]
    · have := h i hi
      simp only [elim, if_neg e, e2, hrow] at this
      exact sub_left_injective this
  · intro h i hi
    by_cases e : i = r
    · simp only [elim, if_pos e, e1, h r hr]
    · simp only [elim, if_neg e, e2, h r hr, h i hi]
theorem sol_swapped {A : ℕ → ℕ → Fq} {m u a b : ℕ} (ha : a < m) (hb : b < m) (x : ℕ → Fq) : Sol (swapped A a b) m u x ↔ Sol A m u x := by
  constructor
  · intro h i hi
    by_cases e : i = a
    · by_cases e' : b = a
      · simpa [swapped, e, e'] using h a ha
      · simpa [swapped, e, e'] using h b hb
    · by_cases e' : i = b
      · simpa [swapped, e'] using h a ha
      · simpa [swapped, e, e'] using h i hi
  · intro h i hi
    unfold swapped
    split_ifs
    exacts [h b hb, h a ha, h i hi]
/-- The columns below `c` are reduced: the first rows have the pivots `P`, and the other rows are zero there. -/
structure Reduced (A : ℕ → ℕ → Fq) (m c : ℕ) (P : List ℕ) : Prop where
  (few : P.length ≤ m) (low : ∀ r < P.length, P.getD r 0 < c)
  (unit : ∀ r < P.length, ∀ i < m, A i (P.getD r 0) = if i = r then 1 else 0) (zero : ∀ i < m, P.length ≤ i → ∀ k < c, A i k = 0)
theorem Reduced.skip {A m c P} (h : Reduced A m c P) (h0 : ∀ i < m, P.length ≤ i → A i c = 0) : Reduced A m (c + 1) P :=
  ⟨h.few, fun r hr => (h.low r hr).trans (by omega), h.unit, fun i hi hp k hk => by
    rcases Nat.lt_succ_iff_lt_or_eq.1 hk with l | rfl
    exacts [h.zero i hi hp k l, h0 i hi hp]⟩
theorem Reduced.swap {A m c P b} (h : Reduced A m c P) (hb : b < m) (hp : P.length ≤ b) : Reduced (swapped A P.length b) m c P :=
  ⟨h.few, h.low, fun r hr i hi => by
    unfold swapped
    split_ifs with e1 e2 e3 e4 e5 <;> first | omega | (rw [h.unit r hr _ (by omega)]; simp; omega) | (rw [h.unit r hr _ (by omega)]; simp [*]),
   fun i hi hi' k hk => by
    unfold swapped
    split_ifs <;> exact h.zero _ (by omega) (by omega) k hk⟩
theorem Reduced.pivot {A m c P} (h : Reduced A m c P) (hm : P.length < m) (h0 : A P.length c ≠ 0) :
    Reduced (elim A P.length c) m (c + 1) (P ++ [c]) := by
  have old (r : ℕ) (hr : r < P.length) : (P ++ [c]).getD r 0 = P.getD r 0 := by simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hr]
  have new : (P ++ [c]).getD P.length 0 = c := by simp [List.getD_eq_getElem?_getD]
  refine ⟨by simpa using hm, fun r hr => ?_, fun r hr i hi => ?_, fun i hi hp k hk => ?_⟩
  · rcases Nat.lt_succ_iff_lt_or_eq.1 (by simpa using hr : r < P.length + 1) with l | rfl
    · rw [old r l]; exact (h.low r l).trans (by omega)
    · rw [new]; omega
  · rcases Nat.lt_succ_iff_lt_or_eq.1 (by simpa using hr : r < P.length + 1) with l | rfl
    · have z := h.zero _ hm le_rfl _ (h.low r l)
      rw [old r l, elim, z, h.unit r l i hi]
      split_ifs <;> simp; omega
    · rw [new, elim, mul_inv_cancel₀ h0]
      split_ifs <;> simp
  · have hp : P.length + 1 ≤ i := by simpa using hp
    rw [elim, if_neg (by omega)]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hk with l | rfl
    · rw [h.zero i hi (by omega) k l, h.zero _ hm le_rfl k l]; simp
    · rw [mul_inv_cancel₀ h0]; simp
theorem Reduced.inj {A m c P} (h : Reduced A m c P) {r s : ℕ} (hr : r < P.length) (hs : s < P.length) (e : P.getD r 0 = P.getD s 0) :
    r = s := by
  have a := h.unit r hr r (hr.trans_le h.few)
  rw [e, h.unit s hs r (hr.trans_le h.few), if_pos rfl] at a
  by_contra c
  simp [c] at a
/-- A reduced system that has a solution is solved by the right sides at the pivots and zero elsewhere. -/
theorem Reduced.sol {A m u P} (h : Reduced A m u P) {x : ℕ → Fq} (h1 : ∀ r < P.length, x (P.getD r 0) = A r u)
    (h2 : ∀ k, (∀ r < P.length, P.getD r 0 ≠ k) → x k = 0) (h3 : ∃ y, Sol A m u y) : Sol A m u x := fun i hi => by
  rcases lt_or_ge i P.length with l | l
  · rw [sum_eq_single (P.getD i 0), h.unit i l i hi, if_pos rfl, one_mul, h1 i l]
    · intro k _ hk
      by_cases c : ∃ r < P.length, P.getD r 0 = k
      · obtain ⟨r, hr, rfl⟩ := c
        rw [h.unit r hr i hi, if_neg (fun e => hk (by rw [e])), zero_mul]
      · rw [h2 k (fun r hr e => c ⟨r, hr, e⟩), mul_zero]
    · exact fun c => absurd (mem_range.2 (h.low i l)) c
  · obtain ⟨y, hy⟩ := h3
    rw [← hy i hi]
    exact sum_congr rfl fun k hk => by rw [h.zero i hi l k (mem_range.1 hk), zero_mul, zero_mul]

/-- The system `N(p) = y E(p)` for `N` of degree `e + f` and a monic `E` of degree `e`. -/
def welch (p y : ℕ → Fq) (e f i k : ℕ) : Fq :=
  if k < e + f + 1 then p i ^ k else if k < 2 * e + f + 1 then -(y i * p i ^ (k - (e + f + 1))) else y i * p i ^ e
theorem sol_welch {p y : ℕ → Fq} {m e f : ℕ} {x : ℕ → Fq} : Sol (welch p y e f) m (2 * e + f + 1) x ↔ ∀ i < m,
    ∑ k ∈ range (e + f + 1), x k * p i ^ k = y i * (∑ j ∈ range e, x (e + f + 1 + j) * p i ^ j + p i ^ e) := by
  refine forall₂_congr fun i _ => ?_
  rw [show 2 * e + f + 1 = e + f + 1 + e by omega, sum_range_add, mul_add, mul_sum,
    sum_congr rfl (g := fun k => x k * p i ^ k) fun k hk => by rw [welch, if_pos (mem_range.1 hk), mul_comm],
    sum_congr rfl (s₁ := range e) (g := fun j => -(y i * (x (e + f + 1 + j) * p i ^ j))) fun j hj => by
      rw [welch, if_neg (by omega), if_pos (by have := mem_range.1 hj; omega), Nat.add_sub_cancel_left]; ring,
    welch, if_neg (by omega), if_neg (by omega), sum_neg_distrib]
  exact ⟨fun h => by linear_combination h, fun h => by linear_combination h⟩
variable {p y : ℕ → Fq} {m e f : ℕ} {Q : Fq[X]}
/-- With at most `e` false values the system has a solution. -/
theorem welch_exists (hQ : Q.natDegree ≤ f) (few : #{i ∈ range m | Q.eval (p i) ≠ y i} ≤ e) :
    ∃ x, Sol (welch p y e f) m (2 * e + f + 1) x := by
  set B := {i ∈ range m | Q.eval (p i) ≠ y i}
  let E : Fq[X] := (∏ i ∈ B, (X - C (p i))) * X ^ (e - #B)
  have hm : E.Monic := (monic_prod_X_sub_C _ _).mul (monic_X_pow _)
  have hd : E.natDegree = e := by
    rw [(monic_prod_X_sub_C _ _).natDegree_mul (monic_X_pow _), natDegree_finset_prod_X_sub_C_eq_card, natDegree_X_pow]; omega
  refine ⟨fun k => if k < e + f + 1 then (Q * E).coeff k else E.coeff (k - (e + f + 1)), sol_welch.2 fun i hi => ?_⟩
  have e1 : (Q * E).eval (p i) = ∑ k ∈ range (e + f + 1), (Q * E).coeff k * p i ^ k :=
    eval_eq_sum_range' (by have := natDegree_mul_le (p := Q) (q := E); omega) _
  have e2 : E.eval (p i) = ∑ j ∈ range e, E.coeff j * p i ^ j + p i ^ e := by
    rw [eval_eq_sum_range, hd, sum_range_succ, ← hd, hm.coeff_natDegree, one_mul]
  rw [sum_congr rfl fun k hk => by rw [if_pos (mem_range.1 hk)], ← e1,
    sum_congr rfl (s₁ := range e) fun j _ => by rw [if_neg (by omega), Nat.add_sub_cancel_left], ← e2, eval_mul]
  by_cases c : Q.eval (p i) = y i
  · rw [c]
  · have : E.eval (p i) = 0 := by
      rw [eval_mul, eval_prod, prod_eq_zero (i := i) (mem_filter.2 ⟨mem_range.2 hi, c⟩) (by simp), zero_mul]
    rw [this, mul_zero, mul_zero]
/-- Under any solution, a place off the roots of `E` holds a true value, and `E` has at most `e` roots among the points. -/
theorem welch_sound (inj : Set.InjOn p (range m : Finset ℕ)) (hm : 2 * e + f + 1 ≤ m) (hQ : Q.natDegree ≤ f)
    (few : #{i ∈ range m | Q.eval (p i) ≠ y i} ≤ e) {x : ℕ → Fq} (hx : Sol (welch p y e f) m (2 * e + f + 1) x) :
    let L (i : ℕ) := ∑ j ∈ range e, x (e + f + 1 + j) * p i ^ j + p i ^ e
    (∀ i < m, L i ≠ 0 → Q.eval (p i) = y i) ∧ f + 1 ≤ #{i ∈ range m | L i ≠ 0} := by
  intro L
  let N : Fq[X] := ∑ k ∈ range (e + f + 1), C (x k) * X ^ k
  let E : Fq[X] := X ^ e + ∑ j ∈ range e, C (x (e + f + 1 + j)) * X ^ j
  have low : (∑ j ∈ range e, C (x (e + f + 1 + j)) * X ^ j : Fq[X]).degree < e := by
    rw [← Fin.sum_univ_eq_sum_range fun j => C (x (e + f + 1 + j)) * X ^ j]; exact degree_sum_fin_lt _
  have hE : E.Monic := monic_X_pow_add low
  have dE : E.natDegree = e := natDegree_eq_of_degree_eq_some (by
    rw [degree_add_eq_left_of_degree_lt (by rwa [degree_X_pow]), degree_X_pow])
  have dN : N.natDegree ≤ e + f := natDegree_sum_le_of_forall_le _ _ fun k hk =>
    (natDegree_C_mul_X_pow_le _ _).trans (by have := mem_range.1 hk; omega)
  have eE (i : ℕ) : E.eval (p i) = L i := by simp [E, L, eval_finset_sum, add_comm]
  have eN (i : ℕ) (hi : i < m) : N.eval (p i) = y i * L i := by rw [← sol_welch.1 hx i hi]; simp [N, eval_finset_sum]
  have zero (R : Fq[X]) (S : Finset ℕ) (hS : S ⊆ range m) (h1 : R.natDegree < #S) (h2 : ∀ i ∈ S, R.eval (p i) = 0) : R = 0 :=
    eq_zero_of_degree_lt_of_eval_index_eq_zero S (inj.mono hS) (degree_le_natDegree.trans_lt (by exact_mod_cast h1)) h2
  have c1 := card_filter_add_card_filter_not (s := range m) fun i => Q.eval (p i) ≠ y i
  have c2 := card_filter_add_card_filter_not (s := range m) fun i => L i ≠ 0
  rw [card_range] at c1 c2
  have key : N - Q * E = 0 := zero _ {i ∈ range m | ¬ Q.eval (p i) ≠ y i} (filter_subset _ _)
    (by have := natDegree_sub_le N (Q * E); have := natDegree_mul_le (p := Q) (q := E); omega) fun i hi => by
      obtain ⟨h1, h2⟩ := mem_filter.1 hi
      rw [eval_sub, eval_mul, eN i (mem_range.1 h1), eE, not_not.1 h2, sub_self]
  refine ⟨fun i hi h0 => mul_right_cancel₀ h0 ?_, ?_⟩
  · rw [← eN i hi, sub_eq_zero.1 key, eval_mul, eE]
  · by_contra c
    exact hE.ne_zero (zero E {i ∈ range m | ¬ L i ≠ 0} (filter_subset _ _) (by omega) fun i hi => by
      rw [eE, not_not.1 (mem_filter.1 hi).2])
end Refine.Gyre
