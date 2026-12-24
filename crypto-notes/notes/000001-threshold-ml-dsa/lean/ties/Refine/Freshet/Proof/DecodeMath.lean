import Refine.Freshet.Statement.Gather
/-! # The decoder finds a polynomial that misses few points -/
noncomputable section
namespace Refine.Freshet
open Common Spec Classical Polynomial
open Refine.RangeKeys.Spec (Vals)

/-- What the steps of Euclid's algorithm keep of the degrees. -/
structure Stage (n : ℕ) (high low earlier factor : Fq[X]) : Prop where
  (falls : low.degree < high.degree) (rises : earlier.degree < factor.degree) (sum : factor.natDegree + high.natDegree = n)
variable {n : ℕ} {high low earlier factor : Fq[X]}

theorem ne_zero_of_lt {a b : Fq[X]} (h : a.degree < b.degree) : b ≠ 0 := fun c => by simp [c] at h
theorem natDegree_div_add {a b : Fq[X]} (hb : b ≠ 0) (h : b.degree ≤ a.degree) :
    a / b ≠ 0 ∧ b.natDegree + (a / b).natDegree = a.natDegree := by
  have ha : a ≠ 0 := fun c => hb (by simpa [c] using h)
  have e := degree_add_div hb h
  have h0 : a / b ≠ 0 := fun c => ha (degree_eq_bot.1 (by simpa [c, eq_comm] using e))
  rw [degree_eq_natDegree hb, degree_eq_natDegree h0, degree_eq_natDegree ha] at e
  exact ⟨h0, by exact_mod_cast e⟩

theorem Stage.next (h : Stage n high low earlier factor) (hl : low ≠ 0) :
    Stage n low (high % low) factor (earlier - high / low * factor) := by
  have hf := ne_zero_of_lt h.rises
  obtain ⟨h0, e⟩ := natDegree_div_add hl h.falls.le
  have lt := natDegree_lt_natDegree hl h.falls
  have e1 : (high / low * factor).natDegree = (high / low).natDegree + factor.natDegree := natDegree_mul h0 hf
  have up : factor.degree < (high / low * factor).degree := degree_lt_degree (by omega)
  have e2 := degree_sub_eq_right_of_degree_lt (h.rises.trans up)
  have := h.sum
  exact ⟨degree_mod_lt _ hl, e2 ▸ up, by rw [natDegree_eq_of_degree_eq e2]; omega⟩

/-- The algorithm stops at a low value of degree b / 2 or less, with a factor of degree below n - b / 2, and the low value
is the factor times y at each root of the first start value. -/
theorem euclid_ends (b : ℕ) (S : Finset ℕ) (v y : ℕ → Fq) : ∀ (k : ℕ) (high low earlier factor : Fq[X]),
    Stage n high low earlier factor → low.natDegree ≤ k → b < 2 * high.natDegree →
    (∀ i ∈ S, high.eval (v i) = earlier.eval (v i) * y i) → (∀ i ∈ S, low.eval (v i) = factor.eval (v i) * y i) →
    let r := euclid b k high low earlier factor
    r.2 ≠ 0 ∧ 2 * r.1.natDegree ≤ b ∧ 2 * r.2.natDegree + b < 2 * n ∧ ∀ i ∈ S, r.1.eval (v i) = r.2.eval (v i) * y i
  | 0, high, low, earlier, factor, h, hk, hb, _, h2 =>
    ⟨ne_zero_of_lt h.rises, by simp only [euclid]; omega, by have := h.sum; simp only [euclid]; omega, h2⟩
  | k + 1, high, low, earlier, factor, h, hk, hb, h1, h2 => by
    rw [euclid]
    split
    · have hl : low ≠ 0 := fun c => by simp [c] at *
      have := natDegree_mod_lt high (q := low) (by omega)
      refine euclid_ends b S v y k _ _ _ _ (h.next hl) (by omega) ‹_› h2 fun i hi => ?_
      rw [EuclideanDomain.mod_eq_sub_mul_div]
      simp only [eval_sub, eval_mul, h1 i hi, h2 i hi]
      ring
    · exact ⟨ne_zero_of_lt h.rises, by dsimp only; omega, by have := h.sum; dsimp only; omega, h2⟩

/-- Distinct parties are distinct points. -/
theorem points_injOn {x : List ℕ} (hn : x.Nodup) (hx : ∀ a ∈ x, 1 ≤ a ∧ a ≤ 128) :
    Set.InjOn (fun k : ℕ => (x[k]! : Fq)) (Finset.range x.length) := by
  intro i hi j hj e
  have hi : i < x.length := by simpa using hi
  have hj : j < x.length := by simpa using hj
  simp only [getElem!_pos x i hi, getElem!_pos x j hj] at e
  have small (k) (hk : k < x.length) : x[k] < q := (hx _ (List.getElem_mem hk)).2.trans_lt (by decide)
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (small i hi), Nat.mod_eq_of_lt (small j hj)] at e
  exact (hn.getElem_inj_iff).1 e

theorem vanishing_eq (x : List ℕ) :
    (x.map fun a : ℕ => X - C (a : Fq)).prod = Lagrange.nodal (Finset.range x.length) fun k => (x[k]! : Fq) := by
  rw [Lagrange.nodal_eq, Finset.prod_range, ← Fin.prod_univ_fun_getElem]
  exact Finset.prod_congr rfl fun i _ => by simp

theorem start_stage {v : ℕ → Fq} (inj : Set.InjOn v (Finset.range n)) (y : ℕ → Fq) :
    Stage n (Lagrange.nodal (Finset.range n) v) (Lagrange.interpolate (Finset.range n) v y) 0 1 :=
  ⟨Lagrange.degree_nodal (v := v) ▸ Lagrange.degree_interpolate_lt _ inj, by simp, by simp [Lagrange.natDegree_nodal]⟩

theorem nearest_degree {x : List ℕ} {y : Vals} {d : ℕ} {p : Fq[X]} (h : nearest x y d = some p) : p.natDegree ≤ d := by
  unfold nearest at h
  dsimp only at h
  split at h
  · cases h; exact And.right ‹_›
  · cases h

/-- A polynomial g that is f y at all points is f p, if p is y at enough points. -/
theorem eq_of_hits {S : Finset ℕ} {v y : ℕ → Fq} (inj : Set.InjOn v S) {g f p : Fq[X]} (h : ∀ i ∈ S, g.eval (v i) = f.eval (v i) * y i)
    (E : Finset ℕ) (hE : ∀ i ∈ S, p.eval (v i) ≠ y i → i ∈ E) (h1 : g.natDegree + E.card < S.card)
    (h2 : f.natDegree + p.natDegree + E.card < S.card) : g = f * p := by
  refine eq_of_degree_sub_lt_of_eval_index_eq (S \ E) (inj.mono (by simp)) ?_ fun i hi => ?_
  · have a := natDegree_sub_le g (f * p)
    have b := natDegree_mul_le (p := f) (q := p)
    have c := Finset.le_card_sdiff E S
    exact degree_le_natDegree.trans_lt (Nat.cast_lt.2 (by omega))
  · obtain ⟨u, w⟩ := Finset.mem_sdiff.1 hi
    rw [eval_mul, h i u, not_not.1 fun c => w (hE i u c)]

theorem euclid_finds {v y : ℕ → Fq} (inj : Set.InjOn v (Finset.range n)) {d : ℕ} {p : Fq[X]} (hd : d < n) (hp : p.natDegree ≤ d)
    (E : Finset ℕ) (hE : ∀ i ∈ Finset.range n, p.eval (v i) ≠ y i → i ∈ E) (he : 2 * E.card + d + 1 ≤ n) :
    let r := euclid (n + d) n (Lagrange.nodal (Finset.range n) v) (Lagrange.interpolate (Finset.range n) v y) 0 1
    r.2 ≠ 0 ∧ r.1 = r.2 * p := by
  have st := start_stage inj y
  have top : (Lagrange.nodal (Finset.range n) v).natDegree = n := by simp
  obtain ⟨h0, h1, h2, h3⟩ := euclid_ends (n + d) (Finset.range n) v y n _ _ _ _ st
    ((natDegree_le_natDegree st.falls.le).trans top.le) (by omega)
    (fun i hi => by rw [Lagrange.eval_nodal_at_node hi, eval_zero, zero_mul])
    (fun i hi => by rw [Lagrange.eval_interpolate_at_node _ inj hi, eval_one, one_mul])
  exact ⟨h0, eq_of_hits inj h3 E hE (by rw [Finset.card_range]; omega) (by rw [Finset.card_range]; omega)⟩

/-- The decoder gives the polynomial p of degree d or less, if p misses at most (n - d - 1) / 2 of the n points. -/
theorem nearest_finds (x : List ℕ) (y : Vals) (d : ℕ) (p : Fq[X]) (hn : x.Nodup) (hx : ∀ a ∈ x, 1 ≤ a ∧ a ≤ 128)
    (_ : y.length = x.length) (hd : d < x.length) (hp : p.natDegree ≤ d)
    (he : 2 * ((Finset.range x.length).filter fun k : ℕ => p.eval ((x[k]! : ℕ) : Fq) ≠ y[k]!).card + d + 1 ≤ x.length) :
    nearest x y d = some p := by
  obtain ⟨h0, e⟩ := euclid_finds (y := fun k => y[k]!) (points_injOn hn hx) hd hp _
    (fun i hi c => Finset.mem_filter.2 ⟨hi, c⟩) he
  unfold nearest
  dsimp only at h0 e ⊢
  rw [vanishing_eq, e, mul_div_cancel_left₀ _ h0, if_pos ⟨EuclideanDomain.mod_eq_zero.2 (dvd_mul_right _ _), hp⟩]

end Refine.Freshet
