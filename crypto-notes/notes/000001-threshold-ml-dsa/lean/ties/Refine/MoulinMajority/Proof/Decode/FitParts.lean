import Refine.MoulinMajority.Proof.Decode.Arith
/-! # Lagrange weights -/
noncomputable section
namespace Refine.Moulin.Plan
open Rust moulin_core moulin_majority
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Finset Polynomial
variable {F K : Type} {I : field.Scalar F} [_root_.Field K] (A : Arith I K)

def butOne (y : ℕ → K) (n i : ℕ) (x : K) : K := ∏ k ∈ (range n).erase i, (x - y k)
def lag (y : ℕ → K) (n i : ℕ) (x : K) : K := butOne y n i x * (butOne y n i (y i))⁻¹
theorem eval_interp (y u : ℕ → K) (n : ℕ) (x : K) :
    (Lagrange.interpolate (range n) y u).eval x = ∑ i ∈ range n, lag y n i x * u i := by
  rw [Lagrange.interpolate_apply, eval_finsetSum]
  refine sum_congr rfl fun i _ => ?_
  simp only [lag, butOne, Lagrange.basis, Lagrange.basisDivisor, eval_mul, eval_C, eval_prod, eval_sub, eval_X,
    prod_mul_distrib, prod_inv_distrib]
  ring
theorem fits_iff {y u : ℕ → K} {n f : ℕ} (hy : Set.InjOn y (range n)) :
    (∀ j, min n (f + 1) ≤ j → j < n → ∑ i ∈ range (min n (f + 1)), lag y (min n (f + 1)) i (y j) * u i = u j) ↔
    ∃ a : K[X], a.natDegree ≤ f ∧ ∀ i < n, a.eval (y i) = u i := by
  have hy' : Set.InjOn y (range (min n (f + 1))) := hy.mono (coe_subset.2 (range_subset_range.2 (min_le_left ..)))
  constructor
  · intro h
    refine ⟨Lagrange.interpolate (range (min n (f + 1))) y u, ?_, fun i hi => ?_⟩
    · have := Lagrange.degree_interpolate_lt u hy'
      rw [card_range] at this
      refine natDegree_le_iff_coeff_eq_zero.2 fun m hm => coeff_eq_zero_of_degree_lt (this.trans_le ?_)
      exact_mod_cast (by omega : min n (f + 1) ≤ m)
    · by_cases hb : i < min n (f + 1)
      · exact Lagrange.eval_interpolate_at_node u hy' (mem_range.2 hb)
      · rw [eval_interp, h i (by omega) hi]
  · rintro ⟨a, ha, h⟩ j h1 h2
    have e : a = Lagrange.interpolate (range (min n (f + 1))) y u :=
      Lagrange.eq_interpolate_of_eval_eq u hy' (by
        rw [card_range]
        refine (degree_le_of_natDegree_le ha).trans_lt ?_
        exact_mod_cast (by omega : f < min n (f + 1))) fun i hi => h i (by have := mem_range.1 hi; omega)
    rw [← eval_interp, ← e, h j h2]

def Arith.at (l : List F) (k : ℕ) : K := (l.map A.val).getD k 0
theorem Arith.at_eq {l : List F} {k : ℕ} (h : k < l.length) : A.at l k = A.val l[k] := by simp [Arith.at, h]
theorem Arith.at_push {l : List F} {a : F} {g : ℕ → K} (h : ∀ k < l.length, A.at l k = g k) (ha : A.val a = g l.length) :
    ∀ k < l.length + 1, A.at (l ++ [a]) k = g k := fun k hk => by
  rw [A.at_eq (by simpa using hk)]
  by_cases e : k < l.length
  · rw [List.getElem_append_left e, ← A.at_eq e, h k e]
  · obtain rfl : k = l.length := by omega
    simpa using ha
theorem Arith.good_push {l : List F} {a : F} (h : A.Good l) (ha : A.good a) : A.Good (l ++ [a]) := fun x hx => by
  rcases List.mem_append.1 hx with h' | h'
  · exact h x h'
  · rwa [List.mem_singleton.1 h']

theorem product_spec (b : Slice F) (i : Usize) (x : F) (hb : A.Good b.val) (hx : A.good x) :
    decode.product I b i x ⦃ r => A.good r ∧ A.val r = butOne (A.at b.val) b.val.length i.val (A.val x) ⦄ := by
  unfold decode.product decode.product_loop
  obtain ⟨o, e1, ho, ho'⟩ := (spec_equiv_exists _ _).1 A.one
  simp only [e1, bind_tc_ok]
  refine span_loop _ (fun k p => A.good p ∧ A.val p = butOne (A.at b.val) k i.val (A.val x)) _ _ _ _ (by simp)
    ⟨ho, by simp [ho', butOne]⟩ (fun k it it' p _ hk n ⟨hp, hp'⟩ => ?_) fun it p n h => ?_
  · simp only [decode.product_loop.body, n, bind_tc_ok]
    have hk : k.val < b.val.length := by simpa using hk
    show (if (k != i) = true then _ else _) ⦃ _ ⦄
    split
    · rename_i hki
      have hki : k.val ≠ i.val := by scalar_tac
      step as ⟨t, ht⟩
      have gt : A.good t := ht ▸ hb _ (List.getElem_mem _)
      step with A.sub _ _ hx gt as ⟨d, hd, hd'⟩
      step with A.mul _ _ hp hd as ⟨q, hq, hq'⟩
      refine ⟨hq, ?_⟩
      rw [hq', hp', hd', butOne, butOne, range_add_one, erase_insert_of_ne hki, prod_insert (by simp), A.at_eq hk, ht, mul_comm]
    · rename_i hki
      have hki : k.val = i.val := by scalar_tac
      simp only [spec_ok, true_and]
      refine ⟨hp, ?_⟩
      rw [hp', butOne, butOne, range_add_one, hki, erase_insert (by simp), erase_eq_of_notMem (by simp)]
  · simpa [decode.product_loop.body, n] using h
theorem weights_at_spec (b inv : Slice F) (x : F) (hb : A.Good b.val) (hi : A.Good inv.val) (hx : A.good x)
    (hl : inv.val.length = b.val.length)
    (hv : ∀ k < b.val.length, A.at inv.val k = (butOne (A.at b.val) b.val.length k (A.at b.val k))⁻¹) :
    decode.weights_at I b inv x ⦃ r => A.Good r.val ∧ r.val.length = b.val.length ∧
      ∀ k < b.val.length, A.at r.val k = lag (A.at b.val) b.val.length k (A.val x) ⦄ := by
  unfold decode.weights_at decode.weights_at_loop
  refine span_loop _ (fun k w => A.Good w.val ∧ w.val.length = k ∧
      ∀ j < k, A.at w.val j = lag (A.at b.val) b.val.length j (A.val x)) _ _ _ _ (by simp)
    ⟨by simp [Arith.Good], by simp, by simp⟩ (fun k it it' w _ hk n ⟨h1, h2, h3⟩ => ?_) fun it p n h => ?_
  · simp only [decode.weights_at_loop.body, n, bind_tc_ok]
    have hk : k.val < b.val.length := by simpa using hk
    step with product_spec A b k x hb hx as ⟨p, hp, hp'⟩
    step as ⟨t, ht⟩
    have gt : A.good t := ht ▸ hi _ (List.getElem_mem _)
    step with A.mul _ _ hp gt as ⟨q, hq, hq'⟩
    step as ⟨w', hw'⟩
    rw [hw']
    refine ⟨A.good_push h1 hq, by simp [h2], ?_⟩
    rw [← h2] at h3 ⊢
    refine A.at_push h3 ?_
    rw [hq', hp', h2, lag, ← hv k hk, A.at_eq (by omega), ht]
  · simpa [decode.weights_at_loop.body, n] using h
theorem weighed_spec (w ys : Slice F) (places : Slice Usize) (hw : A.Good w.val) (hy : A.Good ys.val)
    (hl : w.val.length ≤ places.val.length) (hp : ∀ p ∈ places.val, p.val < ys.val.length) :
    decode.weighed I w ys places ⦃ r => A.good r ∧ A.val r =
      ∑ i ∈ range w.val.length, A.at w.val i * A.at ys.val ((places.val.map (·.val)).getD i 0) ⦄ := by
  unfold decode.weighed decode.weighed_loop
  obtain ⟨o, e1, ho, ho'⟩ := (spec_equiv_exists _ _).1 A.zero
  simp only [e1, bind_tc_ok]
  refine span_loop _ (fun k s => A.good s ∧ A.val s =
      ∑ i ∈ range k, A.at w.val i * A.at ys.val ((places.val.map (·.val)).getD i 0)) _ _ _ _ (by simp)
    ⟨ho, by simp [ho']⟩ (fun k it it' s _ hk n ⟨hs, hs'⟩ => ?_) fun it p n h => ?_
  · simp only [decode.weighed_loop.body, n, bind_tc_ok]
    have hk : k.val < w.val.length := by simpa using hk
    step as ⟨t, ht⟩
    step as ⟨p, hp'⟩
    have hpl : p.val < ys.val.length := hp' ▸ hp _ (List.getElem_mem _)
    step as ⟨u, hu⟩
    have gt : A.good t := ht ▸ hw _ (List.getElem_mem _)
    have gu : A.good u := hu ▸ hy _ (List.getElem_mem _)
    step with A.mul _ _ gt gu as ⟨q, hq, hq'⟩
    step with A.add _ _ hs hq as ⟨z, hz, hz'⟩
    refine ⟨hz, ?_⟩
    have e : (places.val.map (·.val)).getD k.val 0 = p.val := by simp [hp', (by omega : k.val < places.val.length)]
    rw [hz', hs', hq', sum_range_succ, e, A.at_eq hk, A.at_eq hpl, ht, hu]
  · simpa [decode.weighed_loop.body, n] using h
end Refine.Moulin.Plan
