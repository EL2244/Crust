import Refine.Nunatak.Statement.Relations
import Refine.Nunatak.Proof.Adder
/-! # The numbers of products, a new part, one product relation, and the layout of factors -/
noncomputable section
namespace Refine.Nunatak
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common Rust Rust.Scalar _root_.Nunatak _root_.Nunatak.Adder nunatak
open nunatak.adder (Side Planes Shares)
open Classical

/-! ## The layout of factors -/

/-- The place of factor t of relation j, when the relations have pr products. -/
def slotOf (pr : List ℕ) (j t : ℕ) : ℕ := (pr.take j).sum + t
theorem factorsOf_cons (a : List Bit × Bit) (l : List (List Bit × Bit)) : factorsOf (a :: l) = a.1 ++ factorsOf l := by
  simp [factorsOf]
theorem factorsOf_append (l l' : List (List Bit × Bit)) : factorsOf (l ++ l') = factorsOf l ++ factorsOf l' := by
  simp [factorsOf]
theorem factorsOf_length (l : List (List Bit × Bit)) : (factorsOf l).length = (l.map (·.1.length)).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [factorsOf_cons, ih]
/-- Factor t of relation j stands at slotOf. -/
theorem factorsOf_slot (l : List (List Bit × Bit)) {j t : ℕ} (hj : j < l.length) (ht : t < (l[j]'hj).1.length) :
    (factorsOf l).getD (slotOf (l.map (·.1.length)) j t) 0 = (l[j]'hj).1[t]'ht := by
  induction l generalizing j with
  | nil => simp at hj
  | cons a l ih =>
    cases j with
    | zero =>
      simp only [slotOf, List.take_zero, List.sum_nil, zero_add, factorsOf_cons, List.getElem_cons_zero] at ht ⊢
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_left ht, List.getElem?_eq_getElem ht]; rfl
    | succ j =>
      have hj' : j < l.length := by simpa using hj
      have := ih hj' (by simpa using ht)
      simp only [slotOf, List.map_cons, List.take_succ_cons, List.sum_cons, factorsOf_cons, List.getElem_cons_succ] at this ⊢
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), show a.1.length + ((l.map (·.1.length)).take j).sum
        + t - a.1.length = slotOf (l.map (·.1.length)) j t by simp [slotOf]; omega, ← List.getD_eq_getElem?_getD]
      exact this
theorem factorsOf_beyond (l : List (List Bit × Bit)) {s : ℕ} (hs : (l.map (·.1.length)).sum ≤ s) : (factorsOf l).getD s 0 = 0 := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [factorsOf_length]; exact hs)]; rfl
/-- Each place below the sum is the place of one factor of one relation. -/
theorem slot_cover (pr : List ℕ) {s : ℕ} (hs : s < pr.sum) : ∃ j, ∃ hj : j < pr.length, ∃ t < pr[j], slotOf pr j t = s := by
  induction pr generalizing s with
  | nil => simp at hs
  | cons a pr ih =>
    by_cases c : s < a
    · exact ⟨0, by simp, s, c, by simp [slotOf]⟩
    · obtain ⟨j, hj, t, ht, e⟩ := ih (s := s - a) (by simp at hs; omega)
      exact ⟨j + 1, by simpa using hj, t, by simpa using ht, by simp [slotOf] at e ⊢; omega⟩
theorem constsOf_get (l : List (List Bit × Bit)) {j : ℕ} (hj : j < l.length) : (constsOf l).getD j 0 = (l[j]'hj).2 := by
  simp [constsOf, List.getD_eq_getElem?_getD, hj]
theorem constsOf_beyond (l : List (List Bit × Bit)) {j : ℕ} (hj : l.length ≤ j) : (constsOf l).getD j 0 = 0 := by
  simp [constsOf, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simpa using hj)]

/-! ## The numbers of products -/

theorem proof_eq_spec (a b : adder.Proof) : adder.Proof.Insts.CoreCmpPartialEqProof.eq a b ⦃ r => (r = true ↔ a = b) ⦄ := by
  cases a <;> cases b <;> simp [adder.Proof.Insts.CoreCmpPartialEqProof.eq, read_discriminant, adder.Proof.read_discriminant]
theorem products_length (side : Side) (proof : adder.Proof) :
    (products side proof).length = if proof = .Dealer then dealtCount side else (shape side).n - 3 := by
  have := shape_bounds side
  cases proof <;> simp [products] <;> omega
theorem products_le (side : Side) (proof : adder.Proof) : ∀ x ∈ products side proof, x ≤ 7 := by
  cases proof <;> simp [products] <;> intro x hx <;> omega
/-- The list that shape fills: 7 first, 3 from place a to place k - 1, and 2 elsewhere. -/
def shapeFill (n a k : ℕ) : List ℕ := List.ofFn fun i : Fin n => if i.val = 0 then 7 else if a ≤ i.val ∧ i.val < k then 3 else 2
theorem shape_spec (side : Side) (proof : adder.Proof) :
    adder.shape side proof ⦃ v => nats v.val = products side proof ⦄ := by
  have bd := shape_bounds side
  unfold adder.shape
  step with proof_eq_spec as ⟨b, eb⟩
  split
  · rename_i e
    obtain rfl : proof = .Dealer := eb.1 e
    step with dealt_shape as ⟨n, en⟩
    step with zeros core.clone.CloneU32 (fun _ => rfl) as ⟨v, ev⟩
    simp [nats, ev, en, products]
  · rename_i e
    have e' : proof ≠ .Dealer := fun x => e (eb.2 x)
    step with openings_shape as ⟨n, en⟩
    step with zeros core.clone.CloneU32 (fun _ => rfl) as ⟨v, ev⟩
    have lv : v.val.length = (shape side).n - 3 := by simp [ev, en]
    step as ⟨x, back, ex, hb⟩
    step with steps_shape as ⟨a, ea⟩
    step with openings_shape as ⟨o, eo⟩
    have l0 : (back 7#u32).val.length = (shape side).n - 3 := by rw [hb]; simp [lv]
    unfold adder.shape_loop
    refine index_loop _ (fun k (u : alloc.vec.Vec U32) => a.val ≤ k ∧ u.val.length = (shape side).n - 3 ∧
      ∀ i < (shape side).n - 3, (u.val[i]!).val = if i = 0 then 7 else if a.val ≤ i ∧ i < k then 3 else 2) _ a o _
      (by omega) ⟨le_rfl, l0, fun i hi => ?_⟩ ?_ ?_
    · rw [hb, alloc.vec.Vec.set_val_eq, getElem!_pos _ _ (by simp [lv]; omega), List.getElem_set]
      by_cases c : i = 0
      · subst c; simp
      · rw [if_neg (by simp; omega), if_neg c, if_neg (by omega)]
        simp [ev]
    · rintro i it it' u hi e ⟨ai, lu, hu⟩
      simp only [adder.shape_loop.body, e, bind_tc_ok]
      step as ⟨y, back', ey, hb'⟩
      refine ⟨_, rfl, by omega, by rw [hb', alloc.vec.Vec.set_val_eq]; simp [lu], fun k hk => ?_⟩
      rw [hb', alloc.vec.Vec.set_val_eq, getElem!_pos _ _ (by rw [List.length_set, lu]; exact hk), List.getElem_set]
      by_cases c : i.val = k
      · rw [if_pos c]; simp only [show (3#u32 : U32).val = 3 from rfl]
        rw [if_neg (by omega), if_pos (by omega)]
      · rw [if_neg c, ← getElem!_pos u.val k (by rw [lu]; exact hk), hu k hk]
        split_ifs <;> first | rfl | omega
    · rintro it it' u e ⟨-, lu, hu⟩
      simp only [adder.shape_loop.body, e, bind_tc_ok]
      refine ⟨_, rfl, ?_⟩
      have lp : (products side proof).length = (shape side).n - 3 := by
        rw [products_length, if_neg e']
      refine List.ext_getElem (by simp [nats, lu, lp]) fun i h1 h2 => ?_
      have := hu i (by simpa [nats, lu] using h1)
      rw [getElem!_pos _ _ (by simpa [nats] using h1)] at this
      simp only [nats, List.getElem_map, this]
      cases proof
      · exact absurd rfl e'
      all_goals
        simp only [products, List.getElem_cons, List.getElem_append, List.getElem_replicate, List.length_replicate,
          List.length_cons]
        split_ifs <;> first | rfl | omega

theorem cap' {n words : ℕ} (hn : n ≤ 128) (h : words < 2 ^ 20) : n * words ≤ Usize.max := by
  have := usize_big
  have := Nat.mul_le_mul hn h.le
  omega
/-- Part.new gives planes of zeros: one factor plane for each product of the side's relations, and one linear plane for each relation. -/
theorem Part.new_spec (side : Side) (proof : adder.Proof) (words : Usize) (hw : words.val < 2 ^ 20) :
    adder.Part.new side proof words ⦃ P => Shaped P.factors (products side proof).sum words.val ∧
      Shaped P.linear (products side proof).length words.val ∧ (∀ j : ℕ, (P.factors.data.val[j]!).val = 0) ∧
      ∀ j : ℕ, (P.linear.data.val[j]!).val = 0 ⦄ := by
  have bd := shape_bounds side
  have len := products_length side proof
  have le := products_le side proof
  have lsum : (products side proof).sum ≤ 128 := by
    cases proof <;> simp [products, List.sum_replicate, dealtCount] <;> omega
  unfold adder.Part.new
  step with shape_spec as ⟨v, ev⟩
  have lv : v.val.length = (products side proof).length := by simpa [nats] using congrArg List.length ev
  have lv' : (alloc.vec.Vec.len v).val = (products side proof).length := by rw [← lv]; rfl
  unfold adder.Part.new_loop
  refine spec_bind (index_loop _ (fun k (x : Usize) => x.val = ((products side proof).take k).sum)
    (fun x : Usize => x.val = (products side proof).sum) _ _ _ (by simp) (by simp) ?_ ?_) ?_
  · intro i it it' x hi e hx
    have hi' : i.val < (products side proof).length := lv' ▸ hi
    simp only [adder.Part.new_loop.body, e, bind_tc_ok]
    have hy : (v.val[i.val]'(lv ▸ hi')).val = (products side proof)[i.val] := by
      have := congrArg (·[i.val]?) ev
      simp only [nats, List.getElem?_map, List.getElem?_eq_getElem (lv ▸ hi' : i.val < v.val.length),
        List.getElem?_eq_getElem hi', Option.map_some, Option.some.injEq] at this
      exact this
    have sl : ((products side proof).take (i.val + 1)).sum ≤ 128 :=
      (List.Sublist.sum_le_sum (List.take_sublist _ _) (fun _ _ => Nat.zero_le _)).trans lsum
    rw [List.sum_take_succ _ _ hi'] at sl
    step as ⟨y, ey⟩
    step as ⟨z, ez⟩
    have hz : z.val = (products side proof)[i.val] := by
      rw [ez, UScalar.cast_val_eq]; simp only [ey, hy]
      exact Nat.mod_eq_of_lt (lt_of_le_of_lt (le _ (List.getElem_mem _)) (by have := Usize.max_def; cases System.Platform.numBits_eq <;> simp_all [Usize.numBits]))
    step as ⟨s, es⟩
    refine ⟨_, rfl, ?_⟩
    rw [es, hx, List.sum_take_succ _ _ hi', hz]
  · intro it it' x e hx
    simp only [adder.Part.new_loop.body, e, bind_tc_ok]
    exact ⟨_, rfl, by rw [hx, lv', List.take_length]⟩
  intro s hs
  step with planes_zero_spec s words (by rw [hs]; exact cap' lsum hw) as ⟨F, f1, f2⟩
  step with planes_zero_spec (alloc.vec.Vec.len v) words (by
    rw [lv']; split at len <;> rw [len] <;> exact cap' (by simp [dealtCount]; omega) hw) as ⟨Lp, l1, l2⟩
  exact ⟨hs ▸ f1, by simpa [lv'] using l1, f2, l2⟩

end Refine.Nunatak
