import Refine.Aggregate.Proof.Layers.MathCarry
import Refine.Aggregate.Proof.Layers.Sizes
open aggregate_verify.outer.keccak_layers

namespace Refine.Aggregate.Layers
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Finset Refine.Aggregate.Math.Layers Aggregate.Iop Aggregate.Iop.Keccak
variable {F E : Type} [Field E] {I : aggregate_verify.subfield.Fe F} {φ : F → E}

omit [Field E] in
theorem push_col_spec (φ : F → E) (c : alloc.vec.Vec (aggregate_verify.outer.keccak_layers.Carried F)) (kind : U8) (col : Usize) (cc : F)
    (hcol : col.val < 1000) (hc : c.length < 2000) :
    push_col I c kind col cc ⦃ o => o.length = c.length + 1 ∧
      cars φ o.val = cars φ c.val ++ [((kind.val, .inl col.val, φ cc), 5)] ⦄ := by
  unfold push_col
  step as ⟨i, hi⟩
  have e : i.val = col.val := by scalar_tac
  step as ⟨o, ho⟩
  simp [cars, car, ho, e]

omit [Field E] in
theorem push_const_spec (φ : F → E) (c : alloc.vec.Vec (aggregate_verify.outer.keccak_layers.Carried F)) (kind : U8) (word : U64) (cc : F) (i : Usize)
    (hi : i.val < 6) (hc : c.length < 2000) :
    push_const I c kind word cc i ⦃ o => o.length = c.length + 1 ∧
      cars φ o.val = cars φ c.val ++ [((kind.val, .inr word.val, φ cc), i.val)] ⦄ := by
  unfold push_const
  step as ⟨j, hj⟩
  have e : j.val = i.val := by scalar_tac
  step as ⟨o, ho⟩
  simp [cars, car, ho, e]

@[step] theorem push_lanes_spec (h : FeOk I φ) (c : alloc.vec.Vec (aggregate_verify.outer.keccak_layers.Carried F)) (w : Array F 5#usize)
    (e : Array F 8#usize) (hc : c.length ≤ 1000) :
    push_lanes I c w e ⦃ o => o.length = c.length + 72 ∧
      cars φ o.val = cars φ c.val ++ tagged 5 (laneLoop (tab φ w.val) (tab φ e.val) 25) ⦄ := by
  unfold push_lanes push_lanes_loop
  apply range_loop _ _ (fun k (o : alloc.vec.Vec (aggregate_verify.outer.keccak_layers.Carried F)) =>
    o.length = c.length + 2 * k + 2 * min k 7 + (k - 17) ∧
      cars φ o.val = cars φ c.val ++ tagged 5 (laneLoop (tab φ w.val) (tab φ e.val) k))
  · intro it it' o ho hn
    simp only [push_lanes_loop.body, hn, bind_tc_ok]
    simpa using ho
  · rintro l it it' o hl ⟨hlen, ho⟩ hn
    simp only [push_lanes_loop.body, hn, bind_tc_ok]
    have hl' : l.val < 25 := by simpa using hl
    have hb : o.length ≤ 1100 := by omega
    step as ⟨i, hi⟩
    step with arr_get φ as ⟨t, ht⟩
    step as ⟨i1, hi1⟩
    step with arr_get φ as ⟨t1, h1⟩
    step as ⟨x, hx⟩
    have ex : φ x = tab φ w.val (l.val % 5) * tab φ e.val (l.val / 5) := by rw [hx, ht, h1, hi, hi1]
    step as ⟨i2, h2⟩
    step with push_col_spec φ as ⟨o1, l1, c1⟩
    step as ⟨i3, h3⟩
    step with push_col_spec φ as ⟨o2, l2, c2⟩
    by_cases a : l.val < 7
    · rw [if_pos (by scalar_tac)]
      step as ⟨i4, h4⟩
      step with push_col_spec φ as ⟨o3, l3, c3⟩
      step as ⟨i5, h5⟩
      step with push_col_spec φ as ⟨o4, l4, c4⟩
      rw [if_neg (by scalar_tac)]
      refine (spec_ok _).2 (Or.inl ⟨_, rfl, by omega, ?_⟩)
      simp [laneLoop, laneWords, tagged, a, show ¬ 17 ≤ l.val by omega, c4, c3, c2, c1, ho, h2, h3, h4, h5, ex]
    · rw [if_neg (by scalar_tac)]
      simp only [bind_tc_ok]
      by_cases b : 17 ≤ l.val
      · rw [if_pos (by scalar_tac)]
        step as ⟨i4, h4⟩
        step with push_col_spec φ as ⟨o3, l3, c3⟩
        refine Or.inl ⟨_, rfl, by omega, ?_⟩
        simp [laneLoop, laneWords, tagged, a, b, c3, c2, c1, ho, h2, h3, h4, ex]
      · rw [if_neg (by scalar_tac)]
        refine (spec_ok _).2 (Or.inl ⟨_, rfl, by omega, ?_⟩)
        simp [laneLoop, laneWords, tagged, a, b, c2, c1, ho, h2, h3, ex]
  · simp
  · simp [laneLoop, tagged]

@[step] theorem push_ands_spec (h : FeOk I φ) (c : alloc.vec.Vec (aggregate_verify.outer.keccak_layers.Carried F)) (w : Array F 5#usize) (eta : F)
    (e : Array F 8#usize) (hc : c.length ≤ 1000) :
    push_ands I c w eta e ⦃ o => o.length = c.length + 24 ∧
      cars φ o.val = cars φ c.val ++ tagged 5 (andLoop (tab φ w.val) (tab φ e.val) (φ eta) 8) ⦄ := by
  unfold push_ands push_ands_loop
  step as ⟨e2, he2⟩
  step as ⟨t0, ht0⟩
  step as ⟨e3, he3⟩
  apply range_loop _ _ (fun k (o : alloc.vec.Vec (aggregate_verify.outer.keccak_layers.Carried F)) => o.length = c.length + 3 * k ∧
    cars φ o.val = cars φ c.val ++ tagged 5 (andLoop (tab φ w.val) (tab φ e.val) (φ eta) k))
  · intro it it' o ho hn
    simp only [push_ands_loop.body, hn, bind_tc_ok]
    simpa using ho
  · rintro y it it' o hy ⟨hlen, ho⟩ hn
    simp only [push_ands_loop.body, hn, bind_tc_ok]
    have hy' : y.val < 8 := by simpa using hy
    step with arr_get φ as ⟨t, ht⟩
    step with arr_get φ as ⟨t1, h1⟩
    step as ⟨t2, h2⟩
    step as ⟨t3, h3⟩
    step with arr_get φ as ⟨t4, h4⟩
    step as ⟨t5, h5⟩
    step with push_col_spec φ as ⟨o1, l1, c1⟩
    step as ⟨i, hi⟩
    step with arr_get φ as ⟨t6, h6⟩
    step with arr_get φ as ⟨t7, h7⟩
    step as ⟨t8, h8⟩
    step as ⟨t9, h9⟩
    step with arr_get φ as ⟨t10, h10⟩
    step as ⟨t11, h11⟩
    step with push_col_spec φ as ⟨o2, l2, c2⟩
    step as ⟨i1, hi1⟩
    step with arr_get φ as ⟨t12, h12⟩
    step with arr_get φ as ⟨t13, h13⟩
    step as ⟨t14, h14⟩
    step with push_col_spec φ as ⟨o3, l3, c3⟩
    refine Or.inl ⟨_, rfl, by omega, ?_⟩
    simp [andLoop, andWords, tagged, c3, c2, c1, ho, hi, hi1, h14, h13, h12, h11, h10, h9, h8, h7, h6, h5, h4, h3, h2,
      h1, ht, he3, ht0, he2]
  · simp
  · simp [andLoop, tagged]

@[step] theorem push_rc_spec (h : FeOk I φ) (c : alloc.vec.Vec (aggregate_verify.outer.keccak_layers.Carried F))
    (i : Usize) (x : F) (hi : i.val < 6) (hc : c.length ≤ 1000) :
    push_rc I c i x ⦃ o => o.length = c.length + 4 ∧
      cars φ o.val = cars φ c.val ++ tagged i.val (constants i.val (φ x)) ⦄ := by
  unfold push_rc
  step as ⟨w1, h1⟩
  step with push_const_spec φ as ⟨o1, l1, c1⟩
  step as ⟨w2, h2⟩
  step with push_const_spec φ as ⟨o2, l2, c2⟩
  step as ⟨w3, h3⟩
  step with push_const_spec φ as ⟨o3, l3, c3⟩
  step as ⟨w4, h4⟩
  step with push_const_spec φ as ⟨o4, l4, c4⟩
  refine ⟨by omega, ?_⟩
  simp [constants, tagged, c4, c3, c2, c1, h1, h2, h3, h4]

theorem scale_table_spec (h : FeOk I φ) (ks scale : Array F 6#usize) (h0 : tab φ scale.val 0 = 1) :
    scale_carried_loop0 I ⟨1#usize, 6#usize⟩ ks scale ⦃ s => ∀ i < 6, tab φ s.val i = scaleLoop (tab φ ks.val) i ⦄ := by
  unfold scale_carried_loop0
  apply range_loop _ _ (fun k (s : Array F 6#usize) => 1 ≤ k ∧ ∀ i < k, tab φ s.val i = scaleLoop (tab φ ks.val) i)
  · intro it it' s hs hn
    simp only [scale_carried_loop0.body, hn, bind_tc_ok]
    simpa using hs.2
  · rintro i it it' s hi ⟨h1, hs⟩ hn
    simp only [scale_carried_loop0.body, hn, bind_tc_ok]
    have hi' : i.val < 6 := by simpa using hi
    step as ⟨i1, e1, _⟩
    step with arr_get φ as ⟨t, ht⟩
    step as ⟨i2, e2, _⟩
    step with arr_get φ as ⟨t1, ht1⟩
    step as ⟨t2, ht2⟩
    step with arr_set φ as ⟨a, ha⟩
    refine Or.inl ⟨_, rfl, by omega, fill_step ha hs ?_⟩
    obtain ⟨n, hn⟩ : ∃ n, i.val = n + 1 := ⟨i.val - 1, by omega⟩
    rw [ht2, ht, ht1, e1, e2, hn, scaleLoop, Nat.add_sub_cancel, hs n (by omega)]
  · simp
  · refine ⟨by simp, fun i hi => ?_⟩
    obtain rfl : i = 0 := by simpa using hi
    exact h0

@[step] theorem scale_carried_spec (h : FeOk I φ) (c : Slice (aggregate_verify.outer.keccak_layers.Carried F)) (ks : Array F 6#usize)
    (hc : ∀ x ∈ cars φ c.val, x.2 ≤ 5) :
    scale_carried I c ks ⦃ o => o.length = c.length ∧ words φ o.val = scaled (tab φ ks.val) 0 (cars φ c.val) ⦄ := by
  unfold scale_carried
  step as ⟨o, ho⟩
  step with scale_table_spec h ks _ (by rw [Array.repeat_val, tab_replicate]; simpa using ho) as ⟨sc, hsc⟩
  rw [← scaled_zero]
  unfold scale_carried_loop1
  apply range_loop _ _ (fun k (s : Slice (aggregate_verify.outer.keccak_layers.Carried F)) => s.length = c.length ∧
    (∀ n, k ≤ n → s.val[n]? = c.val[n]?) ∧ ∀ n < k, s.val[n]?.map (fun x => (car φ x).1) =
      c.val[n]?.map fun x => ((car φ x).1.1, (car φ x).1.2.1, (car φ x).1.2.2 * scaleLoop (tab φ ks.val) (car φ x).2))
  · rintro it it' s ⟨hl, -, hs⟩ hn
    simp only [scale_carried_loop1.body, hn, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, hl, List.ext_getElem? fun n => ?_⟩
    simp only [words, cars, List.map_map, List.getElem?_map]
    by_cases a : n < c.length
    · exact hs n (by simpa using a)
    · rw [List.getElem?_eq_none (l := s.val) (by simp at hl a ⊢; omega),
        List.getElem?_eq_none (l := c.val) (by simpa using a)]
      rfl
  · rintro n it it' s hn' ⟨hl, hu, hs⟩ hn
    simp only [scale_carried_loop1.body, hn, bind_tc_ok]
    have hk : n.val < c.val.length := by simpa using hn'
    have hk' : n.val < s.val.length := by simp at hl; omega
    have e : s.val[n.val] = c.val[n.val] := by
      have := hu n.val le_rfl
      rw [List.getElem?_eq_getElem hk, List.getElem?_eq_getElem hk'] at this
      exact Option.some.inj this
    have hor : c.val[n.val].origin.val ≤ 5 := hc _ (List.mem_map_of_mem (List.getElem_mem hk))
    step as ⟨x, hx⟩
    step as ⟨x1, hx1⟩
    step as ⟨i, hi⟩
    have ei : i.val = c.val[n.val].origin.val := by rw [← e, ← hx1]; scalar_tac
    step with arr_get φ as ⟨t, ht⟩
    step as ⟨t1, ht1⟩
    step as ⟨x2, back, hx2, hback⟩
    refine Or.inl ⟨_, rfl, by simpa [hback] using hl, fun m hm => ?_, fun m hm => ?_⟩
    · rw [hback, Slice.set_val_eq, List.getElem?_set_ne (by omega)]
      exact hu m (by omega)
    · rw [hback, Slice.set_val_eq]
      rcases Nat.lt_succ_iff_lt_or_eq.1 hm with a | rfl
      · rw [List.getElem?_set_ne (by omega)]
        exact hs m a
      · rw [List.getElem?_set_self hk', List.getElem?_eq_getElem hk]
        simp [car, ht1, ht, hx2, hx, e, ei, hsc _ (show c.val[n.val].origin.val < 6 by omega)]
  · simp
  · simp

end Refine.Aggregate.Layers
