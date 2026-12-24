import Refine.Ogive.Proof.Circuit.Columns
/-! # The normal form of a table -/
noncomputable section
namespace Refine.Ogive.Circ
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust ogive
open Common hiding fixed
open Program
variable {x : circuit.Program} {c : Program}

/-- The n bytes of v hold the bits g. -/
def Marks (v : List U8) (n : ℕ) (g : ℕ → Bool) : Prop := v.length = n ∧ ∀ i < n, (v[i]!).val = (g i).toNat
theorem pass_spec (f : ℕ → Bool) {j k : ℕ} (hj : j < k) (a : alloc.vec.Vec U8) (step : Usize) (hs : step.val = 2 ^ j)
    (h : Marks a.val (2 ^ k) (Make.anf f j)) : circuit.Program.table_loop0_loop0 ⟨0#usize, alloc.vec.Vec.len a⟩ a step ⦃ r =>
      Marks r.val (2 ^ k) (Make.anf f (j + 1)) ⦄ := by
  unfold circuit.Program.table_loop0_loop0
  refine index_loop _ (fun t (r : alloc.vec.Vec U8) => Marks r.val (2 ^ k) fun i => if i < t then Make.anf f (j + 1) i else Make.anf f j i)
    _ _ _ _ (by simp) (by simpa using h) ?_ ?_
  · rintro i it it' v hi e ⟨h1, h2⟩
    replace hi : i.val < 2 ^ k := by rw [← h.1]; simpa using hi
    have band : (i &&& step).val = (i.val.testBit j).toNat * 2 ^ j := by rw [UScalar.val_and, hs, Nat.and_two_pow]
    simp only [circuit.Program.table_loop0_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair, lift]
    split
    · rename_i c
      have bit : i.val.testBit j = true := by
        by_contra n
        simp only [bne_iff_ne, ne_eq] at c
        exact c (UScalar.eq_of_val_eq (by rw [band]; simp [n]))
      have ep : (i ^^^ step).val = i.val ^^^ 2 ^ j := by rw [UScalar.val_xor, hs]
      have lp : i.val ^^^ 2 ^ j < 2 ^ k := Nat.xor_lt_two_pow hi (Nat.pow_lt_pow_right (by decide) hj)
      refine spec_bind (vec_read v _ (by omega)) fun u hu => ?_
      step as ⟨w, back, hw, hb⟩
      refine ⟨_, rfl, by rw [hb]; simpa using h1, fun p hp => ?_⟩
      rw [hb, alloc.vec.Vec.set_val_eq]
      by_cases d : p = i.val
      · subst d
        have e1 := h2 _ hp; have e2 := h2 _ lp
        have off : Make.anf f (j + 1) (i.val ^^^ 2 ^ j) = Make.anf f j (i.val ^^^ 2 ^ j) := by
          rw [Make.anf, if_neg (by simp [Nat.testBit_xor, bit])]
        simp only [lt_irrefl, if_false, off, ite_self] at e1 e2
        rw [getElem!_pos _ _ (by simpa using h1 ▸ hp), List.getElem_set_self, UScalar.val_xor, hw, hu, ep, e2, ← getElem!_pos v.val _ (h1 ▸ hp), e1]
        simp only [Nat.lt_succ_self, if_true, Make.anf, bit]
        cases Make.anf f j i.val <;> cases Make.anf f j (i.val ^^^ 2 ^ j) <;> rfl
      · have := h2 p hp
        simp only [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm d)] at this ⊢
        rw [this]; simp only [show p < i.val + 1 ↔ p < i.val by omega]
    · rename_i c
      have bit : i.val.testBit j = false := by
        by_contra n
        simp only [bne_iff_ne, ne_eq, not_not] at c
        rw [c] at band
        simp [(Bool.not_eq_false _).mp n] at band
      refine (spec_ok _).2 ⟨_, rfl, h1, fun p hp => ?_⟩
      rw [h2 p hp]
      by_cases d : p = i.val
      · subst d; simp [Make.anf, bit]
      · simp only [show p < i.val + 1 ↔ p < i.val by omega]
  · rintro it it' v e ⟨h1, h2⟩
    simp only [circuit.Program.table_loop0_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    refine (spec_ok _).2 ⟨_, rfl, h1, fun p hp => ?_⟩
    rw [h2 p hp]
    simp only [show p < (alloc.vec.Vec.len a).val by simpa [h.1] using hp, if_true]
theorem passes_spec (f : ℕ → Bool) {k : ℕ} (hk : k ≤ 4) (a : alloc.vec.Vec U8) (h : Marks a.val (2 ^ k) f) :
    circuit.Program.table_loop0 a 1#usize ⦃ r => Marks r.val (2 ^ k) (Make.anf f k) ⦄ := by
  have big : 2 ^ k ≤ 2 ^ 4 := Nat.pow_le_pow_right (by decide) hk
  have := usize_big
  unfold circuit.Program.table_loop0
  refine loop.spec_decr_nat (fun s => 2 ^ k - s.2.val) (fun s => ∃ j ≤ k, s.2.val = 2 ^ j ∧ Marks s.1.val (2 ^ k) (Make.anf f j)) _ _ _ ?_
    ⟨0, by omega, rfl, h⟩
  rintro ⟨v, step⟩ ⟨j, hj, e, hv⟩
  dsimp only at e hv
  simp only [circuit.Program.table_loop0.body]
  split
  · rename_i c
    replace c : 2 ^ j < 2 ^ k := by rw [← e, ← hv.1]; simpa using c
    have lt : j < k := (Nat.pow_lt_pow_iff_right (by decide)).1 c
    refine spec_bind (pass_spec f lt v step e hv) fun r hr => ?_
    step as ⟨s, hs⟩
    have : 0 < 2 ^ j := by positivity
    exact ⟨⟨j + 1, lt, by rw [hs, e, pow_succ], hr⟩, by omega⟩
  · rename_i c
    replace c : ¬ 2 ^ j < 2 ^ k := by rw [← e, ← hv.1]; simpa using c
    obtain rfl : j = k := by
      by_contra n
      exact c (Nat.pow_lt_pow_right (by decide) (by omega))
    exact (spec_ok _).2 hv
theorem table_spec (h : IsBuilt x c) (hs : c.ops.length < 2048) (mono : Slice Usize) {m : List ℕ} (em : nats mono.val = m) (hm : c.Has m)
    {k : ℕ} (hk : k ≤ 4) (hl : m.length = 2 ^ k) (values : Slice U8) {f : ℕ → Bool} (hv : IsTable values.val m.length f) :
    circuit.Program.table x mono values ⦃ Ran (Make.table m f) c 1 IsWire ⦄ := by
  have big : 2 ^ k ≤ 2 ^ 4 := Nat.pow_le_pow_right (by decide) hk
  unfold circuit.Program.table
  rw [to_vec_eq, bind_tc_ok]
  refine spec_bind (passes_spec f hk _ ⟨by simpa [hl, upTo] using congrArg List.length hv, fun i hi => ?_⟩) fun a ha => ?_
  · rw [vec_mk_val, ← nats_get, hv]; simp [upTo, hl, hi]
  refine spec_bind (Pₘ := fun t => nats t.val = ((List.range m.length).filter (Make.anf f k)).map (m[·]!)) ?_ fun t ht => ?_
  · unfold circuit.Program.table_loop1
    refine index_loop _ (fun p (t : alloc.vec.Vec Usize) => nats t.val = ((List.range p).filter (Make.anf f k)).map (m[·]!)) _ _ _ _
      (by simp) rfl ?_ ?_
    · intro i it it' t hi e ht
      replace hi : i.val < 2 ^ k := by rw [← ha.1]; simpa using hi
      simp only [circuit.Program.table_loop1.body, e, bind_tc_ok, Std.uncurry_apply_pair]
      refine spec_bind (vec_read a i (ha.1 ▸ hi)) fun u hu => ?_
      have eu := ha.2 _ hi
      rw [← hu] at eu
      rw [List.range_succ, List.filter_append, List.map_append]
      split
      · rename_i d
        have on : Make.anf f k i.val = true := by
          rw [d] at eu; revert eu; cases Make.anf f k i.val <;> simp
        refine spec_bind (word_slice mono em i rfl (by omega)) fun w hw => spec_bind (word_push t ht w hw ?_) fun t' ht' => (spec_ok _).2 ⟨_, rfl, ?_⟩
        · have := List.length_filter_le (Make.anf f k) (List.range i.val)
          simp at this ⊢; omega
        · rw [ht']; simp [on]
      · rename_i d
        have off : Make.anf f k i.val = false := by
          by_contra n
          exact d (UScalar.eq_of_val_eq (by rw [eu, (Bool.not_eq_false _).mp n]; rfl))
        exact (spec_ok _).2 ⟨_, rfl, by rw [ht]; simp [off]⟩
    · intro it it' t e ht
      simp only [circuit.Program.table_loop1.body, e, bind_tc_ok, Std.uncurry_apply_pair]
      exact (spec_ok _).2 ⟨_, rfl, by rw [ht, hl, ← ha.1]; simp⟩
  rw [Make.table, show m.length.log2 = k by rw [hl, Nat.log2_two_pow]]
  refine sum_spec h hs _ (by rw [deref_val, ht]) fun y hy => ?_
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hy
  exact hm.get (List.mem_range.1 (List.mem_of_mem_filter hi))
end Refine.Ogive.Circ
