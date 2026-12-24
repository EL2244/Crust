import Refine.MoulinMajorityFull.Proof.DealAdd
import Refine.MoulinMajorityFull.Proof.PackedSumsCover2
noncomputable section
namespace Refine.MoulinMajorityFull.Packed
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow moulin_majority_full
open Refine.MoulinMajorityFull.Turns (span_loop nextOf)
variable {F : Type} {I : field.Scalar F} {m : ℕ} [Fact m.Prime]

theorem coordinator_next_spec (st : alloc.vec.Vec Usize) (r jj d : Usize) (hj : jj.val ≤ r.val)
    (hl : (r.val + 1) * d.val ≤ st.val.length) :
    packed.sums.Layout.sums_loop0 { start := 0#usize, «end» := d } st r jj (alloc.vec.Vec.with_capacity Usize d) ⦃ nx =>
      nx.val.map (·.val) = (List.range d.val).map (fun i => (st.val.map (·.val)).getD ((r.val + 1) * i + jj.val) 0) ⦄ := by
  have hmx : st.val.length ≤ Usize.max := st.property
  unfold packed.sums.Layout.sums_loop0
  refine span_loop _ (fun p (nx : alloc.vec.Vec Usize) =>
    nx.val.map (·.val) = (List.range p).map (fun i => (st.val.map (·.val)).getD ((r.val + 1) * i + jj.val) 0)) _ _ _ _ (by simp)
    (by simp [alloc.vec.Vec.with_capacity]) ?_ ?_
  · intro i it it' nx hi en I0
    simp only [packed.sums.Layout.sums_loop0.body, en, bind_tc_ok]
    have hidx : (r.val + 1) * i.val + jj.val < st.val.length := by
      have : (r.val + 1) * i.val + (r.val + 1) ≤ (r.val + 1) * d.val := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hi
      omega
    have f1 : r.val + 1 ≤ Usize.max := by
      have : r.val + 1 ≤ (r.val + 1) * d.val := Nat.le_mul_of_pos_right _ (by omega)
      omega
    have f2 : (r.val + 1) * i.val + jj.val ≤ Usize.max := by omega
    step as ⟨i1, hi1⟩
    step as ⟨i2, hi2⟩
    step as ⟨i3, hi3⟩
    step as ⟨x, hx⟩
    step as ⟨nx', hnx'⟩
    · have := congrArg List.length I0; simp at this; scalar_tac
    refine ⟨_, rfl, ?_⟩
    rw [hnx', List.map_append, I0, List.range_succ, List.map_append]
    simp only [List.map_cons, List.map_nil, hx, hi3, hi2, hi1]
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hidx]; rfl
  · intro it it' nx en I0
    simp only [packed.sums.Layout.sums_loop0.body, en, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, I0⟩

theorem coordinator_column_spec (L : Laws I m) (tel : alloc.vec.Vec Bool) (told : Slice F) (hg : ∀ x ∈ told.val, L.good x)
    (d r jj g : Usize) (hr : 0 < r.val) (hj : jj.val < r.val) (hsm : r.val ≤ 128 ∧ d.val ≤ 128)
    (cellf : ℕ → Bool) (htel : tel.val = (List.range (r.val * d.val * r.val)).map cellf)
    (N0 : ℕ → ℕ) (hN : ∀ i < d.val, cellf ((d.val * (g.val % r.val) + i) * r.val + jj.val) → N0 i < told.val.length)
    (nx : alloc.vec.Vec Usize) (hnx : nx.val.map (·.val) = (List.range d.val).map N0)
    (col : alloc.vec.Vec F) (hcl : col.val.length = d.val) (hcg : Goods L col.val) :
    packed.sums.Layout.sums_loop1_loop0 I { start := 0#usize, «end» := d } tel told d r jj nx col g ⦃ res =>
      res.1.val.map (·.val) = (List.range d.val).map (fun i =>
        N0 i + if cellf ((d.val * (g.val % r.val) + i) * r.val + jj.val) then 1 else 0) ∧
      Goods L res.2.val ∧ res.2.val.map L.val = (List.range d.val).map (fun i =>
        if cellf ((d.val * (g.val % r.val) + i) * r.val + jj.val) then (told.val.map L.val).getD (N0 i) 0 else 0) ⦄ := by
  obtain ⟨t, et, ht1, ht2⟩ := spec_imp_exists L.zero
  have htl : tel.val.length = r.val * d.val * r.val := by rw [htel]; simp
  set Tf : ℕ → Bool := fun i => cellf ((d.val * (g.val % r.val) + i) * r.val + jj.val) with hTf
  unfold packed.sums.Layout.sums_loop1_loop0
  refine span_loop _ (fun p (st : alloc.vec.Vec Usize × alloc.vec.Vec F) =>
    st.1.val.map (·.val) = (List.range d.val).map (fun i => N0 i + if i < p ∧ Tf i then 1 else 0) ∧
    Goods L st.2.val ∧ st.2.val.length = d.val ∧
    ∀ i < d.val, i < p → (st.2.val.map L.val).getD i 0 = if Tf i then (told.val.map L.val).getD (N0 i) 0 else 0)
    _ _ _ _ (by simp) ⟨by rw [hnx]; simp, hcg, hcl, fun i _ h => absurd h (by simp)⟩ ?_ ?_
  · rintro i it it' ⟨nx', cl⟩ hi en ⟨j1, j2, j3, j4⟩
    simp only [packed.sums.Layout.sums_loop1_loop0.body, en, bind_tc_ok]
    dsimp only at j1 j2 j3 j4
    have hnl : nx'.val.length = d.val := by have := congrArg List.length j1; simpa using this
    have hmd : g.val % r.val < r.val := Nat.mod_lt _ hr
    have hpos : (d.val * (g.val % r.val) + i.val) * r.val + jj.val < r.val * d.val * r.val := by
      have h1 : d.val * (g.val % r.val) + i.val < d.val * r.val := by
        have : d.val * (g.val % r.val) + d.val ≤ d.val * r.val := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hmd
        omega
      have : (d.val * (g.val % r.val) + i.val) * r.val + r.val ≤ d.val * r.val * r.val := by
        rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ h1
      have e : d.val * r.val * r.val = r.val * d.val * r.val := by ring
      omega
    have hbig := pkUsizeBig
    have b1 : r.val * d.val * r.val ≤ 128 * 128 * 128 := by have := hsm.1; have := hsm.2; gcongr
    step as ⟨old, back, hold, hback⟩
    simp only [et, bind_tc_ok]
    step as ⟨i1, hi1⟩
    step as ⟨i2, hi2⟩
    step as ⟨i3, hi3⟩
    step as ⟨i4, hi4⟩
    step as ⟨i5, hi5⟩
    have hi5v : i5.val = (d.val * (g.val % r.val) + i.val) * r.val + jj.val := by rw [hi5, hi4, hi3, hi2, hi1]
    step as ⟨b, hb⟩
    have hbv : b = Tf i.val := by
      rw [hb]; simp only [htel, hi5v, List.getElem_map, List.getElem_range]; rfl
    have hgetD : ∀ (l : List F) (k : ℕ) (x : F), k < l.length → ((l.set k x).map L.val).getD k 0 = L.val x := by
      intro l k x hk; rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_set_self hk]; rfl
    have hgetD' : ∀ (l : List F) (k k' : ℕ) (x : F), k' ≠ k → ((l.set k x).map L.val).getD k' 0 = (l.map L.val).getD k' 0 := by
      intro l k k' x hne; rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_map,
        List.getElem?_set_ne (Ne.symm hne)]
    split
    · rename_i hbt
      have hT : Tf i.val = true := by rw [← hbv]; exact hbt
      have hn0 : (nx'.val[i.val]).val = N0 i.val := by
        have := congrArg (·[i.val]?) j1
        simp only [List.getElem?_map, List.getElem?_eq_getElem (show i.val < nx'.val.length by omega),
          List.getElem?_range hi, Option.map_some, Option.some.injEq] at this
        rw [this]; simp
      have hNi := hN i.val hi hT
      step as ⟨i6, hi6⟩
      step as ⟨t1, ht1'⟩
      step as ⟨old1, back1, hold1, hback1⟩
      · rw [hback]; simp [j3]; exact hi
      step as ⟨i7, back2, hi7, hback2⟩
      step as ⟨i8, hi8⟩
      refine ⟨_, rfl, ?_, ?_, ?_, ?_⟩
      · rw [hback2, alloc.vec.Vec.set_val_eq, List.map_set, j1, range_map_set_val]
        congr 1; funext k
        by_cases hk : k = i.val
        · subst hk; rw [if_pos rfl, hi8, hi7, hn0]; simp [hT]
        · rw [if_neg hk]
          have e : (k < i.val + 1) ↔ (k < i.val) := by omega
          simp only [e]
      · intro y hy
        rw [hback1, hback, alloc.vec.Vec.set_val_eq, alloc.vec.Vec.set_val_eq] at hy
        rcases List.mem_or_eq_of_mem_set hy with hy | hy
        · rcases List.mem_or_eq_of_mem_set hy with hy | hy
          · exact j2 y hy
          · rw [hy]; exact ht1
        · rw [hy, ht1']; exact hg _ (List.getElem_mem _)
      · rw [hback1, hback]; simp [j3]
      · intro k hk hk'
        rw [hback1, hback, alloc.vec.Vec.set_val_eq, alloc.vec.Vec.set_val_eq]
        by_cases hki : k = i.val
        · subst hki
          rw [hgetD _ _ _ (by simp [j3]; exact hk), if_pos hT]
          rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hNi, ht1']
          simp [hi6, hn0]
        · rw [hgetD' _ _ _ _ hki, hgetD' _ _ _ _ hki]
          exact j4 k hk (by omega)
    · rename_i hbt
      have hT : Tf i.val = false := by rw [← hbv]; simpa using hbt
      refine ⟨_, rfl, ?_, ?_, ?_, ?_⟩
      · rw [j1]; congr 1; funext k
        by_cases hk : k = i.val
        · subst hk; simp [hT]
        · have e : (k < i.val + 1) ↔ (k < i.val) := by omega
          simp only [e]
      · intro y hy
        rw [hback, alloc.vec.Vec.set_val_eq] at hy
        rcases List.mem_or_eq_of_mem_set hy with hy | hy
        · exact j2 y hy
        · rw [hy]; exact ht1
      · rw [hback]; simp [j3]
      · intro k hk hk'
        rw [hback, alloc.vec.Vec.set_val_eq]
        by_cases hki : k = i.val
        · subst hki
          rw [hgetD _ _ _ (by rw [j3]; exact hk), if_neg (by simp [hT]), ht2]
        · rw [hgetD' _ _ _ _ hki]
          exact j4 k hk (by omega)
  · rintro it it' ⟨nx', cl⟩ en ⟨j1, j2, j3, j4⟩
    simp only [packed.sums.Layout.sums_loop1_loop0.body, en, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ?_, j2, ?_⟩
    · rw [j1]; apply List.map_congr_left; intro k hk; rw [List.mem_range] at hk; simp [hk, hTf]
    · apply List.ext_getElem
      · simp [j3]
      · intro k h1 h2
        have hk : k < d.val := by simpa using h2
        have := j4 k hk hk
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1] at this
        simp only [Option.getD_some] at this
        rw [this]; simp only [List.getElem_map, List.getElem_range]; rfl

theorem coordinator_dot_spec (L : Laws I m) (weights : alloc.vec.Vec (alloc.vec.Vec F)) (hwg : ∀ w ∈ weights.val, Goods L w.val)
    (col : alloc.vec.Vec F) (hcg : Goods L col.val) (hcl : col.val.length < 2 ^ 32) (cnt : Usize)
    (hcnt : cnt.val ≤ weights.val.length) (out : alloc.vec.Vec F) (hog : Goods L out.val) (hol : out.val.length + cnt.val < 2 ^ 32) :
    packed.sums.Layout.sums_loop1_loop1 I { start := 0#usize, «end» := cnt } out weights col ⦃ res =>
      Goods L res.val ∧ res.val.map L.val = out.val.map L.val ++ (List.range cnt.val).map (fun r =>
        weighL ((weights.val.map fun w => w.val.map L.val).getD r []) (col.val.map L.val)) ⦄ := by
  unfold packed.sums.Layout.sums_loop1_loop1
  refine span_loop _ (fun p (o : alloc.vec.Vec F) => Goods L o.val ∧ o.val.length = out.val.length + p ∧
    o.val.map L.val = out.val.map L.val ++ (List.range p).map (fun r =>
      weighL ((weights.val.map fun w => w.val.map L.val).getD r []) (col.val.map L.val))) _ _ _ _ (by simp)
    ⟨hog, by simp, by simp⟩ ?_ ?_
  · intro r it it' o hr en ⟨j1, j2, j3⟩
    simp only [packed.sums.Layout.sums_loop1_loop1.body, en, bind_tc_ok]
    have hrl : r.val < weights.val.length := by omega
    step as ⟨v, hv⟩
    have hvg : Goods L v.val := hwg v (by rw [hv]; exact List.getElem_mem _)
    step with L.dot (alloc.vec.Vec.deref v) (alloc.vec.Vec.deref col) (by rw [Check.deref_val]; exact hvg)
      (by rw [Check.deref_val]; exact hcg) (by rw [Check.deref_val, Check.deref_val]; omega) as ⟨x, hx1, hx2⟩
    have := pkUsizeBig
    step as ⟨o', ho'⟩
    refine ⟨_, rfl, ?_, by rw [ho']; simp [j2]; omega, ?_⟩
    · intro y hy; rw [ho', List.mem_append] at hy
      rcases hy with hy | hy
      · exact j1 y hy
      · simp at hy; exact hy ▸ hx1
    · rw [ho', List.map_append, j3, List.range_succ, List.map_append, List.append_assoc]
      simp only [List.map_cons, List.map_nil, hx2, Check.deref_val, dotOf_eq_weighL]
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hrl, hv]; rfl
  · intro it it' o en ⟨j1, j2, j3⟩
    simp only [packed.sums.Layout.sums_loop1_loop1.body, en, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, j1, j3⟩
end Refine.MoulinMajorityFull.Packed
