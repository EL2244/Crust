import Refine.MoulinUnaided.Proof.Program.Defs
import Refine.MoulinUnaided.Proof.Program.Ranges
/-! # src/layout.rs -/
noncomputable section
namespace Refine.MoulinUnaided.Prog
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common _root_.Moulin Rust moulin_unaided moulin_mpc Finset
variable [X : Ext] {L : layout.Layout} {cts : ℕ} {pairs : List (ℕ × ℕ)} {shown : List ℕ}

section
omit X
theorem slots_val : layout.SLOTS.val = 16384 := by unfold layout.SLOTS ring.N; rfl
theorem nats_at {l : List Usize} {n : ℕ} {f : ℕ → ℕ} (h : nats l = (List.range n).map f) :
    l.length = n ∧ ∀ i (hi : i < l.length), l[i].val = f i := by
  have len : l.length = n := by simpa [nats] using congrArg List.length h
  refine ⟨len, fun i hi => ?_⟩
  have := congrArg (·[i]?) h
  simpa [nats, hi, len ▸ hi] using this
theorem LayoutIs.apart (h : LayoutIs L cts pairs shown) : Apart L.shown.val :=
  apart_of (fun r hr => (h.nonempty r hr).1) (by rw [places, h.ranges]; exact h.rising)
theorem LayoutIs.pairs_len (h : LayoutIs L cts pairs shown) : L.pairs.val.length = pairs.length := by
  simpa using congrArg List.length h.pairs_eq
theorem LayoutIs.sum_le (h : LayoutIs L cts pairs shown) (k : ℕ) :
    ((L.shown.val.take k).map fun x => x.end.val - x.start.val).sum ≤ 16384 * 728 := by
  have := (h.apart.sublist (List.take_sublist k _)).sum_le (a := 16384 * cts) (b := 16384 * (cts + pairs.length)) (by omega)
    fun r hr => (h.nonempty r (List.mem_of_mem_take hr)).2.2
  have small := h.small
  exact Nat.le_of_add_le_add_left (a := 16384 * cts) (this.trans (by omega))
theorem LayoutIs.count_le (h : LayoutIs L cts pairs shown) : L.shown.val.length ≤ 16384 * 728 := by
  have := h.sum_le L.shown.val.length
  rw [List.take_length, ← length_places] at this
  exact h.apart.length_le.trans this
theorem LayoutIs.first_at (h : LayoutIs L cts pairs shown) {p : Usize} (hp : p.val ≤ pairs.length) :
    L.first.index_usize p ⦃ x => x.val = L.shown.val.countP fun r => r.start.val < 16384 * (cts + p.val) ⦄ :=
  spec_mono (alloc.vec.Vec.index_usize_spec _ _ (by have := (nats_at h.first).1; simp only [alloc.vec.Vec.length]; omega))
    fun x hx => by rw [hx]; exact (nats_at h.first).2 _ _
theorem LayoutIs.before_at (h : LayoutIs L cts pairs shown) {k : Usize} (hk : k.val ≤ L.shown.val.length) :
    L.before.index_usize k ⦃ x => x.val = ((L.shown.val.take k.val).map fun x => x.end.val - x.start.val).sum ⦄ :=
  spec_mono (alloc.vec.Vec.index_usize_spec _ _ (by have := (nats_at h.before).1; simp only [alloc.vec.Vec.length]; omega))
    fun x hx => by rw [hx]; exact (nats_at h.before).2 _ _

end

/-- The opened places that runs of slots give, each run with the number of its pair. -/
def placesOf (cts : ℕ) (runs : List (Usize × core.ops.range.Range Usize)) : List ℕ :=
  runs.flatMap fun x => List.range' (16384 * (cts + x.1.val) + x.2.start.val) (x.2.end.val - x.2.start.val)
omit X in
theorem fill_to_spec {v : alloc.vec.Vec Usize} {len x : Usize} :
    layout.fill_to v len x ⦃ r => r.val = v.val ++ List.replicate (len.val - v.val.length) x ⦄ := by
  unfold layout.fill_to layout.fill_to_loop
  refine loop.spec_decr_nat (fun w : alloc.vec.Vec Usize => len.val - w.val.length) (fun w => ∃ k, k ≤ len.val - v.val.length ∧
    w.val = v.val ++ List.replicate k x) _ _ _ ?_ ⟨0, by omega, by simp⟩
  rintro w ⟨k, hk, hw⟩
  have l : w.val.length = v.val.length + k := by simp [hw]
  simp only [layout.fill_to_loop.body]
  split
  · rename_i c
    replace c : w.val.length < len.val := by scalar_tac
    refine spec_bind (alloc.vec.Vec.push_spec _ _ (by scalar_tac)) fun w' e => (spec_ok _).2 ⟨⟨k + 1, by omega, ?_⟩, ?_⟩
    · rw [e, hw, List.replicate_succ', List.append_assoc]
    · simp only [e, List.length_append, List.length_singleton]; omega
  · rename_i c
    replace c : len.val ≤ w.val.length := by scalar_tac
    refine (spec_ok _).2 ?_
    show w.val = _
    rw [hw, show k = len.val - v.val.length by omega]
omit X in
theorem cell_inj {a b a' b' : ℕ} (hb : b < cts) (hb' : b' < cts) (e : cts * a + b = cts * a' + b') : a = a' ∧ b = b' := by
  have m := congrArg (· % cts) e
  simp only [Nat.mul_add_mod, Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt hb'] at m
  exact ⟨Nat.eq_of_mul_eq_mul_left (by omega : 0 < cts) (by omega), m⟩
omit X in
theorem order_pairs_spec {c : Usize} {ps : Slice (Array Usize 2#usize)} (hc : c.val = cts) (small : cts ≤ 656 ∧ pairs.length ≤ 728)
    (hp : ps.val.map (fun a => (a.val[0]!.val, a.val[1]!.val)) = pairs) (nodup : pairs.Nodup)
    (inside : ∀ x ∈ pairs, x.1 ≤ x.2 ∧ x.2 < cts) :
    layout.order_pairs c ps ⦃ r => r.1.val.map (fun a => (a.val[0]!.val, a.val[1]!.val)) = pairs ∧
      r.2.val.length = cts * cts ∧
      ∀ p a b, pairs[p]? = some (a, b) → r.2.val[cts * a + b]!.val = p ∧ r.2.val[cts * b + a]!.val = p ⦄ := by
  have big := usize_big
  have m2 : cts * cts ≤ 656 * 656 := Nat.mul_le_mul small.1 small.1
  have len : ps.val.length = pairs.length := by simpa using congrArg List.length hp
  have cell {a b : ℕ} (ha : a < cts) (hb : b < cts) : cts * a + b < cts * cts := by
    have := Nat.mul_le_mul_left cts (show a + 1 ≤ cts from ha); rw [Nat.mul_succ] at this; omega
  unfold layout.order_pairs layout.order_pairs_loop
  refine spec_bind (Usize.mul_spec (by rw [hc]; omega)) fun n hn => ?_
  refine spec_bind (alloc.vec.from_elem_spec _ _ _ rfl) fun ix hix => ?_
  refine range_loop _ pairs.length (fun k (s : alloc.vec.Vec (Array Usize 2#usize) × alloc.vec.Vec Usize) =>
    s.1.val.map (fun a => (a.val[0]!.val, a.val[1]!.val)) = pairs.take k ∧ s.2.val.length = cts * cts ∧
    (∀ p a b, p < k → pairs[p]? = some (a, b) → s.2.val[cts * a + b]!.val = p ∧ s.2.val[cts * b + a]!.val = p) ∧
    ∀ a b, a ≤ b → b < cts → (a, b) ∉ pairs.take k → s.2.val[cts * a + b]! = layout.NO_PAIR) _ _ _
    (by simp [len]) (by simp) ⟨by simp, by simp [hix.1, hn, hc], fun _ _ _ h => absurd h (by simp), fun a b h1 h2 _ => ?_⟩ ?_ ?_
  · rintro p it it' ⟨o, ix⟩ hi e ⟨h1, h2, h3, h4⟩
    dsimp only at h1 h2 h3 h4
    have hi' : p.val < ps.val.length := by omega
    have two := ps.val[p.val].property
    have ep : pairs[p.val] = (ps.val[p.val].val[0].val, ps.val[p.val].val[1].val) := by
      subst hp; simp [getElem!_pos]
    simp only [layout.order_pairs_loop.body, e, bind_tc_ok, alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_mut_slice_index]
    refine spec_bind (Slice.index_usize_spec _ _ hi') fun x hx => ?_
    refine spec_bind (Array.index_usize_spec _ _ (by simp)) fun a ha => ?_
    refine spec_bind (Slice.index_usize_spec _ _ hi') fun x' hx' => ?_
    refine spec_bind (Array.index_usize_spec _ _ (by simp)) fun b hb => ?_
    subst hx hx'
    replace ep : pairs[p.val] = (a.val, b.val) := by rw [ep, ha, hb]; rfl
    obtain ⟨ab, bc⟩ : a.val ≤ b.val ∧ b.val < cts := by simpa [ep] using inside _ (List.getElem_mem hi)
    have c1 := cell (ab.trans_lt bc) bc; have c2 := cell bc (ab.trans_lt bc)
    have fresh : (a.val, b.val) ∉ pairs.take p.val := fun m => by
      obtain ⟨j, hj, ej⟩ := List.getElem_of_mem m
      rw [List.getElem_take, ← ep] at ej
      have := (List.Nodup.getElem_inj_iff nodup).1 ej
      simp at hj; omega
    simp only [massert, show a < c by scalar_tac, show b < c by scalar_tac, if_true, bind_tc_ok]
    refine spec_bind (Usize.mul_spec (by rw [hc]; omega)) fun i e1 => ?_
    refine spec_bind (Usize.add_spec (by rw [e1, hc]; omega)) fun i1 e2 => ?_
    rw [e1, hc] at e2
    refine spec_bind (alloc.vec.Vec.index_usize_spec _ _ (show i1.val < ix.val.length by omega)) fun y hy => ?_
    have ey : y = layout.NO_PAIR := by rw [hy, ← h4 _ _ ab bc fresh, ← e2, getElem!_pos]
    simp only [ey, if_true, bind_tc_ok]
    refine spec_bind (Usize.mul_spec (by rw [hc]; omega)) fun i3 e3 => ?_
    refine spec_bind (Usize.add_spec (by rw [e3, hc]; omega)) fun i4 e4 => ?_
    rw [e3, hc] at e4
    refine spec_bind (alloc.vec.Vec.index_mut_usize_spec _ _ (show i4.val < ix.val.length by omega)) ?_
    rintro ⟨_, _⟩ ⟨-, rfl⟩
    refine spec_bind (Usize.mul_spec (by rw [hc]; omega)) fun i5 e5 => ?_
    refine spec_bind (Usize.add_spec (by rw [e5, hc]; omega)) fun i6 e6 => ?_
    rw [e5, hc] at e6
    refine spec_bind (alloc.vec.Vec.index_mut_usize_spec _ _ (by simp; omega)) ?_
    rintro ⟨_, _⟩ ⟨-, rfl⟩
    have ol : o.val.length ≤ 728 := by have := congrArg List.length h1; simp at this; omega
    simp only [show a ≤ b by scalar_tac, if_true]
    refine spec_bind (alloc.vec.Vec.push_spec _ _ (by omega)) fun o' ho => (spec_ok _).2 ⟨_, rfl, ?_⟩
    have get (t : ℕ) : ((ix.set i4 p).set i6 p).val[t]! =
        if t = cts * a.val + b.val ∨ t = cts * b.val + a.val then p else ix.val[t]! := by
      simp only [alloc.vec.Vec.set_val_eq, e4, e6, List.getElem!_eq_getElem?_getD, List.getElem?_set, List.length_set]
      split_ifs <;> first | rfl | omega
    rw [List.take_succ_eq_append_getElem hi, ep]
    refine ⟨by rw [ho, List.map_append, h1]; rfl, by simp [h2], fun q a' b' hq eq => ?_, fun a' b' h5 h6 h7 => ?_⟩
    · dsimp only
      rcases Nat.lt_succ_iff_lt_or_eq.1 hq with lt | rfl
      · obtain ⟨d1, d2⟩ : a' ≤ b' ∧ b' < cts := inside _ (List.mem_of_getElem? eq)
        have m : (a', b') ∈ pairs.take p.val := List.mem_of_getElem? (i := q) (by rw [List.getElem?_take_of_lt lt, eq])
        have ne : ¬ (a' = a.val ∧ b' = b.val) := fun ⟨x, y⟩ => fresh (x ▸ y ▸ m)
        rw [get, get, if_neg, if_neg]
        · exact h3 q a' b' lt eq
        · rintro (d | d)
          · have := cell_inj (by omega) bc d; omega
          · have := cell_inj (by omega) (by omega) d; omega
        · rintro (d | d)
          · have := cell_inj d2 bc d; omega
          · have := cell_inj d2 (by omega) d; omega
      · rw [List.getElem?_eq_getElem hi, ep, Option.some.injEq, Prod.mk.injEq] at eq
        rw [← eq.1, ← eq.2, get, get, if_pos (.inl rfl), if_pos (.inr rfl)]; exact ⟨rfl, rfl⟩
    · simp only [List.mem_append, List.mem_singleton, Prod.mk.injEq, not_or] at h7
      dsimp only
      rw [get, if_neg, h4 _ _ h5 h6 h7.1]
      rintro (d | d)
      · exact h7.2 (cell_inj h6 bc d)
      · have := cell_inj h6 (by omega) d; omega
  · rintro it ⟨o, ix⟩ e ⟨h1, h2, h3, -⟩
    simp only [layout.order_pairs_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa using h1, h2, fun p a b eq => h3 p a b (List.getElem?_eq_some_iff.1 eq).1 eq⟩
  · have := cell (h1.trans_lt h2) h2
    simp only [hix.1]; rw [getElem!_pos _ _ (by simp [hn, hc, this])]; simp
theorem layout_new {c tosses attempts : Usize} {ps : Slice (Array Usize 2#usize)} {runs : Slice (Usize × core.ops.range.Range Usize)}
    (hc : c.val = cts) (small : cts ≤ 656 ∧ pairs.length ≤ 728)
    (hp : ps.val.map (fun a => (a.val[0]!.val, a.val[1]!.val)) = pairs) (nodup : pairs.Nodup)
    (inside : ∀ x ∈ pairs, x.1 ≤ x.2 ∧ x.2 < cts)
    (hr : ∀ x ∈ runs.val, (∃ j, pairs[x.1.val]? = some (j, j)) ∧ x.2.start.val < x.2.end.val ∧ x.2.end.val ≤ 16384)
    (rising : (placesOf cts runs.val).Pairwise (· < ·)) :
    layout.Layout.new c ps runs tosses attempts ⦃ L => LayoutIs L cts pairs (placesOf cts runs.val) ∧
      L.tosses = tosses ∧ L.attempts = attempts ⦄ := by
  have big := usize_big
  have len : ps.val.length = pairs.length := by simpa using congrArg List.length hp
  let ends (x : Usize × Span) : ℕ × ℕ := (16384 * (cts + x.1.val) + x.2.start.val, 16384 * (cts + x.1.val) + x.2.end.val)
  have sep {i j : ℕ} (hij : i < j) (hj : j < runs.val.length) : (ends (runs.val[i]'(by omega))).2 ≤ (ends runs.val[j]).1 := by
    have a := hr _ (List.getElem_mem (show i < runs.val.length by omega)); have b := hr _ (List.getElem_mem hj)
    have := List.pairwise_iff_getElem.1 (List.pairwise_flatMap.1 rising).2 i j (by omega) hj hij
      ((ends (runs.val[i]'(by omega))).2 - 1) (by simp only [List.mem_range'_1, ends]; omega)
      (ends runs.val[j]).1 (by simp only [List.mem_range'_1, ends]; omega)
    simp only [ends] at this ⊢; omega
  have lt (x) (hx : x ∈ runs.val) : x.1.val < pairs.length := by
    obtain ⟨j, e⟩ := (hr x hx).1; exact (List.getElem?_eq_some_iff.1 e).1
  have cnt {r q : ℕ} (hr' : r ≤ runs.val.length) (h1 : ∀ j (hj : j < runs.val.length), j < r → runs.val[j].1.val < q)
      (h2 : ∀ j (hj : j < runs.val.length), r ≤ j → q ≤ runs.val[j].1.val) :
      runs.val.countP (fun x => (ends x).1 < 16384 * (cts + q)) = r := by
    rw [← List.take_append_drop r runs.val, List.countP_append, List.countP_eq_length.2, List.countP_eq_zero.2]
    · simp [hr']
    · intro x hx
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
      have := h2 (r + j) (by simp at hj; omega) (by omega)
      simp only [List.getElem_drop, ends, decide_eq_true_eq]; omega
    · intro x hx
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
      simp only [List.length_take] at hj
      have := h1 j (by omega) (by omega); have := hr _ (List.getElem_mem (show j < runs.val.length by omega))
      simp only [List.getElem_take, ends, decide_eq_true_eq]; omega
  have filled {v w : alloc.vec.Vec Usize} {n : ℕ} {x : Usize} (e : w.val = v.val ++ List.replicate (n - v.val.length) x)
      (old : ∀ q (hq : q < v.val.length), v.val[q].val = runs.val.countP fun x => (ends x).1 < 16384 * (cts + q))
      (new : ∀ q, v.val.length ≤ q → q < n → runs.val.countP (fun x => (ends x).1 < 16384 * (cts + q)) = x.val) :
      ∀ q (hq : q < w.val.length), w.val[q].val = runs.val.countP fun x => (ends x).1 < 16384 * (cts + q) := by
    intro q hq
    simp only [e, List.length_append, List.length_replicate] at hq
    simp only [e, List.getElem_append]
    split
    · exact old _ _
    · rw [new q (by omega) (by omega), List.getElem_replicate]
  unfold layout.Layout.new layout.Layout.new_loop
  refine spec_bind (order_pairs_spec hc small hp nodup inside) ?_
  rintro ⟨o, ix⟩ ⟨o1, o2, o3⟩
  simp only [Std.lift, bind_tc_ok]
  refine spec_bind (Pₘ := fun r => r.1.val.map (fun r => (r.start.val, r.end.val)) = runs.val.map ends ∧
    nats r.2.1.val = (List.range (r.1.val.length + 1)).map (fun k => ((r.1.val.take k).map fun x => x.end.val - x.start.val).sum) ∧
    r.2.2.val.length = pairs.length + 1 ∧
    ∀ q (hq : q < r.2.2.val.length), r.2.2.val[q].val = runs.val.countP fun x => (ends x).1 < 16384 * (cts + q)) ?_ ?_
  · refine range_loop _ runs.val.length (fun k (s : alloc.vec.Vec Span × alloc.vec.Vec Usize × alloc.vec.Vec Usize × Usize) =>
      s.1.val.map (fun r => (r.start.val, r.end.val)) = (runs.val.take k).map ends ∧
      nats s.2.1.val = (List.range (s.1.val.length + 1)).map (fun k => ((s.1.val.take k).map fun x => x.end.val - x.start.val).sum) ∧
      (s.1.val.map fun x => x.end.val - x.start.val).sum ≤ s.2.2.2.val ∧ k ≤ s.2.2.2.val ∧
      s.2.2.1.val.length ≤ pairs.length ∧
      (∀ q (hq : q < s.2.2.1.val.length), s.2.2.1.val[q].val = runs.val.countP fun x => (ends x).1 < 16384 * (cts + q)) ∧
      (∀ j (hj : j < runs.val.length), j < k → runs.val[j].1.val < s.2.2.1.val.length) ∧
      ∀ j (hj : j < runs.val.length), k ≤ j → s.2.2.2.val ≤ (ends runs.val[j]).1) _ _ _ (by simp) (by simp)
      ⟨by simp, by show nats [0#usize] = _; simp [nats], by simp, by simp, by simp, by simp, by simp, by simp⟩ ?_ ?_
    · rintro r it it' ⟨sh, bf, fi, last⟩ hi e ⟨h1, h2, h3, h3', h4, h5, h6, h7⟩
      dsimp only at h1 h2 h3 h3' h4 h5 h6 h7
      have shl : sh.val.length = r.val := by have := congrArg List.length h1; simp at this; omega
      obtain ⟨⟨j, sq⟩, ne, le⟩ := hr _ (List.getElem_mem hi)
      have pl := lt _ (List.getElem_mem hi)
      have h7' := h7 _ hi le_rfl
      have sep' : ∀ j (hj : j < runs.val.length), r.val < j → (ends (runs.val[r.val]'hi)).2 ≤ (ends runs.val[j]).1 :=
        fun j hj d => sep d hj
      have next := List.take_succ_eq_append_getElem hi
      simp only [layout.Layout.new_loop.body, e, bind_tc_ok, alloc.vec.Vec.index_slice_index]
      refine spec_bind (Slice.index_usize_spec _ _ hi) ?_
      rintro ⟨p, s⟩ ex
      refine spec_bind (Slice.index_usize_spec _ _ hi) fun x1 ex1 => ?_
      rw [ex1, ← ex]
      refine spec_bind (Slice.index_usize_spec _ _ hi) fun x2 ex2 => ?_
      rw [ex2, ← ex]
      rw [← ex] at sq ne le pl h7' sep' next
      simp only [ends] at sq ne le pl h7' sep' ⊢
      refine spec_bind (Usize.add_spec (by omega)) fun i e1 => ?_
      refine spec_bind (Usize.mul_spec (by rw [slots_val]; omega)) fun base e2 => ?_
      rw [slots_val, e1, hc] at e2
      have pl' : p.val < ps.val.length := by omega
      have two := ps.val[p.val].property
      have same : ps.val[p.val].val[0] = ps.val[p.val].val[1] := by
        subst hp
        simp only [List.getElem?_map, List.getElem?_eq_getElem pl', Option.map_some, Option.some.injEq, Prod.mk.injEq] at sq
        rw [getElem!_pos _ _ (by simp [two]), getElem!_pos _ _ (by simp [two])] at sq
        exact UScalar.eq_of_val_eq (sq.1.trans sq.2.symm)
      refine spec_bind (Slice.index_usize_spec _ _ pl') fun a ha => ?_
      refine spec_bind (Array.index_usize_spec _ _ (by simp)) fun a0 ha0 => ?_
      refine spec_bind (Slice.index_usize_spec _ _ pl') fun a' ha' => ?_
      refine spec_bind (Array.index_usize_spec _ _ (by simp)) fun a1 ha1 => ?_
      subst ha ha'
      have sl := slots_val
      simp only [massert, show a0 = a1 from ha0.trans (same.trans ha1.symm), show s.start < s.end by scalar_tac,
        show s.end ≤ layout.SLOTS by scalar_tac, if_true, bind_tc_ok]
      refine spec_bind (Usize.add_spec (by omega)) fun i3 e3 => ?_
      simp only [show last ≤ i3 by scalar_tac, if_true, bind_tc_ok]
      refine spec_bind (Usize.add_spec (by simp; omega)) fun i4 e4 => ?_
      replace e4 : i4.val = p.val + 1 := by simpa using e4
      refine spec_bind fill_to_spec fun fi' hf => ?_
      refine spec_bind (Usize.add_spec (by omega)) fun i5 e5 => ?_
      refine spec_bind (Usize.add_spec (by omega)) fun i6 e6 => ?_
      refine spec_bind (alloc.vec.Vec.push_spec _ _ (by omega)) fun sh' hs => ?_
      obtain ⟨b1, b2⟩ := nats_at h2
      refine spec_bind (alloc.vec.Vec.index_usize_spec _ _ (show r.val < bf.val.length by omega)) fun i7 e7 => ?_
      replace e7 : i7.val = (sh.val.map fun x => x.end.val - x.start.val).sum := by rw [e7, b2, ← shl, List.take_length]
      refine spec_bind (Usize.add_spec (by omega)) fun i8 e8 => ?_
      refine spec_bind (Usize.sub_spec (by omega)) fun i9 e9 => ?_
      refine spec_bind (alloc.vec.Vec.push_spec _ _ (by omega)) fun bf' hb => ?_
      refine spec_bind (Usize.add_spec (by omega)) fun last' e10 => (spec_ok _).2 ⟨_, rfl, ?_⟩
      have fl : fi'.val.length = max fi.val.length (p.val + 1) := by simp [hf]; omega
      have total : (sh'.val.map fun x => x.end.val - x.start.val).sum = i9.val := by
        rw [hs, List.map_append, List.sum_append, ← e7]; simp; omega
      have i7l := e7.trans_le h3
      refine ⟨?_, ?_, total.trans_le (by dsimp only; omega), by dsimp only; omega, by dsimp only; omega, filled hf h5 fun q q1 q2 => ?_,
        fun j hj d => ?_, fun j hj d => ?_⟩
      · rw [hs, next, List.map_append, List.map_append, h1]; simp [e5, e6, e2, ends]
      · have hl : sh'.val.length = sh.val.length + 1 := by simp [hs]
        dsimp only
        rw [hb, hl, List.range_succ, List.map_append, ← hl, List.map_singleton, List.take_length, total, nats, List.map_append]
        refine congrArg₂ _ (h2.trans (hl ▸ List.map_congr_left fun k hk => ?_)) rfl
        rw [hs, List.take_append_of_le_length (by simp at hk; omega)]
      · refine cnt hi.le (fun j hj d => (h6 j hj d).trans_le q1) fun j hj d => ?_
        rcases Nat.eq_or_lt_of_le d with rfl | d
        · rw [← ex]; dsimp only; omega
        · have := sep' j hj d; have := hr _ (List.getElem_mem hj); omega
      · dsimp only
        rcases Nat.lt_succ_iff_lt_or_eq.1 d with d | rfl
        · have := h6 j hj d; omega
        · rw [← ex]; dsimp only; omega
      · have := sep' j hj d; dsimp only; omega
    · rintro it ⟨sh, bf, fi, last⟩ e ⟨h1, h2, -, -, h4, h5, h6, -⟩
      dsimp only at h1 h2 h4 h5 h6
      simp only [layout.Layout.new_loop.body, e, bind_tc_ok]
      refine spec_bind (Usize.add_spec (by simp; omega)) fun i1 e1 => ?_
      replace e1 : i1.val = pairs.length + 1 := by simpa [len] using e1
      refine spec_bind fill_to_spec fun fi' hf => (spec_ok _).2 ⟨_, rfl, by simpa using h1, h2, by simp [hf]; omega, ?_⟩
      exact filled hf h5 fun q q1 _ => cnt (by simp) (fun j hj _ => (h6 j hj hj).trans_le q1) fun j hj d => by simp at d; omega
  · rintro ⟨sh, bf, fi⟩ ⟨h1, h2, h3, h4⟩
    dsimp only at h1 h2 h3 h4
    refine (spec_ok _).2 ⟨⟨hc, small, o1, inside, o2, o3, ?_, rising, fun r m => ?_, h2, ?_⟩, rfl, rfl⟩
    · have := congrArg (List.flatMap fun y : ℕ × ℕ => List.range' y.1 (y.2 - y.1)) h1
      simp only [List.flatMap_map, ends, Nat.add_sub_add_left] at this
      exact this
    · obtain ⟨x, hx, e⟩ := List.mem_map.1 (h1 ▸ List.mem_map_of_mem (f := fun r : Span => (r.start.val, r.end.val)) m)
      have := hr x hx; have := lt x hx
      simp only [ends, Prod.mk.injEq] at e; omega
    · refine List.ext_getElem (by simp [nats, h3]) fun q q1 q2 => ?_
      have := congrArg (List.countP fun y : ℕ × ℕ => y.1 < 16384 * (cts + q)) h1
      simp only [List.countP_map] at this
      simp only [nats, List.getElem_map, List.getElem_range, h4]
      exact this.symm
theorem layout_clone : layout.Layout.Insts.CoreCloneClone.clone L = ok L := by
  have vc {T : Type} (i : core.clone.Clone T) (h : ∀ x, i.clone x = ok x) (v : alloc.vec.Vec T) :
      alloc.vec.CloneVec.clone i v = ok v := by
    obtain ⟨s, hs, e⟩ := spec_imp_exists (Slice.clone_spec (s := v.slice) fun x _ => h x)
    simp [alloc.vec.CloneVec.clone, hs, ← e]
  have a (x : Array Usize 2#usize) : (core.clone.CloneArray 2#usize core.clone.CloneUsize).clone x = ok x := by
    obtain ⟨s, hs, e⟩ := spec_imp_exists (core.array.CloneArray.clone_spec core.clone.CloneUsize x fun _ _ => rfl)
    exact e ▸ hs
  unfold layout.Layout.Insts.CoreCloneClone.clone
  rw [vc _ a, vc core.clone.CloneUsize fun _ => rfl, vc core.clone.CloneUsize fun _ => rfl,
    vc core.clone.CloneUsize fun _ => rfl, vc (core.ops.range.Range.Insts.CoreCloneClone core.clone.CloneUsize) fun _ => by
      simp [core.ops.range.Range.Insts.CoreCloneClone.clone, liftFun1]]
  simp [Std.lift]
theorem fresh_spec (h : L.ciphertexts.val ≤ 656) :
    L.fresh ⦃ r => r.start.val = 0 ∧ r.end.val = 16384 * L.ciphertexts.val ⦄ := by
  have := slots_val; have := usize_big
  unfold layout.Layout.fresh
  refine spec_bind (Usize.mul_spec (by rw [slots_val]; omega)) fun i hi => (spec_ok _).2 ⟨rfl, by rw [hi, slots_val]⟩
theorem products_spec (h : L.ciphertexts.val ≤ 656 ∧ L.pairs.val.length ≤ 728) :
    L.products ⦃ r => r.start.val = 16384 * L.ciphertexts.val ∧
      r.end.val = 16384 * (L.ciphertexts.val + L.pairs.val.length) ⦄ := by
  have := usize_big
  unfold layout.Layout.products
  refine spec_bind (Usize.mul_spec (by rw [slots_val]; omega)) fun i hi => ?_
  refine spec_bind (Usize.add_spec (by simp; omega)) fun j hj => ?_
  simp only [vec_len_val] at hj
  refine spec_bind (Usize.mul_spec (by rw [slots_val]; omega)) fun k hk => (spec_ok _).2 ⟨by rw [hi, slots_val], ?_⟩
  rw [hk, hj, slots_val]
theorem product_spec (h : LayoutIs L cts pairs shown) {a b : Usize} {p : ℕ} (hj : Joins pairs p a.val b.val) :
    L.product a b ⦃ r => r.val = 16384 * (cts + p) + a.val % 16384 ⦄ := by
  have big := usize_big
  have ⟨hlt, ha, hb, hi⟩ : p < pairs.length ∧ a.val / 16384 < cts ∧ b.val / 16384 < cts ∧
      L.index.val[cts * (a.val / 16384) + b.val / 16384]!.val = p := by
    rcases hj.2 with e | e
    · have := h.inside _ (List.mem_of_getElem? e)
      exact ⟨(List.getElem?_eq_some_iff.1 e).1, by omega, this.2, (h.index _ _ _ e).1⟩
    · have := h.inside _ (List.mem_of_getElem? e)
      exact ⟨(List.getElem?_eq_some_iff.1 e).1, this.2, by omega, (h.index _ _ _ e).2⟩
  have small := h.small; have c := h.cts_eq
  have m : cts * (a.val / 16384) + cts ≤ cts * cts := Nat.mul_le_mul_left cts ha
  have m2 : cts * cts ≤ 656 * 656 := Nat.mul_le_mul small.1 small.1
  obtain ⟨fr, ef, -, hf⟩ := spec_imp_exists (fresh_spec (L := L) (by omega))
  unfold layout.Layout.product
  simp only [alloc.vec.Vec.index_slice_index, ef, bind_tc_ok]
  rw [massert, if_pos (show a < fr.end by scalar_tac), bind_tc_ok, massert, if_pos (show b < fr.end by scalar_tac), bind_tc_ok]
  refine spec_bind (Usize.div_spec _ (by rw [slots_val]; omega)) fun i e1 => ?_
  rw [slots_val] at e1
  refine spec_bind (Usize.mul_spec (by rw [c, e1]; omega)) fun i1 e2 => ?_
  refine spec_bind (Usize.div_spec _ (by rw [slots_val]; omega)) fun i2 e3 => ?_
  rw [slots_val] at e3; rw [c, e1] at e2
  refine spec_bind (Usize.add_spec (by omega)) fun i3 e4 => ?_
  have lt : i3.val < L.index.val.length := by rw [h.index_len]; omega
  refine spec_bind (alloc.vec.Vec.index_usize_spec _ _ lt) fun q hq => ?_
  have eq : q.val = p := by rw [hq, ← hi, ← getElem!_pos L.index.val _ lt, e4, e2, e3]
  refine spec_bind (Usize.rem_spec _ (by rw [slots_val]; omega)) fun i4 e5 => ?_
  refine spec_bind (Usize.rem_spec _ (by rw [slots_val]; omega)) fun i5 e6 => ?_
  rw [slots_val] at e5 e6
  have ne : q ≠ layout.NO_PAIR := fun e => by
    have : q.val = Usize.max := by rw [e]; unfold layout.NO_PAIR; simp
    omega
  simp only [massert, show i4 = i5 from UScalar.eq_of_val_eq (by rw [e5, e6, hj.1]), bne_iff_ne, ne, ne_eq,
    not_false_eq_true, if_true, bind_tc_ok]
  refine spec_bind (Usize.add_spec (by omega)) fun i6 e7 => ?_
  refine spec_bind (Usize.mul_spec (by rw [slots_val]; omega)) fun i7 e8 => ?_
  refine spec_bind (Usize.rem_spec _ (by rw [slots_val]; omega)) fun i8 e9 => ?_
  rw [slots_val] at e8 e9
  exact spec_mono (Usize.add_spec (by omega)) fun r hr => by rw [hr, e8, e7, e9, c, eq]
theorem square_spec (h : LayoutIs L cts pairs shown) {a : Usize} {p : ℕ} (hj : Joins pairs p a.val a.val) :
    L.square a ⦃ r => r.val = 16384 * (cts + p) + a.val % 16384 ⦄ := by
  exact product_spec h hj
omit X in
/-- The binary search ends at the first range from low on that starts after the place. -/
theorem search_spec {v : alloc.vec.Vec Span} (h : Apart v.val) (hv : v.val.length ≤ 16384 * 728) {a low high : Usize}
    (hl : low.val ≤ high.val) (hh : high.val ≤ v.val.length) :
    layout.Layout.shown_index_loop v a low high ⦃ r => low.val ≤ r.val ∧ r.val ≤ high.val ∧
      (∀ i (hi : i < v.val.length), low.val ≤ i → i < r.val → v.val[i].start.val ≤ a.val) ∧
      ∀ i (hi : i < v.val.length), r.val ≤ i → i < high.val → a.val < v.val[i].start.val ⦄ := by
  have big := usize_big
  unfold layout.Layout.shown_index_loop
  refine loop.spec_decr_nat (fun x : Usize × Usize => x.2.val - x.1.val) (fun x => low.val ≤ x.1.val ∧ x.1.val ≤ x.2.val ∧
    x.2.val ≤ high.val ∧ (∀ i (hi : i < v.val.length), low.val ≤ i → i < x.1.val → v.val[i].start.val ≤ a.val) ∧
    ∀ i (hi : i < v.val.length), x.2.val ≤ i → i < high.val → a.val < v.val[i].start.val) _ _ _ ?_
    ⟨le_rfl, hl, le_rfl, fun _ _ a b => absurd b (not_lt.2 a), fun _ _ a b => absurd b (not_lt.2 a)⟩
  rintro ⟨l, u⟩ ⟨h1, h2, h3, h4, h5⟩
  dsimp only at h1 h2 h3 h4 h5
  simp only [layout.Layout.shown_index_loop.body, alloc.vec.Vec.index_slice_index]
  split
  · rename_i lt
    replace lt : l.val < u.val := by scalar_tac
    refine spec_bind (Usize.add_spec (by omega)) fun s hs => ?_
    refine spec_bind (Usize.div_spec _ (by simp)) fun m hm => ?_
    replace hm : m.val = (l.val + u.val) / 2 := by simpa [hs] using hm
    have hm' : m.val < v.val.length := by omega
    refine spec_bind (alloc.vec.Vec.index_usize_spec _ _ hm') fun r hr => ?_
    have ne := h.ne _ (List.getElem_mem hm')
    split
    · rename_i c
      replace c : v.val[m.val].start.val ≤ a.val := by rw [← hr]; scalar_tac
      refine spec_bind (Usize.add_spec (by simp; omega)) fun l' e => ?_
      replace e : l'.val = m.val + 1 := by simpa using e
      refine (spec_ok _).2 ⟨⟨by dsimp only; omega, by dsimp only; omega, h3, fun i hi a b => ?_, h5⟩, by dsimp only; omega⟩
      dsimp only at b
      rcases Nat.lt_or_ge i m.val with d | d
      · have := h.at d hm'; have := h.ne _ (List.getElem_mem hi); omega
      · obtain rfl : i = m.val := by omega
        exact c
    · rename_i c
      replace c : a.val < v.val[m.val].start.val := by rw [← hr]; scalar_tac
      refine (spec_ok _).2 ⟨⟨h1, by dsimp only; omega, by dsimp only; omega, h4, fun i hi a b => ?_⟩, by dsimp only; omega⟩
      dsimp only at a
      rcases Nat.lt_or_ge m.val i with d | d
      · have := h.at d hi; omega
      · obtain rfl : i = m.val := by omega
        exact c
  · rename_i lt
    replace lt : u.val ≤ l.val := by scalar_tac
    exact (spec_ok _).2 ⟨h1, by omega, h4, fun i hi a b => h5 i hi (by omega) b⟩
theorem shown_index_spec (h : LayoutIs L cts pairs shown) {a : Usize}
    (ha : 16384 * cts ≤ a.val ∧ a.val < 16384 * (cts + pairs.length)) :
    L.shown_index a ⦃ r => r.map (·.val) = shown.idxOf? a.val ⦄ := by
  have big := usize_big; have small := h.small; have c := h.cts_eq; have ap := h.apart
  unfold layout.Layout.shown_index
  simp only [alloc.vec.Vec.index_slice_index]
  refine spec_bind (Usize.div_spec _ (by rw [slots_val]; omega)) fun i e1 => ?_
  rw [slots_val] at e1
  refine spec_bind (Usize.sub_spec (by omega)) fun p e2 => ?_
  have hp : p.val = a.val / 16384 - cts := by omega
  refine spec_bind (h.first_at (by omega)) fun low hlow => ?_
  refine spec_bind (Usize.add_spec (by simp; omega)) fun q hq => ?_
  replace hq : q.val = p.val + 1 := by simpa using hq
  refine spec_bind (h.first_at (by omega)) fun high hhigh => ?_
  have hh : high.val ≤ L.shown.val.length := hhigh ▸ List.countP_le_length
  refine spec_bind (search_spec ap h.count_le (by rw [hlow, hhigh]; exact count_mono (by omega)) hh) fun k hk => ?_
  obtain ⟨k1, k2, k3, k4⟩ := hk
  refine spec_bind (h.first_at (by omega)) fun low' hlow' => ?_
  replace hlow' : low'.val = low.val := by rw [hlow', hlow]
  have miss (hm : ∀ hk : k.val - 1 < L.shown.val.length, low.val < k.val → L.shown.val[k.val - 1].end.val ≤ a.val) :
      none = shown.idxOf? a.val := by
    refine (List.idxOf?_eq_none_iff.2 fun m => ?_).symm
    rw [← h.ranges] at m
    obtain ⟨r, hr, r1, r2⟩ := mem_places.1 m
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hr
    have n := h.nonempty _ hr
    have j1 := (ap.lt_count (16384 * (cts + p.val)) hj).not.2 (by omega)
    have j2 := (ap.lt_count (16384 * (cts + q.val)) hj).2 (by omega)
    rw [← hlow] at j1; rw [← hhigh] at j2
    have j3 : j < k.val := by
      by_contra d
      have := k4 j hj (by omega) j2; omega
    have lt : k.val - 1 < L.shown.val.length := by omega
    have := hm lt (by omega)
    rcases Nat.lt_or_ge j (k.val - 1) with d | d
    · have := ap.at d lt; have := k3 _ lt (by omega) (by omega); omega
    · obtain rfl : j = k.val - 1 := by omega
      omega
  split
  · rename_i gt
    replace gt : low.val < k.val := by scalar_tac
    refine spec_bind (Usize.sub_spec (by simp; omega)) fun m hm => ?_
    have em : m.val = k.val - 1 := by simpa using hm.1
    have lt : m.val < L.shown.val.length := by omega
    refine spec_bind (alloc.vec.Vec.index_usize_spec _ _ lt) fun r hr => ?_
    have st := k3 _ lt (by omega) (by omega)
    split
    · rename_i inside
      replace inside : a.val < L.shown.val[m.val].end.val := by rw [← hr]; scalar_tac
      refine spec_bind (Usize.sub_spec (by simp; omega)) fun m1 hm1 => ?_
      obtain rfl : m = m1 := UScalar.eq_of_val_eq (by have := hm1.1; simp at this; omega)
      refine spec_bind (h.before_at lt.le) fun b hb => ?_
      have := h.sum_le m.val
      refine spec_bind (Usize.add_spec (by omega)) fun s hs => ?_
      refine spec_bind (Usize.sub_spec (by simp; omega)) fun m2 hm2 => ?_
      obtain rfl : m = m2 := UScalar.eq_of_val_eq (by have := hm2.1; simp at this; omega)
      refine spec_bind (alloc.vec.Vec.index_usize_spec _ _ lt) fun r1 hr1 => ?_
      refine spec_bind (Usize.sub_spec (by rw [hr1]; omega)) fun d hd => (spec_ok _).2 ?_
      rw [← h.ranges, ap.idx lt st inside, Option.map_some, hd.1, hs, hb, hr1]
    · rename_i outside
      refine (spec_ok _).2 (miss fun _ _ => ?_)
      have : L.shown.val[m.val].end.val ≤ a.val := by rw [← hr]; scalar_tac
      simpa only [em] using this
  · rename_i le
    exact (spec_ok _).2 (miss fun _ c => absurd (by scalar_tac) le)
theorem shown_spec (h : LayoutIs L cts pairs shown) {a : Usize}
    (ha : 16384 * cts ≤ a.val ∧ a.val < 16384 * (cts + pairs.length)) :
    layout.Layout.impl.shown L a ⦃ r => r = true ↔ a.val ∈ shown ⦄ := by
  unfold layout.Layout.impl.shown
  refine spec_bind (shown_index_spec h ha) fun o ho => (spec_ok _).2 ?_
  rw [← not_iff_not, ← List.idxOf?_eq_none_iff, ← ho]
  cases o <;> simp
theorem shown_count_spec (h : LayoutIs L cts pairs shown) : L.shown_count ⦃ r => r.val = shown.length ⦄ := by
  unfold layout.Layout.shown_count
  simp only [alloc.vec.Vec.index_slice_index]
  refine spec_mono (h.before_at (by simp)) fun r hr => ?_
  rw [hr, vec_len_val, List.take_length, ← length_places, places, h.ranges]
theorem opened_in_spec (h : LayoutIs L cts pairs shown) {p : Usize} (hp : p.val < pairs.length) :
    L.opened_in p ⦃ r => r.val = L.shown.val.filter fun x => x.start.val / 16384 = cts + p.val ⦄ := by
  have big := usize_big; have small := h.small
  unfold layout.Layout.opened_in
  simp only [alloc.vec.Vec.index_slice_index]
  refine spec_bind (h.first_at hp.le) fun i hi => ?_
  refine spec_bind (Usize.add_spec (by simp; omega)) fun q hq => ?_
  replace hq : q.val = p.val + 1 := by simpa using hq
  refine spec_bind (h.first_at (by omega)) fun j hj => ?_
  have le : i.val ≤ j.val := by rw [hi, hj]; exact count_mono (by omega)
  refine spec_mono (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec ⟨i, j⟩ L.shown.slice le
    (by show j.val ≤ L.shown.val.length; rw [hj]; exact List.countP_le_length)) fun r hr => ?_
  rw [hr.1, h.apart.filter_eq (A := 16384 * (cts + p.val)) (B := 16384 * (cts + q.val)) _ fun r _ => by simp; omega]
  show List.slice i.val j.val L.shown.val = _
  rw [hi, hj]
/-- The hidden places of the pairs whose number is place modulo parties. -/
def heldBy (cts pairs : ℕ) (shown : List ℕ) (place parties : ℕ) : List ℕ :=
  (List.range' (16384 * cts) (16384 * pairs)).filter fun a => (a / 16384 - cts) % parties = place ∧ a ∉ shown
omit X in
/-- The gaps before the opened ranges of one pair. -/
theorem held_inner {held : alloc.vec.Vec Span} {opened : Slice Span} {a : Usize} {lo top : ℕ} (h : Apart opened.val) (low : lo ≤ a.val)
    (ha : ∀ r ∈ opened.val, a.val ≤ r.start.val ∧ r.start.val ≤ r.end.val ∧ r.end.val ≤ top)
    (ok : ∀ x ∈ held.val, x.start.val ≤ x.end.val ∧ lo ≤ x.start.val ∧ x.end.val ≤ top)
    (room : held.val.length + opened.val.length < Usize.max) :
    layout.Layout.held_loop0_loop0 ⟨0#usize, opened.len⟩ held opened a ⦃ r =>
      ((∀ x ∈ r.1.val, x.start.val ≤ x.end.val ∧ lo ≤ x.start.val ∧ x.end.val ≤ top) ∧ lo ≤ r.2.val) ∧
      r.1.val.length = held.val.length + opened.val.length ∧ places r.1.val = places held.val ++ gaps a.val opened.val ∧
      r.2.val = lastEnd a.val opened.val ⦄ := by
  unfold layout.Layout.held_loop0_loop0
  refine range_loop _ opened.val.length (fun k (s : alloc.vec.Vec Span × Usize) =>
    ((∀ x ∈ s.1.val, x.start.val ≤ x.end.val ∧ lo ≤ x.start.val ∧ x.end.val ≤ top) ∧ lo ≤ s.2.val) ∧
    s.1.val.length = held.val.length + k ∧ places s.1.val = places held.val ++ gaps a.val (opened.val.take k) ∧
    s.2.val = lastEnd a.val (opened.val.take k) ∧ ∀ j (hj : j < opened.val.length), k ≤ j → s.2.val ≤ opened.val[j].start.val)
    _ _ _ (by simp) (by simp) ⟨⟨ok, low⟩, rfl, by simp [gaps], by simp [lastEnd], fun j hj _ => (ha _ (List.getElem_mem hj)).1⟩ ?_ ?_
  · rintro i it it' ⟨v, at'⟩ hi e ⟨h1, h2, h3, h4, h5⟩
    dsimp only at h1 h2 h3 h4 h5
    simp only [layout.Layout.held_loop0_loop0.body, e, bind_tc_ok]
    refine spec_bind (Slice.index_usize_spec _ _ hi) fun r hr => ?_
    refine spec_bind (alloc.vec.Vec.push_spec _ _ (by omega)) fun v' hv => ?_
    refine spec_bind (Slice.index_usize_spec _ _ hi) fun r' hr' => (spec_ok _).2 ⟨_, rfl, ?_⟩
    subst hr hr'
    have sn := gaps_snoc (R := opened.val.take i.val) a.val opened.val[i.val]
    rw [← List.take_succ_eq_append_getElem hi] at sn
    have now := ha _ (List.getElem_mem hi)
    refine ⟨⟨fun x hx => ?_, by dsimp only; omega⟩, by simp [hv, h2, add_assoc], ?_, sn.2.symm, fun j hj c => h.at (by omega) hj⟩
    · rw [hv] at hx
      rcases List.mem_append.1 hx with c | c
      · exact h1.1 x c
      · rw [List.mem_singleton.1 c]; exact ⟨h5 _ hi le_rfl, h1.2, now.2.1.trans now.2.2⟩
    · simp only [places] at h3 ⊢
      rw [hv, List.flatMap_append, h3, sn.1, ← h4]; simp
  · rintro it ⟨v, at'⟩ e ⟨h1, h2, h3, h4, -⟩
    simp only [layout.Layout.held_loop0_loop0.body, e, bind_tc_ok]
    rw [List.take_length] at h3 h4
    exact (spec_ok _).2 ⟨_, rfl, h1, h2, h3, h4⟩
omit X in
theorem heldBy_succ {k place parties : ℕ} : heldBy cts (k + 1) shown place parties = heldBy cts k shown place parties ++
    if k % parties = place then (List.range' (16384 * (cts + k)) 16384).filter (· ∉ shown) else [] := by
  rw [heldBy, heldBy, show 16384 * (k + 1) = 16384 * k + 16384 by omega, ← List.range'_append_1, List.filter_append,
    ← Nat.mul_add]
  congr 1
  have e (x) (hx : x ∈ List.range' (16384 * (cts + k)) 16384) : x / 16384 - cts = k := by
    simp only [List.mem_range'_1] at hx; omega
  split
  · rename_i c; exact List.filter_congr fun x hx => by simp [e x hx, c]
  · rename_i c; exact List.filter_eq_nil_iff.2 fun x hx => by simp [e x hx, c]
theorem held_spec (h : LayoutIs L cts pairs shown) {place parties : Usize} (hp : 0 < parties.val) :
    L.held place parties ⦃ r => ((∀ x ∈ r.val, x.start.val ≤ x.end.val) ∧
      (r.val.flatMap fun x => List.range' x.start.val (x.end.val - x.start.val)) =
        heldBy cts pairs.length shown place.val parties.val) ∧
      ∀ x ∈ r.val, 16384 * cts ≤ x.start.val ∧ x.end.val ≤ 16384 * (cts + pairs.length) ⦄ := by
  have big := usize_big; have small := h.small; have c := h.cts_eq; have cnt := h.count_le
  unfold layout.Layout.held layout.Layout.held_loop0
  refine range_loop _ pairs.length (fun k (v : alloc.vec.Vec Span) => (∀ x ∈ v.val, x.start.val ≤ x.end.val ∧
    16384 * cts ≤ x.start.val ∧ x.end.val ≤ 16384 * (cts + pairs.length)) ∧
    v.val.length ≤ k * 16385 ∧ places v.val = heldBy cts k shown place.val parties.val) _ _ _
    (by simp [h.pairs_len]) (by simp) ⟨by simp, by simp, by simp [heldBy]⟩ ?_ ?_
  · rintro p it it' v hi e ⟨h1, h2, h3⟩
    simp only [layout.Layout.held_loop0.body, e, bind_tc_ok]
    refine spec_bind (Usize.rem_spec _ (by omega)) fun m hm => ?_
    split
    · rename_i eq
      replace eq : p.val % parties.val = place.val := by rw [← hm, eq]
      refine spec_bind (opened_in_spec h hi) fun o ho => ?_
      have mem (r) (hr : r ∈ o.val) : r ∈ L.shown.val ∧ r.start.val / 16384 = cts + p.val := by
        rw [ho] at hr; simpa using hr
      have ap : Apart o.val := h.apart.sublist (ho ▸ List.filter_sublist)
      have ins (r) (hr : r ∈ o.val) : 16384 * (cts + p.val) ≤ r.start.val ∧ r.end.val ≤ 16384 * (cts + p.val) + 16384 := by
        have := mem r hr; have := h.nonempty r this.1; omega
      have len : o.val.length ≤ 16384 := by
        have a := ap.sum_le (Nat.le_add_right _ 16384) ins; have b := ap.length_le
        rw [length_places] at b; omega
      refine spec_bind (Usize.add_spec (by omega)) fun i4 e4 => ?_
      refine spec_bind (Usize.mul_spec (by rw [slots_val]; omega)) fun a ea => ?_
      rw [slots_val, e4, c] at ea
      refine spec_bind (held_inner ap (by omega) (fun r hr => by
        have := ins r hr; have := h.nonempty r (mem r hr).1; omega) h1 (by omega)) ?_
      rintro ⟨v1, a1⟩ ⟨⟨g1, g0⟩, g2, g3, g4⟩
      dsimp only at g0 g1 g2 g3 g4 ⊢
      refine spec_bind (Usize.add_spec (by omega)) fun i6 e6 => ?_
      refine spec_bind (Usize.add_spec (by simp; omega)) fun i7 e7 => ?_
      replace e7 : i7.val = cts + p.val + 1 := by simpa [e6, c] using e7
      refine spec_bind (Usize.mul_spec (by rw [slots_val]; omega)) fun b eb => ?_
      replace eb : b.val = 16384 * (cts + p.val) + 16384 := by rw [eb, slots_val, e7]; omega
      refine spec_bind (alloc.vec.Vec.push_spec _ _ (by omega)) fun v2 hv => (spec_ok _).2 ⟨_, rfl, ?_⟩
      obtain ⟨-, i2, i3⟩ := ap.gaps_eq (Nat.le_add_right _ 16384) ins
      rw [ea] at g3 g4
      refine ⟨fun x hx => ?_, by simp [hv]; omega, ?_⟩
      · rw [hv] at hx
        rcases List.mem_append.1 hx with d | d
        · exact g1 x d
        · rw [List.mem_singleton.1 d]; dsimp only; omega
      · simp only [places] at g3 h3 i3 ⊢
        rw [hv, List.flatMap_append, g3, h3, heldBy_succ, if_pos eq, List.append_assoc, List.flatMap_singleton]
        dsimp only
        rw [g4, eb, i3, Nat.add_sub_cancel_left]
        refine congrArg _ (List.filter_congr fun x hx => ?_)
        simp only [List.mem_range'_1] at hx
        rw [decide_eq_decide, ← h.ranges]
        refine not_congr (mem_places.trans (Iff.trans ?_ mem_places.symm))
        refine ⟨fun ⟨r, hr, d⟩ => ⟨r, (mem r hr).1, d⟩, fun ⟨r, hr, d⟩ => ⟨r, ?_, d⟩⟩
        have := h.nonempty r hr
        rw [ho]; simp only [List.mem_filter, hr, true_and, decide_eq_true_eq]; omega
    · rename_i ne
      refine (spec_ok _).2 ⟨_, rfl, h1, h2.trans (Nat.mul_le_mul_right _ (Nat.le_succ _)), ?_⟩
      rw [heldBy_succ, if_neg fun d => ne (UScalar.eq_of_val_eq (by rw [hm, d])), List.append_nil, h3]
  · rintro it v e ⟨h1, -, h3⟩
    simp only [layout.Layout.held_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, ⟨fun x hx => (h1 x hx).1, h3⟩, fun x hx => (h1 x hx).2⟩
theorem held_count_spec (h : LayoutIs L cts pairs shown) {place parties : Usize} (hp : 0 < parties.val) :
    L.held_count place parties ⦃ r => r.val = (heldBy cts pairs.length shown place.val parties.val).length ⦄ := by
  have big := usize_big; have small := h.small
  unfold layout.Layout.held_count layout.Layout.held_count_loop
  refine spec_bind (held_spec h hp) fun v ⟨⟨h1, h2⟩, _⟩ => ?_
  have total : (v.val.map fun x : Span => x.end.val - x.start.val).sum ≤ 16384 * 728 := by
    rw [← length_places, places, h2]
    exact (List.length_filter_le _ _).trans (by rw [List.length_range']; omega)
  refine range_loop _ v.val.length (fun k (n : Usize) =>
    n.val = ((v.val.take k).map fun x : Span => x.end.val - x.start.val).sum) _ _ _ (by simp) (by simp) (by simp) ?_ ?_
  · intro i it it' n hi e hn
    simp only [layout.Layout.held_count_loop.body, e, bind_tc_ok, alloc.vec.Vec.index_slice_index]
    refine spec_bind (alloc.vec.Vec.index_usize_spec _ _ hi) fun r hr => ?_
    refine spec_bind (alloc.vec.Vec.index_usize_spec _ _ hi) fun r' hr' => ?_
    subst hr hr'
    refine spec_bind (Usize.sub_spec (h1 _ (List.getElem_mem hi))) fun d hd => ?_
    have next : ((v.val.take (i.val + 1)).map fun x : Span => x.end.val - x.start.val).sum = n.val + d.val := by
      rw [List.take_succ_eq_append_getElem hi, List.map_append, List.sum_append, ← hn, hd.1]; simp
    have := ((List.take_sublist (i.val + 1) v.val).map fun x : Span => x.end.val - x.start.val).sum_le_sum (by simp)
    exact spec_bind (Usize.add_spec (by omega)) fun s hs => (spec_ok _).2 ⟨_, rfl, by rw [hs, next]⟩
  · intro it n e hn
    simp only [layout.Layout.held_count_loop.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [hn, List.take_length, ← length_places, places, h2]
end Refine.MoulinUnaided.Prog
