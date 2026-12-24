import Refine.GyreHelpedBatch.Proof.CheckLog
import Refine.GyreHelpedBatch.Proof.Dot
import GyreHelped.Engine.Proof.Check.Field
/-! # Nodes and weights of a fold -/
noncomputable section
namespace Refine.GyreHelpedBatch
open Aeneas Aeneas.Std Result Rust Classical Finset Common Refine.GyreHelped _root_.GyreHelped.Engine
open gyre_helped hiding Ext
open List (ofFn)

theorem ev_prod_weight (lo n j : ℕ) (e : Fq) : nodeWeight lo n j (.of e) = .of (∏ i ∈ (Ico lo (lo + n)).erase j, ((j : Fq) - i)⁻¹ * (e - i)) :=
  Ext.ev_injective (by simp [ev_weight, map_prod])
theorem interp_range (lo n : ℕ) (v : ℕ → Ext Fq) (r : Ext Fq) :
    interp lo n v r = ∑ b ∈ range n, (v (lo + b)).mul (nodeWeight lo n (lo + b) r) :=
  Ext.ev_injective (by simp [interp, sum_Ico_eq_sum_range, mul_comm])
theorem interp_of (lo n : ℕ) (v : ℕ → Ext Fq) (e : Fq) :
    interp lo n v (.of e) = ∑ b ∈ range n, (v (lo + b)).scale (nodeWeight lo n (lo + b) (.of e) 0) := by
  rw [interp_range]
  refine sum_congr rfl fun b _ => Ext.ev_injective ?_
  rw [ev_prod_weight]
  simp [Ext.of, show ∀ x : Fq, Ext.ev (fun k => if k = 0 then x else 0) = algebraMap Fq F16 x from Ext.ev_of]
theorem interp_congr {lo n : ℕ} {v v' : ℕ → Ext Fq} (h : ∀ b < n, v (lo + b) = v' (lo + b)) (r : Ext Fq) :
    interp lo n v r = interp lo n v' r := by
  rw [interp_range, interp_range]; exact sum_congr rfl fun b hb => by rw [h b (mem_range.1 hb)]
theorem nats_cell {ty} {l : List (UScalar ty)} {a n : ℕ} (h : nats l = List.range' a n) :
    l.length = n ∧ ∀ i < n, l[i]!.val = a + i := by
  have hl : l.length = n := by simpa [nats] using congrArg List.length h
  refine ⟨hl, fun i hi => ?_⟩
  have := congrArg (·[i]?) h
  simp only [nats, List.getElem?_map, List.getElem?_eq_getElem (hl ▸ hi : i < l.length), Option.map_some,
    List.getElem?_range' hi, Option.some.injEq] at this
  rw [getElem!_pos l i (hl ▸ hi), this, one_mul]
theorem holds_nodes {l : List U32} {a n : ℕ} (h : nats l = List.range' a n) (hq : a + n ≤ q) :
    Holds l ((List.range' a n).map (Nat.cast : ℕ → Fq)) := by
  rw [Holds, h, List.map_map]
  refine (List.map_id _).symm.trans (List.map_congr_left fun i hi => ?_)
  have := List.mem_range'_1.1 hi
  exact (ZMod.val_cast_of_lt (show i < q by omega)).symm
theorem cast32 (c : Usize) (h : c.val < 2 ^ 32) : (UScalar.cast .U32 c).val = c.val := by
  rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by simpa using h)

variable [Wide]
/-- A loop that lists the numbers of its range. -/
theorem count_loop (body : Span × alloc.vec.Vec U32 → Result (ControlFlow (Span × alloc.vec.Vec U32) (alloc.vec.Vec U32)))
    (hb : ∀ it o, body (it, o) = do
      let (c, it') ← nextOf it
      match c with
      | none => ok (.done o)
      | some c => do
        let i ← lift (UScalar.cast .U32 c)
        let o' ← alloc.vec.Vec.push o i
        ok (.cont (it', o'))) (a b : Usize) (hab : a.val ≤ b.val) (h : b.val < 2 ^ 32) :
    loop body (⟨a, b⟩, alloc.vec.Vec.new U32) ⦃ r => nats r.val = List.range' a.val (b.val - a.val) ⦄ := by
  have := Wide.max
  refine index_loop _ (fun k (o : alloc.vec.Vec U32) => a.val ≤ k ∧ nats o.val = List.range' a.val (k - a.val)) _ _ _ _ hab (by simp [nats]) ?_ ?_
  · rintro i it it' o hi e ⟨g1, g2⟩
    have := (nats_cell g2).1
    simp only [hb, e, bind_tc_ok, Std.uncurry_apply_pair, Std.lift]
    step as ⟨o', ho⟩
    refine ⟨_, rfl, by omega, ?_⟩
    rw [ho, nats_append, g2, show i.val + 1 - a.val = i.val - a.val + 1 by omega, List.range'_concat]
    simp [nats, cast32 i (by omega)]; omega
  · rintro it it' o e ⟨-, g⟩
    simp only [hb, e, bind_tc_ok, Std.uncurry_apply_pair]
    exact ⟨_, rfl, g⟩

theorem base_loop (a b : Usize) (hab : a.val ≤ b.val) (h : b.val < 2 ^ 32) : check.Fold.new_loop0 ⟨a, b⟩ (alloc.vec.Vec.new U32) ⦃ r =>
    nats r.val = List.range' a.val (b.val - a.val) ⦄ := count_loop _ (fun _ _ => rfl) a b hab h
theorem extra_loop (a b : Usize) (hab : a.val ≤ b.val) (h : b.val < 2 ^ 32) : check.Fold.new_loop1 ⟨a, b⟩ (alloc.vec.Vec.new U32) ⦃ r =>
    nats r.val = List.range' a.val (b.val - a.val) ⦄ := count_loop _ (fun _ _ => rfl) a b hab h
theorem base_loop' (a b : Usize) (hab : a.val ≤ b.val) (h : b.val < 2 ^ 32) : engine.fold_base_loop ⟨a, b⟩ (alloc.vec.Vec.new U32) ⦃ r =>
    nats r.val = List.range' a.val (b.val - a.val) ⦄ := count_loop _ (fun _ _ => rfl) a b hab h
theorem fold_new {K lo len : ℕ} (k n : Usize) (masked : Bool) (hk : k.val = K) (hn : n.val = len) (h1 : 1 ≤ K) (h2 : K ≤ 16)
    (h3 : len ≤ 2 ^ 28) (hlo : lo = (if masked then 0 else 1)) : check.Fold.new k n masked ⦃ x => IsFold K lo len x ⦄ := by
  have := Wide.max
  have hq : 100 < q := by decide
  have hlo' : lo ≤ 1 := by rw [hlo]; split_ifs <;> simp
  have rest (m first last : Usize) (hm : m.val = entries K lo len) (hf : first.val = lo) (i : Usize) (hi : i.val = K + 1)
      (base) (hb : nats base.val = List.range' lo (K + 1 - lo)) (hl : last.val = 2 * K - lo) : (do
      let i1 ← k + 1#usize
      let i2 ← last + 1#usize
      let extra ← check.Fold.new_loop1 { start := i1, «end» := i2 } (alloc.vec.Vec.new U32)
      let ext1 ← pack.weights (alloc.vec.Vec.deref base) (alloc.vec.Vec.deref extra)
      ok ({ chunks := k, n := m, masked, base, extra, ext := ext1 } : check.Fold)) ⦃ x => IsFold K lo len x ⦄ := by
    have : last.val < 100 := by omega
    step as ⟨i1, e1⟩
    step as ⟨i2, e2⟩
    step with extra_loop i1 i2 (by omega) (by omega) as ⟨extra, he⟩
    rw [show i2.val - i1.val = K - lo by omega, show i1.val = K + 1 by omega] at he
    have inj : Set.InjOn (Nat.cast : ℕ → Fq) (Set.Iio q) := CharP.natCast_injOn_Iio Fq q
    step with weights_all base.deref extra.deref (by simpa using holds_nodes hb (by omega)) (by simpa using holds_nodes he (by omega))
      ((List.nodup_range').map_on fun a ha b hb e => inj (by simp at ha ⊢; omega) (by simp at hb ⊢; omega) e)
      (by simp [GyreHelped.Small]; omega) (by simp [GyreHelped.Small]; omega) as ⟨w, hw⟩
    refine ⟨⟨h1, h2, hlo', h3⟩, ⟨by simp [nats, hk, hm], by rw [hlo]; cases masked <;> simp⟩, hb, he, ?_⟩
    convert hw using 1
    simp only [List.map_map]
    refine List.map_congr_left fun e _ => List.map_congr_left fun b hb => ?_
    have hb := List.mem_range'_1.1 hb
    simp only [Function.comp, ev_prod_weight, Ext.of, if_true]
    refine prod_bij (fun (i : ℕ) _ => (i : Fq)) (fun i hi => ?_) (fun i hi j hj e => ?_) (fun t ht => ?_) fun i _ => mul_comm ..
    · simp only [mem_erase, mem_Ico, List.mem_toFinset, List.mem_map, List.mem_range'_1] at hi ⊢
      exact ⟨fun e => hi.1 (inj (by simp; omega) (by simp; omega) e), i, hi.2, rfl⟩
    · simp only [mem_erase, mem_Ico] at hi hj
      exact inj (by simp; omega) (by simp; omega) e
    · simp only [mem_erase, mem_Ico, List.mem_toFinset, List.mem_map, List.mem_range'_1] at ht ⊢
      obtain ⟨t1, i, t2, rfl⟩ := ht
      exact ⟨i, ⟨fun e => t1 (e ▸ rfl), t2⟩, rfl⟩
  unfold check.Fold.new
  cases masked
  · obtain rfl : lo = 1 := hlo
    simp only [Bool.false_eq_true, if_false, bind_tc_ok, bind_assoc_eq]
    step as ⟨m, hm⟩
    step as ⟨i, hi⟩
    step with base_loop 1#usize i (by simp; omega) (by omega) as ⟨base, hb⟩
    step as ⟨a, ha⟩
    step as ⟨last, hl⟩
    exact rest m 1#usize last (by simp [entries, hm, hn, hk]) rfl i (by omega) base (by simpa [hi, hk] using hb) (by omega)
  · obtain rfl : lo = 0 := hlo
    simp only [if_true, bind_tc_ok]
    step as ⟨i, hi⟩
    step with base_loop 0#usize i (by simp) (by omega) as ⟨base, hb⟩
    step as ⟨last, hl⟩
    exact rest 1#usize 0#usize last (by simp [entries]) rfl i (by omega) base (by simpa [hi, hk] using hb) (by omega)

variable {K lo len : ℕ} {x : check.Fold}
omit [Wide] in
theorem IsFold.chunks (h : IsFold K lo len x) : x.chunks.val = K := by have := h.shape.1; simp [nats] at this; exact this.1
omit [Wide] in
theorem IsFold.n (h : IsFold K lo len x) : x.n.val = entries K lo len := by have := h.shape.1; simp [nats] at this; exact this.2
omit [Wide] in
theorem IsFold.entries_le (h : IsFold K lo len x) : entries K lo len ≤ 2 ^ 28 := by
  obtain ⟨h1, h2, h3, h4⟩ := h.range
  unfold entries
  split_ifs
  · simp
  · exact Nat.div_le_of_le_mul (by omega)
theorem nodes_spec (h : IsFold K lo len x) : x.nodes ⦃ r => nats r.val = List.range' lo (2 * K + 1 - 2 * lo) ⦄ := by
  have := Wide.max
  obtain ⟨h1, h2, h3, h4⟩ := h.range
  have b := (nats_cell h.base).1
  have e := (nats_cell h.extra).1
  obtain ⟨s', e', h'⟩ := WP.spec_imp_exists (Slice.clone_spec (clone := core.clone.CloneU32.clone) (s := x.base.slice) fun _ _ => rfl)
  have : alloc.vec.CloneVec.clone core.clone.CloneU32 x.base = ok x.base := by simp [alloc.vec.CloneVec.clone, e', ← h']
  simp only [check.Fold.nodes, this, bind_tc_ok]
  refine WP.spec_mono (extend_spec' _ (fun _ => rfl) _ _ (by simp; omega)) fun r hr => ?_
  rw [hr, nats_append, h.base, show x.extra.deref.val = x.extra.val by simp, h.extra,
    show 2 * K + 1 - 2 * lo = (K + 1 - lo) + (K - lo) by omega, ← List.range'_append_1, show lo + (K + 1 - lo) = K + 1 by omega]
theorem on_node_spec (h : IsFold K lo len x) {r ρ} (hr : IsCoin r ρ) :
    check.on_node x r ⦃ b => b = true ↔ IsNode lo (2 * K + 1 - 2 * lo) ρ ⦄ := by
  obtain ⟨h1, h2, h3, h4⟩ := h.range
  have hq : 100 < q := by decide
  unfold check.on_node check.on_node_loop
  step with nodes_spec h as ⟨nodes, hn⟩
  obtain ⟨n1, n2⟩ := nats_cell hn
  step with coin_is_base hr as ⟨b, hb⟩
  split
  · rename_i c
    have base := hb.1 c
    refine index_loop _ (fun k (s : extension.Ext 16#usize × Bool) => s.1 = r ∧ (s.2 = true ↔ ∃ j < k, (ρ 0).val = lo + j)) _ _ _ _
      (by simp) ⟨rfl, by simp⟩ ?_ ?_
    · rintro i it it' ⟨r', s⟩ hi e ⟨rfl, g⟩
      have hi : i.val < nodes.val.length := by simpa using hi
      dsimp only at g hr
      simp only [check.on_node_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair, alloc.vec.Vec.index_slice_index]
      step with array_get as ⟨u, hu⟩
      step with vec_get as ⟨w, hw⟩
      have eu : u.val = (ρ 0).val := hu ▸ hr.cell 0
      have ew : w.val = lo + i.val := hw ▸ n2 _ (by omega)
      split
      · rename_i d
        exact ⟨_, rfl, rfl, by simpa using ⟨i.val, by omega, by rw [← eu, d, ew]⟩⟩
      · rename_i d
        refine ⟨_, rfl, rfl, g.trans ⟨fun ⟨j, a, b⟩ => ⟨j, by omega, b⟩, fun ⟨j, a, b⟩ => ⟨j, ?_, b⟩⟩⟩
        have : j ≠ i.val := fun e => d (UScalar.eq_of_val_eq (by rw [eu, ew, b, e]))
        omega
    · rintro it it' ⟨r', s⟩ e ⟨rfl, g⟩
      simp only [check.on_node_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair]
      refine ⟨_, rfl, g.trans ⟨fun ⟨j, a, b⟩ => ⟨lo + j, by simp at a ⊢; omega, ?_⟩, fun ⟨j, a, b⟩ => ⟨j - lo, by simp at a ⊢; omega, ?_⟩⟩⟩
      · rw [base, ← b, ZMod.natCast_zmod_val]
      · have a := mem_Ico.1 a
        rw [b, Ext.of, if_pos rfl, ZMod.val_cast_of_lt (by omega)]; omega
  · rename_i c
    simp only [WP.spec_ok, Bool.false_eq_true, false_iff]
    rintro ⟨j, -, e⟩
    exact c (hb.2 (by rw [e]; simp [Ext.of]))
theorem lagrange_spec {lo n : ℕ} (nodes : Slice U32) (hn : nats nodes.val = List.range' lo n) (hq : lo + n ≤ 100) {r ρ} (hr : IsCoin r ρ) :
    check.lagrange_at nodes r ⦃ w => Coins w.val ((List.range n).map fun b => nodeWeight lo n (lo + b) ρ) ⦄ := by
  have := Wide.max
  have hq' : 100 < q := by decide
  obtain ⟨n1, n2⟩ := nats_cell hn
  have cell (i : ℕ) (hi : i < n) : Is nodes.val[i]! ((lo + i : ℕ) : Fq) := by
    rw [Is, n2 i hi, ZMod.val_cast_of_lt (by omega)]
  unfold check.lagrange_at check.lagrange_at_loop0
  refine WP.spec_mono (push_loop _ (fun b w => IsCoin w (nodeWeight lo n (lo + b) ρ)) _ _ (by simp [alloc.vec.Vec.with_capacity]) ?_ ?_)
    fun w hw => coins_range (by simpa [n1] using hw.1) (by simpa [n1] using hw.2)
  · intro b it it' o hb e ho
    have hb : b.val < n := by simpa [n1] using hb
    simp only [check.lagrange_at_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    step with coin_of (c := 1#u32) (z := 1) rfl as ⟨one, h1⟩
    have inner : check.lagrange_at_loop0_loop0 ⟨0#usize, nodes.len⟩ nodes r b one 1#u32 ⦃ num den => ∃ N D, IsCoin num N ∧ Is den D ∧
        N.ev = ∏ j ∈ (range n).erase b.val, (ρ.ev - (lo + j : ℕ)) ∧ D = ∏ j ∈ (range n).erase b.val, (((lo + b.val : ℕ) : Fq) - (lo + j : ℕ)) ⦄ := by
      unfold check.lagrange_at_loop0_loop0
      refine index_loop _ (fun k (s : extension.Ext 16#usize × U32) => ∃ N D, IsCoin s.1 N ∧ Is s.2 D ∧
        N.ev = ∏ j ∈ (range k).erase b.val, (ρ.ev - (lo + j : ℕ)) ∧
        D = ∏ j ∈ (range k).erase b.val, (((lo + b.val : ℕ) : Fq) - (lo + j : ℕ))) _ _ _ _ (by simp) ⟨_, 1, h1, rfl, by simp, by simp⟩ ?_ ?_
      · rintro j it it' ⟨num, den⟩ hj e ⟨N, D, g1, g2, g3, g4⟩
        have hj : j.val < n := by simpa [n1] using hj
        simp only [check.lagrange_at_loop0_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair]
        by_cases c : j = b
        · rw [if_neg (by simp [c])]
          refine ⟨_, rfl, N, D, g1, g2, ?_⟩
          subst c
          rw [range_add_one, erase_insert_eq_erase]
          exact ⟨g3, g4⟩
        · have c' : j.val ≠ b.val := fun e => c (UScalar.eq_of_val_eq e)
          rw [if_pos (by simpa using c')]
          step with slice_get as ⟨u, hu⟩
          step with coin_of (hu ▸ cell _ hj) as ⟨a, ha⟩
          step with coin_minus hr ha as ⟨d, hd⟩
          step with coin_times g1 hd as ⟨m, hm⟩
          step with slice_get as ⟨u1, hu1⟩
          step with slice_get as ⟨u2, hu2⟩
          step with sub_is (hu1 ▸ cell _ hb) (hu2 ▸ cell _ hj) as ⟨s, hs⟩
          step with mul_is g2 hs as ⟨t, ht⟩
          refine ⟨_, rfl, _, _, hm, ht, ?_⟩
          rw [range_add_one, erase_insert_of_ne c', prod_insert (by simp), prod_insert (by simp), ← g3, ← g4]
          exact ⟨by simp [mul_comm], mul_comm ..⟩
      · rintro it it' ⟨num, den⟩ e g
        simp only [check.lagrange_at_loop0_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair]
        exact ⟨_, rfl, by simpa [n1] using g⟩
    step with inner as ⟨num, den, N, D, g1, g2, g3, g4⟩
    step with inverse_is g2 as ⟨i, hi⟩
    step with coin_scale g1 hi as ⟨w, hw⟩
    step as ⟨o', ho'⟩
    refine ⟨w, o', ?_, ho', rfl⟩
    convert hw using 1
    apply Ext.ev_injective
    rw [ev_weight, Ext.ev_scale, g3, g4, map_inv₀, map_prod, ← prod_inv_distrib, ← prod_mul_distrib]
    symm
    refine prod_bij (fun j _ => lo + j) (by simp) (by simp) (fun i hi => ⟨i - lo, by simp at hi ⊢; omega, by simp at hi; omega⟩) ?_
    intro j _
    simp [mul_comm]
  · intro it it' o e
    simp [check.lagrange_at_loop0.body, e]
omit [Wide] in
theorem baseWeights_eq (K lo : ℕ) (ρ) : baseWeights K lo ρ = (List.range (K + 1 - lo)).map fun b => nodeWeight lo (K + 1 - lo) (lo + b) ρ := by
  simp [baseWeights, List.range'_eq_map_range]
theorem base_weights_spec (h : IsFold K lo len x) {r ρ} (hr : IsCoin r ρ) :
    (do let b ← engine.fold_base x; check.lagrange_at b.slice r) ⦃ w => Coins w.val (baseWeights K lo ρ) ⦄ := by
  have := Wide.max
  obtain ⟨h1, h2, h3, h4⟩ := h.range
  have hc := h.chunks
  have first : engine.first_node x.masked ⦃ f => f.val = lo ⦄ := by
    have := h.shape.2
    unfold engine.first_node
    split <;> simp_all
    omega
  simp only [engine.fold_base, bind_assoc_eq]
  step with first as ⟨f, hf⟩
  step as ⟨i, hi⟩
  step with base_loop' f i (by omega) (by omega) as ⟨b, hb⟩
  rw [baseWeights_eq]
  exact lagrange_spec _ (by rw [hf, hi, hc] at hb; exact hb) (by omega) hr
end Refine.GyreHelpedBatch
