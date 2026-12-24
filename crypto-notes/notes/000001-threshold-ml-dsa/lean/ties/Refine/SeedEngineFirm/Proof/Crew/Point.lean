import Refine.SeedEngineFirm.Proof.Crew.Sums
import Refine.SeedEngineFirm.Proof.Fit.Build
import Refine.SeedEngine.Proof.Draw.Pointed
/-! # The point of a key, and the keys of the model -/
noncomputable section
namespace Refine.SeedEngineFirm.Proof.Crew
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine Finset Classical
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof Fit
open Common (Bytes)
open Start Reader
open seed_engine.firm.crew (Pieces)

theorem apart_spec (k : keys.Keys) (B : U32) : firm.crew.apart k B ⦃ r =>
    nats r.val = (List.range k.sets.val.length).filter fun i => (nats k.sets.val)[i]! &&& B.val = 0 ⦄ := by
  unfold firm.crew.apart firm.crew.apart_loop
  have := k.sets.property
  refine index_loop _ (fun a (v : alloc.vec.Vec Usize) => nats v.val = (List.range a).filter fun i => (nats k.sets.val)[i]! &&& B.val = 0) _ _ _ _ (by simp) rfl ?_ ?_
  · intro i it it' v hi e hv
    have hi : i.val < k.sets.val.length := by simpa using hi
    have hl : v.val.length ≤ i.val := by rw [← nats_length, hv]; exact (List.length_filter_le ..).trans (by simp)
    simp only [firm.crew.apart_loop.body, e, bind_tc_ok, uncurry_apply_pair, alloc.vec.Vec.index_slice_index, vec_at k.sets i hi, Std.lift, UScalar.eq_equiv,
      UScalar.val_and, nats_bang, show (0#u32 : U32).val = 0 from rfl, List.range_succ, List.filter_append]
    split <;> rename_i c
    · step as ⟨w, hw⟩
      exact ⟨_, rfl, by rw [hw, nats_append, hv, List.filter_cons_of_pos (by simpa using c)]; rfl⟩
    · exact (spec_ok _).2 ⟨_, rfl, by rw [hv, List.filter_cons_of_neg (by simpa using c)]; simp⟩
  · intro it it' v e hv
    simp only [firm.crew.apart_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa using hv⟩
theorem mem_held {k : keys.Keys} (h : Seeded k) {U : ℕ} : U ∈ nats k.sets.val ↔ U < 2 ^ k.terms.n.val ∧ #(members U) = k.terms.f.val ∧ ¬ U.testBit k.me.val := by
  rw [h.2, SeedEngine.sets, List.mem_filter, List.mem_range, decide_eq_true_eq, Nat.and_two_pow]
  cases U.testBit k.me.val <;> simp
theorem point_spec (W : Words64) (k : keys.Keys) (kid : Array U8 64#usize) (h : Seeded k) (B : U32) :
    firm.crew.point k kid B ⦃ r => elK r = keyPoint k (bytes kid.val) B.val ⦄ := by
  unfold firm.crew.point
  have hv := h.1.valid
  have := lanes_val
  have ls := h.1.sets.1
  obtain ⟨e, small, he⟩ := spec_imp_exists (small_spec k.terms hv)
  have ob := Pass.order_bounds he.1
  simp only [small, bind_tc_ok]
  step with Pass.logs_spec he as ⟨logs, hL⟩
  step with Pass.phi_spec h.1 hL 0#usize hv.2.2.2.2.1 as ⟨T, hT⟩
  step with new_spec k kid as ⟨p, hp⟩
  step with fromElem_spec seed_engine.k.K.Insts.CoreCloneClone seed_engine.k.K.ZERO rfl logs.order as ⟨v, ev⟩
  simp only [zeroize.Zeroizing.new, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref,
    alloc.vec.Vec.deref_mut, Std.lift, bind_tc_ok, uncurry_apply_pair]
  generalize hnm : digest "seed-engine/firm-key-name" (bytes k.«name».val ++ bytes kid.val) = nm at hp
  have logOf (i) (hi : i < k.sets.val.length) : ∃ a b c, firm.sweep.Table.of T k.sets.val[i]! = ok (a, b, c) ∧
      generator (degreeOf k.terms) ^ (a.val % logs.order.val) = phi (pointE (degreeOf k.terms)) 0 (nats k.sets.val)[i]! k.me.val := by
    have m := (mem_held h).1 (List.mem_map_of_mem (at_mem hi))
    obtain ⟨⟨a, b, c⟩, e, -, k1, -⟩ := spec_imp_exists (hT.products _ m.1)
    refine ⟨a, b, c, e, ?_⟩
    rw [hL.order, Pass.generator_mod he.1, k1 fun u hu => ?_, ← nats_bang]
    · rfl
    have lt := mem_range.2 (members_lt m.1 hu)
    refine IsUnit.ne_zero (IsUnit.mul (apart_E hv _ (mem_range.2 h.1.me) _ lt fun c => m.2.2 (c ▸ (mem_members.1 hu).2)) (IsUnit.ringInverse ?_))
    have := sizes hv
    show IsUnit (0 - inE (degreeOf k.terms) (u + 1))
    rw [zero_sub]
    exact (Rings.isUnit_inE he.1 (by have := mem_range.1 lt; omega) (by omega)).neg
  choose! a b c t1 t2 using logOf
  let g (i : ℕ) := piece nm (keyList k.seeds)[i]! (nats k.sets.val)[i]! B.val
  have all : Pieces.sort_all p k T B logs.order v.slice ⦃ _ r => Sums r.val logs.order.val (hits ((List.range k.sets.val.length).filter fun i =>
      (nats k.sets.val)[i]! &&& B.val = 0) (fun i => (a i).val % logs.order.val) g) ⦄ := by
    unfold Pieces.sort_all Pieces.sort_all_loop
    step with apart_spec k B as ⟨used, hu⟩
    have lu : used.val.length ≤ k.sets.val.length := by rw [← nats_length, hu]; exact (List.length_filter_le ..).trans (by simp)
    step as ⟨n, hn⟩
    refine group_loop W used.deref (by simp; omega) _ (fun L (x : Pieces × Slice seed_engine.k.K) => Ready x.1 nm ∧
      Sums x.2.val logs.order.val (hits L (fun i => (a i).val % logs.order.val) g)) _ n (by simp [hn, this]) _
      ⟨hp, by rw [show v.slice.val = _ from ev]; exact Cells.fill (Is := (elK · = ·)) elK_zero _⟩ ?_ ?_
    · rintro i it it' ⟨q, x⟩ L these e gr t4 sub ⟨k1, k2⟩
      have hl (l) (m : l ∈ these.val) : l.val < k.sets.val.length := by
        have : l.val ∈ nats used.val := List.mem_map_of_mem (by simpa using sub l m)
        exact List.mem_range.1 (List.mem_filter.1 (hu ▸ this)).1
      simp only [Pieces.sort_all_loop.body, e, gr, bind_tc_ok, uncurry_apply_pair, Std.lift]
      step with take_spec q k these k1 t4 hl h.1.seeds as ⟨q1, r1, r2⟩
      step with make_spec q1 none (Array.make 1#usize [B]).to_slice (Array.repeat 4#usize 0#usize).to_slice r1 r2 (by simp) (by simp [Array.make]) nofun
        as ⟨q2, m1, _, m3⟩
      have sort : Pieces.sort q2 k T these logs.order x ⦃ r => Sums r.val logs.order.val fun j =>
          hits L (fun i => (a i).val % logs.order.val) g j + hits (nats these.val) (fun i => (a i).val % logs.order.val) g j ⦄ := by
        unfold Pieces.sort Pieces.sort_loop
        refine scatter_loop q2 these t4 _ g x k2 (fun l lt => (m3 l (by simp; omega) l rfl lt).trans ?_) _ (fun l it it' y lt e => ?_)
          fun it it' y e => by simp [Pieces.sort_loop.body, e]
        · have : l < 4 := by omega
          interval_cases l <;> rfl
        · have lo := hl _ (at_mem lt)
          obtain ⟨z, e1, e2⟩ := spec_imp_exists (Usize.rem_spec (a (these.val[l.val]!).val) (y := logs.order) (by rw [hL.order]; omega))
          refine ⟨z, by rw [e2, nats_bang], by rw [e2]; exact Nat.mod_lt _ (by rw [hL.order]; omega), ?_⟩
          simp only [Pieces.sort_loop.body, e, bind_tc_ok, uncurry_apply_pair, slice_at these l lt, alloc.vec.Vec.index_slice_index, vec_at k.sets _ lo, t1 _ lo, e1]
      step with sort as ⟨r, hr⟩
      exact ⟨_, rfl, m1, hr.congr fun j _ => (hits_append ..).symm⟩
    · rintro it it' ⟨q, x⟩ e ⟨-, k2⟩
      simp only [Pieces.sort_all_loop.body, e, bind_tc_ok]
      rw [deref_val, hu] at k2
      exact (spec_ok _).2 ⟨_, rfl, k2⟩
  step with all as ⟨_, s, hs⟩
  unfold firm.crew.weighed firm.crew.weighed_loop
  refine index_loop _ (fun i (x : seed_engine.k.K) => elK x = ∑ j ∈ range i, elK s.val[j]! * generator (degreeOf k.terms) ^ j) _ _ _ _ (by simp)
    (by simp [elK_zero]) ?_ ?_
  · intro i it it' x hi nx hx
    have lo := hL.order
    simp only [firm.crew.weighed_loop.body, nx, bind_tc_ok, uncurry_apply_pair, Gr.aget logs.exp i (show _ < 256 by omega),
      slice_at _ i (show i.val < (alloc.vec.Vec.deref ⟨s⟩).val.length by simpa [hs.1])]
    step with embedK_spec e _ he (hL.exp i.val (by omega)) as ⟨y, hy⟩
    step as ⟨z, hz⟩
    step as ⟨w, hw⟩
    exact ⟨_, rfl, by rw [hw, hz, hy, hx, sum_range_succ, deref_val]; rfl⟩
  · intro it it' x nx hx
    simp only [firm.crew.weighed_loop.body, nx, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [hx, sum_congr rfl fun j hj => by rw [hs.2 j (mem_range.1 hj), hits, ← List.sum_toFinset _ (List.nodup_range.filter _), sum_mul], sum_comm, keyPoint,
      overMissing, List.toFinset_filter, List.toFinset_range]
    simp only [decide_eq_true_eq, ite_mul, zero_mul, sum_ite_eq, mem_range]
    refine sum_congr rfl fun i hi => ?_
    rw [if_pos (Nat.mod_lt _ (by rw [hL.order]; omega)), t2 i (mem_range.1 (mem_filter.1 hi).1), mul_comm, keyPiece, hnm]; rfl

theorem keysJoined : KeysJoined := by
  intro k kid seed h hs π hπ B hB j hj p
  have n32 : k.terms.n.val ≤ 32 := (sizes h.1.valid).1.trans (by decide)
  have nd : (nats k.sets.val).Nodup := h.2 ▸ List.nodup_range.filter _
  have key (w : ℕ → K) : overMissing k kid B w = ∑ U : SeedEngine.Sets (Fin k.terms.n.val) k.terms.f.val with j ∉ U.1 ∧ Disjoint U.1 (among _ B),
      w (∑ l ∈ U.1, 2 ^ l.val) * p U := by
    have lt {i} (hi : i < k.sets.val.length) : i < (nats k.sets.val).length := by rwa [nats_length]
    have card {U} (hU : U < 2 ^ k.terms.n.val) : #(among k.terms.n.val U) = #(members U) := by rw [Rings.members_eq n32 hU, card_map]
    have apart {U} (hU : U < 2 ^ k.terms.n.val) : U &&& B = 0 ↔ Disjoint (among k.terms.n.val U) (among _ B) := by
      rw [disjoint_left]
      refine ⟨fun e l a b => ?_, fun e => Nat.zero_of_testBit_eq_false fun i => Bool.eq_false_iff.2 fun c => ?_⟩
      · have := congrArg (·.testBit l.val) e
        simp only [among, mem_filter, mem_univ, true_and] at a b
        simp [Nat.testBit_and, a, b] at this
      · rw [Nat.testBit_and, Bool.and_eq_true] at c
        exact @e ⟨i, (Nat.pow_lt_pow_iff_right (by decide)).1 ((Nat.ge_two_pow_of_testBit c.1).trans_lt hU)⟩ (by simp [among, c.1]) (by simp [among, c.2])
    refine sum_bij (fun i hi => ⟨among _ (nats k.sets.val)[i]!, by
      have m := (mem_held h).1 (at_mem (lt (mem_range.1 (mem_filter.1 hi).1)))
      rw [card m.1, m.2.1]⟩) (fun i hi => ?_) (fun i hi i' hi' e => ?_) (fun U hU => ?_) fun i hi => ?_
    · have m := (mem_held h).1 (at_mem (lt (mem_range.1 (mem_filter.1 hi).1)))
      exact mem_filter.2 ⟨mem_univ _, by simpa [among, hj] using m.2.2, (apart m.1).1 (mem_filter.1 hi).2⟩
    · have a := lt (mem_range.1 (mem_filter.1 hi).1)
      have a' := lt (mem_range.1 (mem_filter.1 hi').1)
      have := congrArg (fun s => ∑ l ∈ s, 2 ^ l.val) (Subtype.ext_iff.1 e)
      simp only [Draw.sum_among ((mem_held h).1 (at_mem a)).1, Draw.sum_among ((mem_held h).1 (at_mem a')).1] at this
      rwa [getElem!_pos _ i a, getElem!_pos _ i' a', nd.getElem_inj_iff] at this
    · have u := (mem_filter.1 hU).2
      have b := Draw.sum_lt U.1
      obtain ⟨i, hi, e⟩ := List.getElem_of_mem ((mem_held h).2 ⟨b, by rw [← card b, Draw.among_sum, U.2], fun c => u.1 (by
        obtain ⟨l, hl, e⟩ := (Draw.testBit_sum U.1 _).1 c
        rwa [show j = l from Fin.ext (hj.trans e.symm)])⟩)
      rw [← getElem!_pos (nats k.sets.val) i hi] at e
      exact ⟨i, mem_filter.2 ⟨mem_range.2 (by rwa [nats_length] at hi), e ▸ (apart b).2 (by rw [Draw.among_sum]; exact u.2)⟩,
        Subtype.ext (by simp only [e, Draw.among_sum])⟩
    · have a := lt (mem_range.1 (mem_filter.1 hi).1)
      simp only [p, Draw.sum_among ((mem_held h).1 (at_mem a)).1, hs]
      rw [getElem!_pos (List.map _ _) i (by simpa using a), List.getElem_map, ← getElem!_pos (nats k.sets.val) i a]
  refine ⟨?_, fun c => congrArg kBytes ?_⟩
  · rw [keyPoint, key, RobustTools.keyPoint, SeedEngine.Points.point, ← filter_filter, sum_filter]
    refine sum_congr (by ext; simp) fun U _ => ?_
    simp only [RobustTools.only, RobustTools.missing, mem_filter, mem_univ, true_and, ite_mul, zero_mul]
    refine if_congr .rfl ?_ rfl
    rw [← hj, ((joined_holds _ n32).2.2 K π _ hπ 0 _ (Draw.sum_lt U.1) j).1, Draw.among_sum, mul_comm]
  · rw [key, RobustTools.key, RobustTools.missing]
    refine sum_congr (Finset.ext fun U => ?_) fun _ _ => one_mul _
    simp only [mem_filter, mem_univ, true_and]
    exact and_iff_right_of_imp fun d m => disjoint_left.1 d m (by simpa [among] using c)

end Refine.SeedEngineFirm.Proof.Crew
