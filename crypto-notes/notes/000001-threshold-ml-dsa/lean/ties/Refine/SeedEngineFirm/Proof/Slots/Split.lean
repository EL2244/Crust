import Refine.SeedEngineFirm.Proof.Slots.Room
/-! # The first claims -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Refine.SeedEngineFirm.Slots
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine _root_.SeedEngine Classical
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Check Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open Refine.SeedEngine.Batch.Check.Proof
open seed_engine.program hiding Ring Unit
open seed_engine.program.firm (Test Last Summed Tallied)
open Finset hiding fold
open Refine.Mldsa (Gives read)
variable {R T : Type} [CommRing R] {C : Field R T} {P : Plan} {t : Test} {s : store.Store} {x : Mem}

variable {B : check.Big T}
/-- The weights of line number k, as the loops read them. -/
theorem tail_spec {ws : alloc.vec.Vec T} {ss : alloc.vec.Vec Usize} {w} (hw : Are C.good C.el ws.val w)
    (hs : nats ss.val = (List.range (order t).length).map (before C P t)) (k : Usize) (hk : k.val < (order t).length)
    (hb : before C P t k.val ≤ w.length) : Batch.Proof.cell ss k ⦃ a => alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice T) ws ⟨a⟩
      ⦃ r => Are C.good C.el r.val (w.drop (before C P t k.val)) ⦄ ⦄ := by
  have ls : ss.val.length = (order t).length := by simpa using congrArg List.length hs
  step as ⟨a, ea⟩
  have ea' : a.val = before C P t k.val := by
    have := congrArg (·[k.val]?) hs
    simpa [nats, ea, List.getElem?_eq_getElem (ls ▸ hk), hk] using this
  have := hw.length
  step as ⟨r, er⟩
  rw [er]; exact ea' ▸ hw.drop _
theorem small_at (x : Mem) (stars : Bool) (k : ℕ) {l : Line × List R} (h : l.1.slot ≠ none) : smallAt C P t x stars k l =
    (partsIn (C.on l.1) P x k l + if inSlot k l then ownRows C t x stars l else 0) + if inSlot k l then dotPlain (C.on l.1) x l else 0 := by
  obtain ⟨a, e⟩ := Option.ne_none_iff_exists'.1 h
  unfold smallAt smallIn ownRows dotPlain
  cases d : l.1.dot <;> by_cases i : inSlot k l <;> by_cases r : InRows t stars l.1 <;> simp_all [linearIn, inSlot]

theorem mem_smalls {w : List R} {l} : l ∈ smalls C P t w ↔ ∃ k < t.small.val.length, l = weighed C P t w k := by
  simp [smalls, eq_comm]
theorem side_of (L : Laws C P B) (ht : TestOk C P t) {c w stars a n} (h : Part C P t c
    (if t.blocks.val = [] then [] else (smalls C P t w).filter (inSlot a)) (claim C P t x w stars a x.points).xw (claim C P t x w stars a x.points).yw
    (claim C P t x w stars a x.points).z n) (hn : n < 2 ^ 33) (he : c.groups.entries.val.length < cap) :
    Side C P t 0 c (claim C P t x w stars a) ∧ (lastsIn t a ≠ [] → c.x.val ≠ []) := by
  have hc := cap_eq
  have last : lastsIn t a ≠ [] → c.x.val ≠ [] := fun k e => by
    have := h.values.1.length
    simp only [e, claim, List.length_append, List.length_map, List.length_nil] at this
    exact k (List.eq_nil_of_length_eq_zero (by omega))
  have b := h.rest.2.2.2
  have := Nat.mul_le_mul_right c.groups.entries.val.length L.pack.2.2
  refine ⟨⟨fun y m => ?_, ⟨by rw [h.values.1.length, h.values.2.1.length, h.rest.2.2.1], by omega, h.rest.2.1⟩,
    ⟨h.size.1, he, fun k => ?_, h.held.named⟩, by simp [h.rest.1], fun y => ⟨h.values.1.2.symm, h.values.2.1.2.symm, h.values.2.2.2.symm, ?_⟩⟩, last⟩
  · simp only [List.cons_append, List.mem_cons, List.mem_append, h.rest.1, List.not_mem_nil, or_false] at m
    rcases m with rfl | (m | m) | m
    exacts [h.values.2.2.1, h.values.1.1 y m, h.values.2.1.1 y m, h.held.weights.1 y m]
  · obtain ⟨l, m, e⟩ := h.size.2.1 k
    split at m
    · simp at m
    next b0 =>
    obtain ⟨m, sl⟩ := List.mem_filter.1 m
    obtain ⟨j, hj, rfl⟩ := mem_smalls.1 m
    refine ⟨⟨b0, .inl rfl⟩, last ?_⟩
    have := ht.lasts.2.2.1 b0 _ (order_mem (k := j) (by rw [order_length]; omega)) (.inr (.inl e))
    rwa [show (line P (order t)[j]!).slot.elim 0 (·.val) = a by simpa [inSlot, weighed] using sl] at this
  · simp only [h.rest.1, if_true]
    exact ⟨(h.held.lanes y).1.symm, (h.held.lanes y).2.symm⟩

theorem split_spec (W : Words64) (L : Laws C P B) (ht : TestOk C P t) (hs : Stands P s x) (hr : RowsThere P t x) {st τ i σ j}
    (g : Gives st τ i) (stars : Bool) (e : first C P t x stars τ i = some (σ, j)) (without : U64) :
    check.slots.split B P t s st without stars ⦃ r st' => Sides C P t 0 r.val σ ∧ Gives st' τ j ∧
      ((∃ c ∈ r.val, c.groups.entries.val ≠ []) ↔ t.blocks.val ≠ [] ∧ ∃ i ∈ nats t.small.val, (line P i).form.products.val ≠ []) ∧
      ∀ c ∈ r.val, c.x.val.length < 2 ^ 34 ⦄ := by
  have um := umax W
  have hc := cap_eq
  replace e := Option.map_eq_some_iff.1 e
  obtain ⟨⟨w, j'⟩, e, k⟩ := e
  obtain ⟨rfl, rfl⟩ : (List.range P.terms.slots.val).map (claim C P t x w stars) = σ ∧ j' = j := by simpa using k
  obtain ⟨-, -, wf⟩ := weights_facts L ht e
  have ol := order_length (t := t)
  have olt := order_lt ht
  have S : smalls C P t w = (List.range' 0 t.small.val.length).map (weighed C P t w) := by rw [smalls, List.range_eq_range']
  unfold check.slots.split
  refine spec_bind (weights_spec W L ht g e without) ?_
  rintro ⟨⟨ws, ss⟩, st'⟩ ⟨hw, hss, g'⟩
  simp only [alloc.vec.Vec.is_empty, bind_tc_ok, uncurry_apply_pair]
  refine spec_bind (room_spec W ht _) fun room lr => spec_bind (empty_spec L ht _ (by simpa using lr)) fun u0 h0 => ?_
  generalize ef : (decide ¬ t.blocks.val.isEmpty = true) = folded
  have hf : folded = true ↔ t.blocks.val ≠ [] := by simp [← ef]
  let here (k a : ℕ) := ((smalls C P t w).take k).filter (inSlot a)
  let G (k a : ℕ) := if folded then here k a else []
  let A (k a : ℕ) := if folded || stars then here k a else []
  let Z0 (k a : ℕ) := -(((smalls C P t w).take k).map fun l => partsIn (C.on l.1) P x a l + if inSlot a l then ownRows C t x stars l else 0).sum
  let n := t.small.val.length
  unfold check.slots.split_loop0
  refine spec_bind (index_loop _ (fun k (u : alloc.vec.Vec (check.Side T)) => Each C P t u.val (G k) (fun a => (A k a).flatMap (starLefts C x.points))
    (fun a => (A k a).flatMap (starRights C.toChecks x.points)) (Z0 k) (spent P t k)) (fun u => Each C P t u.val (G n)
    (fun a => (A n a).flatMap (starLefts C x.points)) (fun a => (A n a).flatMap (starRights C.toChecks x.points)) (Z0 n) (spent P t n)) _ _ _ (by simp)
    (h0.congr (fun a _ => by simp [G, A, Z0, here]) (by simp)) ?_ ?_) fun u1 h1 => ?_
  · intro k it it' u hk e hu
    have hk : k.val < t.small.val.length := by simpa using hk
    have ko : k.val < (order t).length := by omega
    have m := small_mem hk
    obtain ⟨s1, s2⟩ := slot_spec ht (order_mem ko)
    obtain ⟨w1, w2⟩ := wf _ ko
    have b := spent_lt ht ko.le (Nat.zero_le _)
    have lu := hu.1
    simp only [check.slots.split_loop0.body, e, bind_tc_ok]
    step as ⟨a, ea⟩
    have ea' : a.val = (order t)[k.val]! := by rw [order_small hk, ea]
    step with line_at a (ea' ▸ (ht.small _ m).1) as ⟨l, el⟩
    rw [ea'] at el
    subst el
    refine spec_bind (tail_spec hw hss k ko (by omega)) fun _ h => spec_bind h fun y hy => ?_
    have lw : (line P (order t)[k.val]!).dot = none → upto (line P (order t)[k.val]!).count.val C.pack ≤ y.val.length ∧
        Lowered C (line P (order t)[k.val]!) (w.drop (before C P t k.val)) := fun d => by
      rw [takes_small hk, d, Option.elim_none] at w1 w2
      exact ⟨by rw [hy.length, List.length_drop]; omega, fun g hg => by rw [getD_drop]; exact w2 g hg⟩
    simp only [lift, bind_tc_ok]
    step as ⟨c, back, ec, eb⟩
    refine spec_bind (own_small_spec W L ht hs hr m (ec ▸ hu.2 _ _) (by omega) hy lw folded stars hf) fun c' hc' => ?_
    simp only [alloc.vec.Vec.deref_mut, uncurry_apply_pair, eb]
    have h2 := hu.set (i := (core.option.Option.unwrap_or (line P (order t)[k.val]!).slot 0#usize).val) (G' := G (k.val + 1))
      (X' := fun a => (A (k.val + 1) a).flatMap (starLefts C x.points)) (Y' := fun a => (A (k.val + 1) a).flatMap (starRights C.toChecks x.points))
      (Z' := fun a => Z0 k.val a - if inSlot a (weighed C P t w k.val) then ownRows C t x stars (weighed C P t w k.val) else 0) (c := c')
      (m := spent P t (k.val + 1)) (by
        have hin : inSlot (core.option.Option.unwrap_or (line P (order t)[k.val]!).slot 0#usize).val (weighed C P t w k.val) = true := by
          rw [s1]; exact beq_self_eq_true _
        rw [spent_succ]
        simp only [G, A, here, S, filter_succ _ _ hk, zero_add, hin, if_true] at hc' ⊢
        convert hc' using 1 <;> cases folded <;> cases stars <;> simp only [Bool.false_eq_true, Bool.or_false, Bool.or_true, if_false, if_true,
          List.flatMap_append, List.flatMap_singleton, List.append_nil, weighed])
      (fun a ne => by
        have : ¬ inSlot a (weighed C P t w k.val) := fun h => ne (by rw [s1]; exact (beq_iff_eq.1 h).symm)
        simp only [G, A, here, S, filter_succ _ _ hk, zero_add, this, Bool.false_eq_true, if_false, List.append_nil, sub_zero, and_self])
      (by rw [spent_succ]; omega)
    refine spec_bind (add_parts_spec L ht hs hr m (u := (u.set _ c').slice) (by
      rw [← alloc.vec.Vec.set_val_eq] at h2; exact h2) hy lw) fun r h3 => (spec_ok _).2 ⟨_, rfl, h3.congr (fun a _ => ⟨rfl, rfl, rfl, ?_⟩) le_rfl⟩
    simp only [Z0, S, sum_succ _ _ hk, zero_add]
    exact (by intros; ring : ∀ a b c : R, -(a + (b + c)) = -a - c - b) _ _ _
  · intro it it' u e hu
    simp only [check.slots.split_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa using hu⟩
  let all (k a : ℕ) := ((wholes C P t w).take k).filter (inSlot a)
  let X1 (k a : ℕ) := (A n a).flatMap (starLefts C x.points) ++ (all k a).flatMap (lefts C.toChecks x.points)
  let Y1 (k a : ℕ) := (A n a).flatMap (starRights C.toChecks x.points) ++ (all k a).flatMap (rights C.toChecks x.points)
  let Z1 (k a : ℕ) := Z0 n a - (((wholes C P t w).take k).map (linearIn C.toChecks x a)).sum
  let m := t.whole.val.length
  unfold check.slots.split_loop1
  refine spec_bind (index_loop _ (fun k (u : alloc.vec.Vec (check.Side T)) => Each C P t u.val (G n) (X1 k) (Y1 k) (Z1 k) (spent P t (n + k)))
    (fun u => Each C P t u.val (G n) (X1 m) (Y1 m) (Z1 m) (spent P t (n + m))) _ _ _ (by simp)
    (h1.congr (fun a _ => by simp [X1, Y1, Z1, all]) (by simp)) ?_ ?_) fun u2 h2 => ?_
  · intro k it it' u hk e hu
    have hk : k.val < t.whole.val.length := by simpa using hk
    have ko : n + k.val < (order t).length := by omega
    have mw : (order t)[n + k.val]! ∈ nats t.whole.val := whole_mem hk
    obtain ⟨s1, s2⟩ := slot_spec ht (order_mem ko)
    obtain ⟨w1, -⟩ := wf _ ko
    have b := spent_lt ht (show n + k.val + 1 ≤ _ from ko) (Nat.zero_le _)
    rw [show takesAt C P t (n + k.val) = (line P (order t)[n + k.val]!).count.val from takes_whole ht L.unshifted.1 hk] at w1
    rw [← add_assoc]
    rw [spent_succ] at b ⊢
    simp only [check.slots.split_loop1.body, e, bind_tc_ok]
    step as ⟨a, ea⟩
    have ea' : a.val = (order t)[n + k.val]! := by rw [order_whole hk, ea]
    step with line_at a (ea' ▸ (ht.whole _ mw).1) as ⟨l, el⟩
    rw [ea'] at el
    subst el
    refine spec_bind (Usize.add_spec (by simp; omega)) fun a3 e3 => ?_
    have e3 : a3.val = n + k.val := by simpa using e3
    refine spec_bind (tail_spec hw hss a3 (e3 ▸ ko) (by rw [e3]; omega)) fun _ h => spec_bind h fun y hy => ?_
    rw [e3] at hy
    have lw : (line P (order t)[n + k.val]!).count.val ≤ y.val.length := by rw [hy.length, List.length_drop]; omega
    simp only [lift, bind_tc_ok, alloc.vec.Vec.deref_mut, uncurry_apply_pair]
    refine spec_bind (add_across_spec L ht hs hr mw (u := u.slice) hu hy lw) fun r h3 => ?_
    have lr : (core.option.Option.unwrap_or (line P (order t)[n + k.val]!).slot 0#usize).val < r.val.length := by rw [h3.1, s1]; exact s2
    refine spec_bind (alloc.vec.Vec.index_mut_usize_spec ⟨r⟩ _ lr) ?_
    rintro ⟨c, back⟩ ⟨ec, eb⟩
    refine spec_bind (own_whole_spec W L ht hs hr mw (ec ▸ h3.2 _ _) (by omega) hy lw) fun c' hc' => (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [eb, alloc.vec.Vec.set_val_eq]
    have hin : inSlot (core.option.Option.unwrap_or (line P (order t)[n + k.val]!).slot 0#usize).val (weighed C P t w (n + k.val)) = true := by
      rw [s1]; exact beq_self_eq_true _
    refine h3.set ?_ (fun a ne => ?_) (by omega)
    · refine Part.mono ?_ (Nat.add_le_add_left (Nat.le_add_right ..) _)
      have no : ¬ ((line P (order t)[n + k.val]!).slot = none ∧ (core.option.Option.unwrap_or (line P (order t)[n + k.val]!).slot 0#usize).val ≠ 0) := by
        rw [s1]; rintro ⟨e1, e2⟩; exact e2 (by rw [e1]; rfl)
      simp only [if_neg no, sub_zero, ← s1] at hc'
      simp only [X1, Y1, Z1, all, wholes, filter_succ _ _ hk, sum_succ _ _ hk, show t.small.val.length = n from rfl, hin, if_true,
        List.flatMap_append, List.flatMap_singleton, ← List.append_assoc, ← sub_sub] at hc' ⊢
      exact hc'
    have : ¬ inSlot a (weighed C P t w (n + k.val)) := fun h => ne (by rw [s1]; exact (beq_iff_eq.1 h).symm)
    simp only [X1, Y1, Z1, all, wholes, filter_succ _ _ hk, sum_succ _ _ hk, show t.small.val.length = n from rfl, this, Bool.false_eq_true, if_false,
      List.append_nil, ← sub_sub, true_and, sub_right_inj]
    rw [s1] at ne
    cases sl : (line P (order t)[n + k.val]!).slot with
    | none => rw [sl] at ne; exact (if_pos ⟨rfl, ne⟩).symm
    | some b =>
      rw [sl] at ne
      rw [if_neg (by simp)]
      simp only [linearIn, weighed, sl]; exact if_neg (Ne.symm ne)
  · intro it it' u e hu
    simp only [check.slots.split_loop1.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa using hu⟩
  let X2 (k a : ℕ) := X1 m a ++ (here k a).flatMap (dotLefts C.toChecks x.points)
  let Y2 (k a : ℕ) := Y1 m a ++ (here k a).flatMap (dotRights C.toChecks x.points)
  let Z2 (k a : ℕ) := Z1 m a - (((smalls C P t w).take k).map fun l => if inSlot a l then dotPlain (C.on l.1) x l else 0).sum
  unfold check.slots.split_loop2
  refine spec_bind (index_loop _ (fun k (u : alloc.vec.Vec (check.Side T)) => Each C P t u.val (G n) (X2 k) (Y2 k) (Z2 k) (spent P t (n + m) + dotted P t k))
    (fun u => Each C P t u.val (G n) (X2 n) (Y2 n) (Z2 n) (spent P t (n + m) + dotted P t n)) _ _ _ (by simp)
    (h2.congr (fun a _ => by simp [X2, Y2, Z2, here]) (by simp)) ?_ ?_) fun u3 h3 => ?_
  · intro k it it' u hk e hu
    have hk : k.val < t.small.val.length := by simpa using hk
    have ko : k.val < (order t).length := by omega
    have ms := small_mem hk
    obtain ⟨s1, s2⟩ := slot_spec ht (order_mem ko)
    obtain ⟨w1, -⟩ := wf _ ko
    have b := spent_lt ht (k := n + m) (by omega) ko.le
    have lu := hu.1
    simp only [check.slots.split_loop2.body, e, bind_tc_ok]
    step as ⟨a, ea⟩
    have ea' : a.val = (order t)[k.val]! := by rw [order_small hk, ea]
    step with line_at a (ea' ▸ (ht.small _ ms).1) as ⟨l, el⟩
    rw [ea'] at el
    subst el
    refine spec_bind (tail_spec hw hss k ko (by omega)) fun _ h => spec_bind h fun y hy => ?_
    simp only [lift, bind_tc_ok]
    step as ⟨c, back, ec, eb⟩
    refine spec_bind (add_dot_spec L ht hs hr ms (ec ▸ hu.2 _ _) (by omega) hy fun d ed => ?_) fun c' hc' => (spec_ok _).2 ⟨_, rfl, ?_⟩
    · rw [takes_small hk, Option.mem_def.1 ed, Option.elim_some] at w1
      rw [hy.length, List.length_drop]; omega
    rw [eb, alloc.vec.Vec.set_val_eq, dotted_succ, ← add_assoc]
    have hin : inSlot (core.option.Option.unwrap_or (line P (order t)[k.val]!).slot 0#usize).val (weighed C P t w k.val) = true := by
      rw [s1]; exact beq_self_eq_true _
    refine hu.set ?_ (fun a ne => ?_) (by omega)
    · simp only [X2, Y2, Z2, here, S, filter_succ _ _ hk, sum_succ _ _ hk, zero_add, hin, if_true, List.flatMap_append, List.flatMap_singleton,
        ← List.append_assoc, ← sub_sub] at hc' ⊢
      exact hc'
    have : ¬ inSlot a (weighed C P t w k.val) := fun h => ne (by rw [s1]; exact (beq_iff_eq.1 h).symm)
    simp only [X2, Y2, Z2, here, S, filter_succ _ _ hk, sum_succ _ _ hk, zero_add, this, Bool.false_eq_true, if_false, List.append_nil, add_zero, and_self]
  · intro it it' u e hu
    simp only [check.slots.split_loop2.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa using hu⟩
  have b := spent_lt ht (k := n + m) (j := n) (by omega) (by omega)
  simp only [lift, bind_tc_ok, alloc.vec.Vec.deref_mut, uncurry_apply_pair]
  refine spec_bind (add_lasts_spec W L ht hs hr (u := u3.slice) h3 (by omega) without) fun r ⟨eg, h4⟩ => (spec_ok _).2 ?_
  have ts : (smalls C P t w).take n = smalls C P t w := List.take_of_length_le (by simp [smalls, n])
  have tw : (wholes C P t w).take m = wholes C P t w := List.take_of_length_le (by simp [wholes, m])
  have b' := ht.size
  have h5 := h4.congr (G' := fun a => if t.blocks.val = [] then [] else (smalls C P t w).filter (inSlot a))
    (X' := fun a => (claim C P t x w stars a x.points).xw) (Y' := fun a => (claim C P t x w stars a x.points).yw)
    (Z' := fun a => (claim C P t x w stars a x.points).z) (fun a _ => by
      have z : (claim C P t x w stars a x.points).z = Z2 n a := by
        simp only [claim, Z2, Z1, Z0, ts, tw, List.sum_append]
        rw [List.map_congr_left fun l m => small_at x stars a (l := l) (by
          obtain ⟨j, hj, rfl⟩ := mem_smalls.1 m; exact (ht.small _ (small_mem hj)).2.2), List.sum_map_add]
        ring
      have eG : G n a = if t.blocks.val = [] then [] else (smalls C P t w).filter (inSlot a) := by
        simp only [G, here, ts, hf, ne_eq, ite_not]
      have eA : A n a = if t.blocks.val = [] ∧ ¬ stars then [] else (smalls C P t w).filter (inSlot a) := by
        simp only [A, here, ts, Bool.or_eq_true, hf]
        by_cases b0 : t.blocks.val = [] <;> cases stars <;> simp [b0]
      exact ⟨eG.symm, by simp only [claim, X2, X1, eA, here, all, ts, tw, List.append_assoc],
        by simp only [claim, Y2, Y1, eA, here, all, ts, tw, List.append_assoc], z⟩) le_rfl
  have lr := h5.1
  have side := fun a (ha : a < r.val.length) => side_of L ht (h5.2 a ha) (by omega) (by
    have := (h3.2 a (by rw [h3.1, ← lr]; exact ha)).rest.2.2.2
    have e := congrArg (·[a]?) eg
    simp only [List.getElem?_map, List.getElem?_eq_getElem ha, List.getElem?_eq_getElem (show a < u3.slice.val.length by rw [show u3.slice.val.length = _ from h3.1, ← lr]; exact ha),
      Option.map_some, Option.some.injEq] at e
    rw [e]; exact lt_of_le_of_lt (Nat.le_add_left ..) (this.trans_lt b))
  refine ⟨⟨lr, List.forall₂_iff_get.2 ⟨by simp [lr], fun a h1 h2 => by
    simp only [List.get_eq_getElem, List.getElem_map, List.getElem_range]; exact (side a h1).1⟩, fun a ma d ed => ?_⟩, g', ⟨?_, ?_⟩, fun c mc => ?_⟩
  · obtain ⟨ha, rfl⟩ := List.getElem?_eq_some_iff.1 ed
    exact (side _ ha).2 (List.ne_nil_of_mem (List.mem_filter.2 ⟨ma, by simp⟩))
  · rintro ⟨c, mc, k⟩
    obtain ⟨a, ha, rfl⟩ := List.getElem_of_mem mc
    obtain ⟨l, ml, e⟩ := (h5.2 a ha).size.2.1 k
    split at ml
    · simp at ml
    next b0 =>
    obtain ⟨j, hj, rfl⟩ := mem_smalls.1 (List.mem_filter.1 ml).1
    exact ⟨b0, _, small_mem hj, e⟩
  · rintro ⟨b0, i, mi, e⟩
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem mi
    have hj : j < t.small.val.length := by simpa using hj
    have ej : (nats t.small.val)[j] = (order t)[j]! := by rw [order_small hj]; simp [nats]
    have sl := (slot_spec ht (order_mem (k := j) (by omega))).2
    refine ⟨_, List.getElem_mem (lr ▸ sl), (h5.2 _ _).size.2.2 ⟨weighed C P t w j, ?_, by simpa [weighed, ← ej] using e⟩⟩
    simp only [if_neg b0]
    exact List.mem_filter.2 ⟨mem_smalls.2 ⟨j, hj, rfl⟩, by simp [inSlot, weighed]⟩
  · obtain ⟨a, ha, rfl⟩ := List.getElem_of_mem mc
    exact lt_of_le_of_lt (Nat.le_add_right ..) ((h5.2 a ha).rest.2.2.2.trans_lt (by omega))

end Refine.SeedEngineFirm.Slots
