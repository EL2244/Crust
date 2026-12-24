import Refine.Frazil.Proof.Coordinator.Fields
/-! # The parts of Commit and the batches that the coordinator keeps -/
noncomputable section
namespace Refine.Frazil.Desk.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust frazil Refine.SeedEngine.Proof Refine.Frazil.Proof Classical
open Refine.SeedEngine hiding sixFrom sixBytes unpackP IsSix
open frazil.profile (Profile)
open frazil.items (Order)
open frazil.key (Group)
open frazil.coordinator (Coordinator Schedule)
open seed_engine (Abort)
open seed_engine.relay (Relay)
open Common (Bytes Vec)
open Refine.SeedEngine.Large (P unpackP sixFrom sixBytes IsSix)
attribute [-step] Proof.late_spec Proof.signs_spec Proof.all_spec Proof.folds_spec Proof.small_spec Proof.slot_spec
attribute [-step] Proof.held_spec Proof.primes_spec Proof.modulus_spec Proof.lanes_spec Proof.stored_lanes_spec Proof.bundles_spec
attribute [-step] Proof.first_cell_spec Proof.arc_spec Proof.piece_spec Proof.panel_spec Proof.garblers_spec Proof.row_panel_spec
attribute [-step] Proof.in_slot_spec Proof.order_fits_spec Proof.sent_bytes_spec Proof.lane_weight_spec Proof.term_bytes_spec Proof.body_bytes_spec
attribute [local step] Proof.all_served Proof.folds_served Proof.small_served Proof.slot_served Proof.held_served Proof.primes_served
attribute [local step] Proof.modulus_served Proof.lanes_served Proof.bundles_served Proof.first_cell_served Proof.arc_served Proof.piece_served
attribute [local step] Proof.in_slot_served Proof.order_fits_served Proof.sent_bytes_on Proof.lane_weight_on Proof.term_bytes_on Proof.body_bytes_on
variable [X : Ext]

omit X in
theorem secondBytes_lt {p : Profile} (hp : Served p) (o : Order) (a j : ℕ) : secondBytes p o a j < 2 ^ 15 := by
  unfold secondBytes; split
  · norm_num
  · exact garbleBytes_lt ⟨hp, by assumption⟩ _ _ _
theorem table_bytes_spec (W : Words64) {p : Profile} (hp : Served p) (o : Order) (ho : Admits p o) (a j : Usize) (ha : a.val < 2 ^ 32)
    (hj : j.val < 32) : coordinator.table_bytes p o a j ⦃ r => r.val = secondBytes p o a.val j.val ⦄ := by
  unfold coordinator.table_bytes secondBytes
  step with three_spec as ⟨b, hb⟩
  split
  · rename_i c; simp [hb.1 c]
  · rename_i c
    have t : ¬ Three p := fun x => c (hb.2 x)
    rw [if_neg t]
    have := hp.sizes
    have : o.turn.val < 2 ^ 32 := by have := ho.2.2.2.2; rw [if_neg t] at this; omega
    exact garble_bytes_spec W ⟨hp, t⟩ _ _ _ this ha hj
theorem commit_bytes_spec (W : Words64) {p : Profile} (hp : Served p) (o : Order) (ho : Admits p o) (j : Usize) (hj : j.val < 32) :
    coordinator.commit_bytes p o j ⦃ r => (r.val[0]!).val = termsFrom p o.attempts.val j.val ∧
      (r.val[1]!).val = ∑ i ∈ Finset.range o.attempts.val, secondBytes p o i j.val ⦄ := by
  unfold coordinator.commit_bytes coordinator.commit_bytes_loop
  have hA : o.attempts.val ≤ 128 := ho.1
  refine spec_mono (index_loop _ (fun k (s : Std.Array Usize 2#usize) => (s.val[0]!).val = termsFrom p k j.val ∧
      (s.val[1]!).val = ∑ i ∈ Finset.range k, secondBytes p o i j.val) _ 0#usize o.attempts _ (by simp)
    ⟨by simp [termsFrom, Array.repeat], by simp [Array.repeat]⟩ ?_ ?_) (fun _ h => h)
  · rintro i it it' s hi e ⟨h1, h2⟩
    simp only [coordinator.commit_bytes_loop.body, e, bind_tc_ok]
    have hi' : i.val < 128 := by scalar_tac
    step with sent_bytes_on p i j W hp (by omega) hj as ⟨x, hx⟩
    have xl := commitBytes_lt hp i.val j.val
    have t0 : termsFrom p i.val j.val ≤ i.val * 2 ^ 13 := by
      unfold termsFrom; exact (Finset.sum_le_card_nsmul _ _ _ fun k _ => (commitBytes_lt hp k j.val).le).trans (by simp)
    have t1 : (∑ k ∈ Finset.range i.val, secondBytes p o k j.val) ≤ i.val * 2 ^ 15 :=
      (Finset.sum_le_card_nsmul _ _ _ fun k _ => (secondBytes_lt hp o k j.val).le).trans (by simp)
    have um := Take.usize_max W
    have sl : s.val.length = 2 := s.property
    step as ⟨y, hy⟩
    have yv : y.val = termsFrom p i.val j.val := by rw [hy, ← h1, getElem!_pos s.val 0 (by omega)]
    have : y.val + x.val ≤ Usize.max := by rw [yv, hx, um]; omega
    step as ⟨z, hz⟩
    step as ⟨s1, hs1⟩
    step with table_bytes_spec W hp o ho i j (by omega) hj as ⟨u, hu⟩
    have ul := secondBytes_lt hp o i.val j.val
    step as ⟨v, hv⟩
    have vv : v.val = ∑ k ∈ Finset.range i.val, secondBytes p o k j.val := by
      rw [hv, hs1]; simp only [Std.Array.set_val_eq]; rw [← h2, getElem!_pos s.val 1 (by omega)]; simp
    have : v.val + u.val ≤ Usize.max := by rw [vv, hu, um]; omega
    step as ⟨w, hw⟩
    step as ⟨s2, hs2⟩
    refine ⟨_, rfl, ?_, ?_⟩
    · rw [hs2, hs1]; simp only [Std.Array.set_val_eq]
      simp [hz, yv, hx, termsFrom, Finset.sum_range_succ]
    · rw [hs2]; simp only [Std.Array.set_val_eq]
      simp [hw, vv, hu, Finset.sum_range_succ]
  · rintro it it' s e ⟨h1, h2⟩
    simp only [coordinator.commit_bytes_loop.body, e, bind_tc_ok, spec_ok]
    exact ⟨s, rfl, h1, h2⟩

/-- The messages of Commit have the lengths of the batch. -/
def Laid (p : Profile) (o : Order) (m : List Bytes) : Prop := m.length = p.n.val ∧ ∀ j < p.n.val, m[j]!.length = tablesFrom p o o.attempts.val j
theorem starts_spec (W : Words64) {p : Profile} (hp : Served p) (o : Order) (ho : Admits p o) (m : Messages) :
    coordinator.starts p o m ⦃ r => match r with
      | none => ¬ Laid p o (owned m.val)
      | some at' => Laid p o (owned m.val) ∧ at'.val.length = p.n.val ∧
          ∀ j < p.n.val, nats (at'.val[j]!).val = [0, termsFrom p o.attempts.val j] ⦄ := by
  unfold coordinator.starts
  have sz := hp.sizes
  have um := Take.usize_max W
  dsimp only
  split
  · rename_i c
    simp only [spec_ok]
    rintro ⟨h1, -⟩
    simp only [owned, List.length_map] at h1
    simp only [bne_iff_ne, ne_eq] at c
    exact c (by scalar_tac)
  · rename_i c
    have ml : m.val.length = p.n.val := by scalar_tac
    have L := index_loop (fun x => coordinator.starts_loop.body p.form p.t p.n p.f p.slots p.panels p.digits p.row p.last p.level p.late p.seeds p.cheaters p.signers p.firm p.guards p.levers o m x.1 x.2.1 x.2.2)
      (fun k (x : alloc.vec.Vec (Std.Array Usize 2#usize) × Bool) => x.1.val.length = k ∧
        (∀ j < k, nats (x.1.val[j]!).val = [0, termsFrom p o.attempts.val j]) ∧
        (x.2 = true ↔ ∀ j < k, (m.val[j]!).val.length = tablesFrom p o o.attempts.val j))
      (fun (x : alloc.vec.Vec (Std.Array Usize 2#usize) × Bool) => x.1.val.length = p.n.val ∧
        (∀ j < p.n.val, nats (x.1.val[j]!).val = [0, termsFrom p o.attempts.val j]) ∧
        (x.2 = true ↔ ∀ j < p.n.val, (m.val[j]!).val.length = tablesFrom p o o.attempts.val j))
      0#usize p.n (alloc.vec.Vec.with_capacity _ p.n, true) (by simp) ⟨by simp, by simp, by simp⟩ ?_ ?_
    · unfold coordinator.starts_loop
      step with L as ⟨at', good, h1, h2, h3⟩
      have lay : Laid p o (owned m.val) ↔ good = true := by
        rw [h3]; unfold Laid
        simp only [owned, List.length_map, ml, true_and]
        refine forall_congr' fun j => imp_congr_right fun hj => ?_
        rw [getElem!_pos (List.map _ m.val) j (by simp [ml, hj]), getElem!_pos m.val j (by omega)]; simp [bytes]
      split
      · rename_i cg; simp only [spec_ok]; exact ⟨lay.2 cg, h1, h2⟩
      · rename_i cg; simp only [spec_ok]; exact fun x => cg (lay.1 x)
    · rintro i it it' ⟨out, good⟩ hi e ⟨h1, h2, h3⟩
      dsimp only at h1 h2 h3 ⊢
      simp only [coordinator.starts_loop.body, e, bind_tc_ok]
      have hi' : i.val < p.n.val := by scalar_tac
      step with commit_bytes_spec W hp o ho i (by omega) as ⟨by2, k0, k1⟩
      step as ⟨v, hv⟩
      step as ⟨a0, ha0⟩
      step as ⟨a1, ha1⟩
      have l2 : by2.val.length = 2 := by2.property
      have e0 : a0.val = termsFrom p o.attempts.val i.val := by rw [ha0, ← k0, getElem!_pos by2.val 0 (by omega)]
      have e1 : a1.val = ∑ k ∈ Finset.range o.attempts.val, secondBytes p o k i.val := by rw [ha1, ← k1, getElem!_pos by2.val 1 (by omega)]
      have bnd : a0.val + a1.val ≤ Usize.max := by
        have hA : o.attempts.val ≤ 128 := ho.1
        have t0 : termsFrom p o.attempts.val i.val ≤ o.attempts.val * 2 ^ 13 := by
          unfold termsFrom; exact (Finset.sum_le_card_nsmul _ _ _ fun k _ => (commitBytes_lt hp k i.val).le).trans (by simp)
        have t1 : (∑ k ∈ Finset.range o.attempts.val, secondBytes p o k i.val) ≤ o.attempts.val * 2 ^ 15 :=
          (Finset.sum_le_card_nsmul _ _ _ fun k _ => (secondBytes_lt hp o k i.val).le).trans (by simp)
        have := t0.trans (Nat.mul_le_mul_right _ hA)
        have := t1.trans (Nat.mul_le_mul_right _ hA)
        rw [e0, e1, um]; omega
      step as ⟨sum, hsum⟩
      step as ⟨b0, hb0⟩
      have f0 : b0.val = termsFrom p o.attempts.val i.val := by rw [hb0, ← e0, ha0]
      step as ⟨out', hout⟩
      have eqv : v.len = sum ↔ (m.val[i.val]!).val.length = tablesFrom p o o.attempts.val i.val := by
        rw [getElem!_pos m.val i.val (by omega), ← hv]
        have : tablesFrom p o o.attempts.val i.val = sum.val := by rw [hsum, e0, e1]; rfl
        rw [this]; constructor
        · intro e; have := congrArg UScalar.val e; simpa using this
        · intro e; scalar_tac
      refine ⟨_, rfl, by simp [hout, h1], fun j hj => ?_, ?_⟩
      · rw [hout]
        by_cases c : j < i.val
        · have := h2 j c
          rw [getElem!_pos out.val j (by omega)] at this
          rw [getElem!_pos (out.val ++ _) j (by simp; omega), List.getElem_append_left (by omega)]; exact this
        · have e' : j = i.val := by omega
          subst e'
          rw [getElem!_pos (out.val ++ _) i.val (by simp; omega), List.getElem_append_right (by omega)]
          simp [h1, Array.make, nats, f0]
      · simp only [Bool.and_eq_true, decide_eq_true_eq, h3, eqv]
        constructor
        · rintro ⟨a, b⟩ k hk
          by_cases c : k < i.val
          · exact a k c
          · have e' : k = i.val := by omega
            rw [e']; exact b
        · intro a
          exact ⟨fun k hk => a k (by omega), a i.val (by omega)⟩
    · rintro it it' ⟨out, good⟩ e ⟨h1, h2, h3⟩
      simp only [coordinator.starts_loop.body, e, bind_tc_ok, spec_ok]
      exact ⟨_, rfl, h1, h2, h3⟩

omit X in
theorem termsFrom_mono (p : Profile) {a a' : ℕ} (h : a ≤ a') (j : ℕ) : termsFrom p a j ≤ termsFrom p a' j :=
  Finset.sum_le_sum_of_subset (Finset.range_subset_range.2 h)
omit X in
theorem tablesFrom_mono (p : Profile) (o : Order) {a a' : ℕ} (h : a ≤ a') (j : ℕ) : tablesFrom p o a j ≤ tablesFrom p o a' j :=
  Nat.add_le_add_left (Finset.sum_le_sum_of_subset (Finset.range_subset_range.2 h)) _
/-- The part of each message for attempt a. -/
def termsOf (p : Profile) (a : ℕ) (m : List Bytes) : List Bytes := m.mapIdx fun j y => (y.drop (termsFrom p a j)).take (commitBytes p a j)
def tablesOf' (p : Profile) (o : Order) (a : ℕ) (m : List Bytes) : List Bytes :=
  m.mapIdx fun j y => (y.drop (tablesFrom p o a j)).take (secondBytes p o a j)
theorem next_parts_spec (W : Words64) {p : Profile} (hp : Served p) (o : Order) (ho : Admits p o) (a : Usize) (ha : a.val < o.attempts.val)
    (m : Messages) (hm : Laid p o (owned m.val)) (at' : Slice (Std.Array Usize 2#usize)) (hl : at'.val.length = p.n.val)
    (hat : ∀ j < p.n.val, nats (at'.val[j]!).val = [termsFrom p a.val j, tablesFrom p o a.val j]) :
    coordinator.next_parts p (o, a) m at' ⦃ r at'' => owned r.1.val = termsOf p a.val (owned m.val) ∧
      owned r.2.val = tablesOf' p o a.val (owned m.val) ∧ at''.val.length = p.n.val ∧
      ∀ j < p.n.val, nats (at''.val[j]!).val = [termsFrom p (a.val + 1) j, tablesFrom p o (a.val + 1) j] ⦄ := by
  unfold coordinator.next_parts coordinator.next_parts_loop
  have sz := hp.sizes
  have um := Take.usize_max W
  have hA : o.attempts.val ≤ 128 := ho.1
  obtain ⟨ml, mj⟩ := hm
  simp only [owned, List.length_map] at ml
  have mj' : ∀ j < p.n.val, (m.val[j]!).val.length = tablesFrom p o o.attempts.val j := fun j hj => by
    have := mj j hj; rw [getElem!_pos (owned m.val) j (by simp [owned, ml, hj])] at this
    rw [getElem!_pos m.val j (by omega)]; simpa [owned] using this
  have L := index_loop (fun x => coordinator.next_parts_loop.body p.form p.t p.n p.f p.slots p.panels p.digits p.row p.last p.level p.late p.seeds p.cheaters p.signers p.firm p.guards p.levers a m o
      x.1 x.2.1 x.2.2.1 x.2.2.2)
    (fun k (x : Slice (Std.Array Usize 2#usize) × alloc.vec.Vec (alloc.vec.Vec U8) × alloc.vec.Vec (alloc.vec.Vec U8)) =>
      x.1.val.length = p.n.val ∧
      (∀ j < p.n.val, nats (x.1.val[j]!).val = if j < k then [termsFrom p (a.val + 1) j, tablesFrom p o (a.val + 1) j]
        else [termsFrom p a.val j, tablesFrom p o a.val j]) ∧
      owned x.2.1.val = (termsOf p a.val (owned m.val)).take k ∧ owned x.2.2.val = (tablesOf' p o a.val (owned m.val)).take k)
    (fun (x : Slice (Std.Array Usize 2#usize) × alloc.vec.Vec (alloc.vec.Vec U8) × alloc.vec.Vec (alloc.vec.Vec U8)) =>
      owned x.2.1.val = termsOf p a.val (owned m.val) ∧ owned x.2.2.val = tablesOf' p o a.val (owned m.val) ∧ x.1.val.length = p.n.val ∧
      ∀ j < p.n.val, nats (x.1.val[j]!).val = [termsFrom p (a.val + 1) j, tablesFrom p o (a.val + 1) j])
    0#usize p.n (at', alloc.vec.Vec.with_capacity _ p.n, alloc.vec.Vec.with_capacity _ p.n) (by simp)
    ⟨hl, fun j hj => by rw [if_neg (by simp)]; exact hat j hj, by simp [owned], by simp [owned]⟩ ?_ ?_
  · step with L as ⟨at2, sums, tabs, h1, h2, h3, h4⟩
    exact ⟨h1, h2, h3, h4⟩
  · rintro i it it' ⟨at2, sums, tabs⟩ hi e ⟨h1, h2, h3, h4⟩
    dsimp only at h1 h2 h3 h4 ⊢
    simp only [coordinator.next_parts_loop.body, e, bind_tc_ok]
    have hi' : i.val < p.n.val := by scalar_tac
    step as ⟨a1, ha1⟩
    step as ⟨x, hx⟩
    step as ⟨a2, ha2⟩
    step as ⟨y, hy⟩
    have hn := h2 i.val hi'; rw [if_neg (by omega)] at hn
    have al : at2.val.length = p.n.val := h1
    rw [getElem!_pos at2.val i.val (by omega)] at hn
    have el : (at2.val[i.val]).val.length = 2 := (at2.val[i.val]).property
    rcases hq : (at2.val[i.val]).val with _ | ⟨u0, _ | ⟨u1, _ | _⟩⟩ <;> rw [hq] at el <;> simp at el
    rw [hq] at hn; simp only [nats, List.map_cons, List.map_nil, List.cons.injEq, and_true] at hn
    have xv : x.val = termsFrom p a.val i.val := by rw [hx, ha1]; simp [hq, hn.1]
    have yv : y.val = tablesFrom p o a.val i.val := by rw [hy, ha2]; simp [hq, hn.2]
    step with sent_bytes_on p a i W hp (by omega) (by omega) as ⟨first, hf⟩
    step with table_bytes_spec W hp o ho a i (by omega) (by omega) as ⟨second, hs⟩
    have t1 : termsFrom p (a.val + 1) i.val = termsFrom p a.val i.val + commitBytes p a.val i.val := by
      simp [termsFrom, Finset.sum_range_succ]
    have t2 : tablesFrom p o (a.val + 1) i.val = tablesFrom p o a.val i.val + secondBytes p o a.val i.val := by
      simp [tablesFrom, Finset.sum_range_succ]; omega
    have le1 := termsFrom_mono p (show a.val + 1 ≤ o.attempts.val by omega) i.val
    have le2 := tablesFrom_mono p o (show a.val + 1 ≤ o.attempts.val by omega) i.val
    have le3 : termsFrom p o.attempts.val i.val ≤ tablesFrom p o o.attempts.val i.val := Nat.le_add_right _ _
    have ml' := mj' i.val hi'
    step as ⟨v, hv⟩
    have vl : v.val.length = tablesFrom p o o.attempts.val i.val := by rw [hv, ← ml', getElem!_pos m.val i.val (by omega)]
    have b1 : x.val + first.val ≤ v.val.length := by rw [xv, hf, vl, ← t1]; omega
    have b2 : y.val + second.val ≤ v.val.length := by rw [yv, hs, vl, ← t2]; omega
    have c1 := commitBytes_lt hp a.val i.val
    have c2 := secondBytes_lt hp o a.val i.val
    step as ⟨i7, hi7⟩
    step as ⟨sl1, hsl1⟩
    step as ⟨v1, hv1⟩
    have sL : sums.val.length < Usize.max := by have := congrArg List.length h3; simp [owned] at this; rw [um]; omega
    have tL : tabs.val.length < Usize.max := by have := congrArg List.length h4; simp [owned] at this; rw [um]; omega
    step as ⟨sums1, hsums1⟩
    step as ⟨v2, hv2⟩
    step as ⟨i8, hi8⟩
    step as ⟨sl2, hsl2⟩
    step as ⟨v3, hv3⟩
    step as ⟨tabs1, htabs1⟩
    step as ⟨i9, hi9⟩
    step as ⟨i10, hi10⟩
    step as ⟨at3, hat3⟩
    have tk : ∀ (f : ℕ → Bytes → Bytes), ((owned m.val).mapIdx f).take (i.val + 1) =
        ((owned m.val).mapIdx f).take i.val ++ [f i.val (bytes v.val)] := by
      intro f
      rw [List.take_succ, List.getElem?_mapIdx, List.getElem?_eq_getElem (by simp [owned, ml]; omega : i.val < (owned m.val).length)]
      simp [owned, hv]
    refine ⟨_, rfl, by rw [hat3]; simp [h1], fun j hj => ?_, ?_, ?_⟩
    · rw [hat3, Slice.set_val_eq]
      by_cases c : j = i.val
      · subst c
        rw [getElem!_pos _ i.val (by simp [h1]; omega), List.getElem_set_self]
        simp [Array.make, nats, hi9, hi10, xv, hf, yv, hs, t1, t2]
      · rw [getElem!_pos _ j (by simp [h1]; omega), List.getElem_set_ne (Ne.symm c), ← getElem!_pos at2.val j (by omega), h2 j hj]
        by_cases d : j < i.val
        · rw [if_pos d, if_pos (by omega)]
        · rw [if_neg d, if_neg (by omega)]
    · rw [hsums1]
      rw [show owned (sums.val ++ [v1]) = owned sums.val ++ [bytes v1.val] by simp [owned], h3, termsOf, tk, hv1, hsl1, List.slice, hi7,
        Nat.add_sub_cancel_left, xv, hf]
      simp [bytes]
    · rw [htabs1]
      rw [show owned (tabs.val ++ [v3]) = owned tabs.val ++ [bytes v3.val] by simp [owned], h4, tablesOf', tk, hv3, hsl2, List.slice, hi8,
        Nat.add_sub_cancel_left, yv, hs, hv2, ← hv]
      simp [bytes]
  · rintro it it' ⟨at2, sums, tabs⟩ e ⟨h1, h2, h3, h4⟩
    dsimp only at h1 h2 h3 h4 ⊢
    simp only [coordinator.next_parts_loop.body, e, bind_tc_ok, spec_ok]
    refine ⟨_, rfl, ?_, ?_, h1, fun j hj => by rw [h2 j hj, if_pos hj]⟩
    · rw [h3, List.take_of_length_le (by simp [termsOf, owned, ml])]
    · rw [h4, List.take_of_length_le (by simp [tablesOf', owned, ml])]

omit X in
theorem name_all_spec (free : alloc.vec.Vec view.Name) (γ : Digest) (count : Usize) (h : free.val.length + count.val ≤ Usize.max) :
    coordinator.name_all free γ count ⦃ r => idents r = idents free ++ namesOf (bytes γ.val) count.val ⦄ := by
  unfold coordinator.name_all coordinator.name_all_loop
  refine index_loop _ (fun k (v : alloc.vec.Vec view.Name) => idents v = idents free ++ namesOf (bytes γ.val) k)
    _ 0#usize count free (by simp) (by simp [namesOf]) ?_ ?_
  · rintro i it it' v hi e h1
    simp only [coordinator.name_all_loop.body, e, bind_tc_ok]
    have vl : v.val.length = free.val.length + i.val := by have := congrArg List.length h1; simpa [idents, namesOf] using this
    step as ⟨v', hv'⟩
    refine ⟨_, rfl, ?_⟩
    simp only [idents] at h1 ⊢
    rw [hv', List.map_append, h1]
    simp [namesOf, List.range_succ, ident]
  · rintro it it' v e h1
    simp only [coordinator.name_all_loop.body, e, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, h1⟩
/-- What is kept of an attempt from its parts. -/
def keptFrom (g : Group) (x : Ident) (τ : ℕ) (sums tables : List Bytes) : Except Abort Held := do
  let y ← addParts g x.2 sums
  let L ← if Three g.profile then pure none else some <$> keepParts g.profile τ x.2 tables
  pure ⟨y.1, y.2, attemptDigest x (shownBytes y.2), L⟩
def TablesFit (p : Profile) (h : Held) : Prop := if Three p then h.tables = none else ∃ L ∈ h.tables, FitTables p L
theorem left_spec (W : Words64) {p : Profile} (hp : Served p) (τ a : Usize) (h1 : τ.val < 2 ^ 32) (h2 : a.val < 2 ^ 32) (parts : Messages) :
    coordinator.left p τ a parts ⦃ r => Matches (fun l L => l.map tablesOf = L ∧ (if Three p then L = none else ∃ T ∈ L, FitTables p T)) r
      (if Three p then pure none else some <$> keepParts p τ.val a.val (owned parts.val)) ⦄ := by
  unfold coordinator.left
  step with three_spec as ⟨b, hb⟩
  split
  · rename_i c; have t := hb.1 c; simp only [t, if_true, spec_ok, Matches]; exact ⟨rfl, rfl⟩
  · rename_i c
    have t : ¬ Three p := fun x => c (hb.2 x)
    simp only [if_neg t]
    step with garble_keep_spec W ⟨hp, t⟩ τ a parts h1 h2 as ⟨r, hr⟩
    rcases r with l | e <;> rcases hk : keepParts p τ.val a.val (owned parts.val) with L | e' <;> rw [hk] at hr <;>
      simp_all [Matches, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]

end Refine.Frazil.Desk.Proof



