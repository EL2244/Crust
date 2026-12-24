import Refine.SeedEngine.Proof.Relay.Base
/-! # The coordinator: cut places -/
noncomputable section
namespace Refine.SeedEngine.Batch.Proof.Relay
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Classical
open seed_engine.program hiding Ring Unit
open Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof.Codes
open Common (Bytes)

theorem set_get {T : Type} [Inhabited T] (l : List T) {i : ℕ} (x : T) (j : ℕ) (hi : i < l.length) :
    (l.set i x)[j]! = if j = i then x else l[j]! := by
  split
  · rename_i c; subst c; simp [List.getElem!_eq_getElem?_getD, List.getElem?_set_self hi]
  · rename_i c; simp [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm c)]

theorem add_cells_loop_spec (sum : Slice U32) (values : alloc.vec.Vec U32) (n : Usize) (hn : sum.val.length = n.val)
    (hl : values.val.length = n.val) (hb : ∀ i < n.val, (sum.val[i]!).val + (values.val[i]!).val < 2 ^ 32) :
    relay.add_cells_loop ⟨0#usize, n⟩ sum values ⦃ r => r.val.length = n.val ∧
      ∀ i < n.val, (r.val[i]!).val = (sum.val[i]!).val + (values.val[i]!).val ⦄ := by
  unfold relay.add_cells_loop
  refine index_loop _ (fun j (r : Slice U32) => r.val.length = n.val ∧
    ∀ i < n.val, (r.val[i]!).val = (sum.val[i]!).val + if i < j then (values.val[i]!).val else 0) _ _ _ _ (by simp) ⟨hn, by simp⟩ ?_ ?_
  · rintro i it it' r hi e ⟨h1, h2⟩
    simp only [relay.add_cells_loop.body, e, bind_tc_ok]
    step with cell_spec values i (by omega) as ⟨a, ha⟩
    step with Residue.slice_at_spec r i (by omega) as ⟨b, hb'⟩
    have e2 := h2 i.val hi
    have e3 := hb i.val hi
    rw [if_neg (lt_irrefl _), ← hb'] at e2
    rw [← ha] at e3
    have : b.val + a.val ≤ U32.max := by rw [U32.max_eq]; omega
    step as ⟨c, hc⟩
    have : i.val < r.length := by show _ < r.val.length; omega
    step as ⟨s, hs⟩
    refine ⟨_, rfl, by simp [hs, h1], fun j hj => ?_⟩
    rw [hs, Slice.set_val_eq, set_get _ _ _ (by omega)]
    split
    · rename_i c; subst c; rw [if_pos (by omega), hc, e2, ha]; omega
    · rename_i c; rw [h2 j hj]; simp [show j < i.val + 1 ↔ j < i.val by omega]
  · rintro it it' r e ⟨h1, h2⟩
    simp only [relay.add_cells_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h1, fun i hi => by rw [h2 i hi, if_pos hi]⟩

theorem add_cells_spec (W : Words64) (s : Step) (k : Cut) (sum : Slice U32) (voids : Slice U64) (a : Usize) (part : Slice U8)
    (hc : sum.val.length = s.count.val) (hcap : s.count.val < cap) (hg : 0 < k.group.val) (hb : k.bits.val ≤ 13)
    (hp : listBytes s k ≤ part.val.length) (hv : voids.val.length < 2 ^ 56)
    (ha : a.val + s.count.val / k.group.val ≤ 64 * voids.val.length)
    (hz : ∀ i < s.count.val / k.group.val, bit voids.val (a.val + i) = false) (hs : ∀ i < s.count.val, (sum.val[i]!).val < 2 ^ 31) :
    relay.add_cells sum voids a k part ⦃ r sum' voids' => (r = .Err .Malformed ∧ cellsOf s k (bytes part.val) = none) ∨
      ∃ y, r = .Ok () ∧ cellsOf s k (bytes part.val) = some y ∧ sum'.val.length = s.count.val ∧
        (∀ i < s.count.val, (sum'.val[i]!).val = (sum.val[i]!).val + y.2[i]! ∧ y.2[i]! < 2 ^ 13) ∧ voids'.val.length = voids.val.length ∧
        ∀ i, bit voids'.val i = if a.val ≤ i ∧ i < a.val + s.count.val / k.group.val then y.1.testBit (i - a.val) else bit voids.val i ⦄ := by
  have M := umax W
  have C := cap_eq
  have gl : s.count.val / k.group.val ≤ s.count.val := Nat.div_le_self _ _
  unfold relay.add_cells
  step as ⟨groups, h1⟩
  have h1 : groups.val = s.count.val / k.group.val := by rw [h1, ← hc]; simp
  step with bytes_spec W groups 1#usize (by omega) (by simp) as ⟨skip, h2⟩
  have h2 : skip.val = listBytes s k := by rw [h2, h1, listBytes]; simp
  have : skip.val ≤ part.length := by show _ ≤ part.val.length; omega
  step as ⟨u, u1, u2⟩
  step with take_bits_spec W u groups (by omega) as ⟨r, hr⟩
  have eu : bytes u.val = (bytes part.val).take (listBytes s k) := by rw [u1, ← h2, ← bytes_take]; simp [List.slice]
  rw [eu, h1] at hr
  rcases Take.cases hr with ⟨rfl, e⟩ | ⟨w, n, rfl, e, hw⟩
  · simp only [branch_err, bind_tc_ok, passed_on]
    exact (spec_ok _).2 (.inl ⟨rfl, by rw [cellsOf, e]; rfl⟩)
  simp only [branch_ok, bind_tc_ok]
  step as ⟨u', v1, v2⟩
  step with take_values_spec W u' sum.len k.bits (by simp; omega) (by omega) as ⟨r, hr⟩
  have eu : bytes u'.val = (bytes part.val).drop (listBytes s k) := by rw [v1, ← h2, ← bytes_drop]
  rw [eu, show sum.len.val = s.count.val by simp [hc]] at hr
  rcases Take.cases hr with ⟨rfl, e'⟩ | ⟨vals, l, rfl, e', hl⟩
  · simp only [branch_err, bind_tc_ok, passed_on]
    exact (spec_ok _).2 (.inl ⟨rfl, by rw [cellsOf, e, e']; rfl⟩)
  simp only [branch_ok, bind_tc_ok]
  have hl : nats vals.val = l := hl
  obtain ⟨w1, w2⟩ := hw
  obtain ⟨-, l1, l2, -⟩ := unpack_some e'
  have lt : ∀ i < s.count.val, l[i]! < 2 ^ 13 := fun i hi => by
    rw [getElem!_pos l i (by omega)]
    exact (l2 _ (List.getElem_mem _)).trans_le (Nat.pow_le_pow_right (by norm_num) hb)
  have ev : ∀ i : ℕ, (vals.val[i]!).val = l[i]! := fun i => by rw [← hl, Residue.nats_get]
  step with copy_bits_spec W voids (alloc.vec.Vec.deref w) a 0#usize groups hv (by rw [deref_val]; omega) (by omega)
    (by rw [deref_val]; simp; omega) (by rw [h1]; exact hz) as ⟨voids', y1, y2⟩
  step with add_cells_loop_spec sum vals sum.len (by simp) (by rw [← nats_length, hl, l1]; simp [hc]) (fun i hi => by
    have hi : i < s.count.val := by simpa [hc] using hi
    have := hs i hi
    have := lt i hi
    rw [ev]; omega) as ⟨sum', z1, z2⟩
  refine .inr ⟨(n, l), by rw [cellsOf, e, e']; rfl, by simpa [hc] using z1, fun i hi => ⟨?_, lt i hi⟩, y1, fun i => ?_⟩
  · rw [z2 i (by simpa [hc] using hi), ev]
  · rw [y2, h1, deref_val]
    simp [bit, w2]

theorem all_cells_spec (W : Words64) (s : Step) (k : Cut) (m : Messages) (parts : Slice (Usize × Usize)) (h : Sized s) (hk : s.kind = .Cut k)
    (hpk : s.packed = none) (ho : k.offset.val < 2 ^ 13) (hl : Lie m parts.val (sent s)) (hn : parts.val.length ≤ 32) :
    relay.all_cells s k m parts ⦃ r => (r = .Err .Malformed ∧ ((lifted m parts.val (sent s)).mapM fun x => cellsOf s k x.2) = none) ∨
      ∃ sum voids l, r = .Ok (sum, voids) ∧ ((lifted m parts.val (sent s)).mapM fun x => cellsOf s k x.2) = some l ∧
        l.length = parts.val.length ∧ sum.val.length = s.count.val ∧
        (∀ i < s.count.val, (sum.val[i]!).val = (l.map (·.2[i]!)).sum + k.offset.val + 2 ^ (k.bits.val - k.kept.val) / 2) ∧
        voids.val.length = (s.count.val / k.group.val * l.length + 63) / 64 ∧
        ∀ i, bit voids.val i = (decide (i < s.count.val / k.group.val * l.length) &&
          l[i / (s.count.val / k.group.val)]!.1.testBit (i % (s.count.val / k.group.val))) ⦄ := by
  have M := umax W
  have C := cap_eq
  have hcap := h.count
  obtain ⟨hg, hkb, hb⟩ := h.cut k hk
  have gl : s.count.val / k.group.val ≤ s.count.val := Nat.div_le_self _ _
  have es : sent s = listBytes s k + (s.count.val * k.bits.val + 7) / 8 := by simp [sent, size, hpk, hk, listBytes]
  have sl := h.sent_le
  have p13 : 2 ^ (k.bits.val - k.kept.val) ≤ 2 ^ 13 := Nat.pow_le_pow_right (by norm_num) (by omega)
  unfold relay.all_cells
  step as ⟨groups, h1⟩
  step with stepSent_spec W s h as ⟨len, h2⟩
  step as ⟨i, h3⟩
  step as ⟨i1, h4, _⟩
  have h4 : i1.val = 2 ^ (k.bits.val - k.kept.val) := by
    rw [h4, h3, Nat.shiftLeft_eq, one_mul, Nat.mod_eq_of_lt]
    simp [U32.size, U32.numBits]; omega
  step as ⟨i2, h5, _⟩
  have h5 : i2.val = 2 ^ (k.bits.val - k.kept.val) / 2 := by rw [h5, h4]; simp [Nat.shiftRight_eq_div_pow]
  have : k.offset.val + i2.val ≤ U32.max := by rw [U32.max_eq]; omega
  step as ⟨i3, h6⟩
  step with fromElem_spec core.clone.CloneU32 i3 rfl s.count as ⟨sum0, h7⟩
  have gn : groups.val * parts.val.length ≤ s.count.val * 32 := Nat.mul_le_mul (by omega) hn
  have : groups.val * parts.len.val ≤ Usize.max := by simp; omega
  step as ⟨i5, h8⟩
  have h8 : i5.val = groups.val * parts.val.length := by simpa using h8
  step as ⟨i6, h9⟩
  step with fromElem_spec core.clone.CloneU64 0#u64 rfl i6 as ⟨voids0, h10⟩
  have h9 : i6.val = (groups.val * parts.val.length + 63) / 64 := by rw [h9, h8]; simp
  rw [← h1]
  have ll : (lifted m parts.val (sent s)).length = parts.val.length := by simp [lifted]
  unfold relay.all_cells_loop
  refine span_loop stepsSize _ (fun n (x : alloc.vec.Vec U32 × alloc.vec.Vec U64) => ∃ l : List (ℕ × List ℕ),
    (((lifted m parts.val (sent s)).take n).mapM fun x => cellsOf s k x.2) = some l ∧ l.length = n ∧ x.1.val.length = s.count.val ∧
      (∀ i < s.count.val, (x.1.val[i]!).val = (l.map (·.2[i]!)).sum + i3.val ∧ (l.map (·.2[i]!)).sum ≤ n * 2 ^ 13) ∧
      x.2.val.length = i6.val ∧ ∀ i, bit x.2.val i = (decide (i < groups.val * n) && l[i / groups.val]!.1.testBit (i % groups.val)))
    _ _ _ _ ⟨[], rfl, rfl, by simp [h7], fun i hi => by simp [h7, hi], by simp [h10], fun i => ?_⟩ ?_ ?_
  · rw [bit_eq, h10, Residue.replicate_zero rfl]; simp
  · rintro j it it' ⟨sum, voids⟩ - hj e ⟨l, g1, g2, g3, g4, g5, g6⟩
    dsimp only at g3 g4 g5 g6
    have hj : j.val < parts.val.length := by simpa using hj
    obtain ⟨q1, q2⟩ := hl _ (List.getElem_mem hj)
    have gj : groups.val * (j.val + 1) ≤ groups.val * parts.val.length := Nat.mul_le_mul_left _ hj
    rw [Nat.mul_succ] at gj
    simp only [relay.all_cells_loop.body, e, bind_tc_ok]
    step as ⟨r0, a0, hx⟩
    step as ⟨r1, a1, hx'⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (hx.trans hx'.symm)
    rw [← hx] at q1 q2
    dsimp only at q1 q2 ⊢
    simp only [alloc.vec.Vec.deref_mut, lift, bind_tc_ok]
    have : j.val * groups.val ≤ Usize.max := by rw [Nat.mul_comm]; omega
    step as ⟨i4, e4⟩
    rw [Nat.mul_comm] at e4
    step as ⟨v, hv⟩
    rw [owned_at q1, bytes_length, ← hv] at q2
    have := v.property
    step as ⟨i7, e7⟩
    step with range_spec v a0 i7 (len := sent s) (by omega) q2 as ⟨u, u1, u2⟩
    have eu : bytes u.val = ((lifted m parts.val (sent s))[j.val]'(by omega)).2 := by
      simp only [lifted, List.getElem_map, ← hx, owned_at q1, u1, hv]
    step with add_cells_spec W s k sum.slice voids.slice i4 u g3 hcap hg hb (by omega) (by show voids.val.length < _; omega)
      (by show _ ≤ 64 * voids.val.length; omega) (fun i hi => by
        show bit voids.val _ = false
        rw [g6, decide_eq_false (by omega), Bool.false_and])
      (fun i hi => by
        obtain ⟨b1, b2⟩ := g4 i hi
        have : j.val * 2 ^ 13 ≤ 32 * 2 ^ 13 := Nat.mul_le_mul_right _ (by omega)
        show (sum.val[i]!).val < _
        omega) as ⟨r, sum', voids', hr⟩
    rcases hr with ⟨rfl, e'⟩ | ⟨y, rfl, e', z1, z2, z3, z4⟩
    · simp only [branch_err, bind_tc_ok, passed_on]
      refine (spec_ok _).2 (.inr ⟨_, rfl, .inl ⟨rfl, Take.mapM_none _ _ (List.getElem_mem (n := j.val) (by omega)) ?_⟩⟩)
      rw [← eu, e']
    · simp only [branch_ok, bind_tc_ok]
      refine (spec_ok _).2 (.inl ⟨_, rfl, l ++ [y], mapM_take_succ (by omega) g1 (by rw [← eu, e']), by simp [g2], z1, fun i hi => ?_,
        z3.trans g5, fun i => ?_⟩)
      · obtain ⟨b1, b2⟩ := g4 i hi
        obtain ⟨b3, b4⟩ := z2 i hi
        have b3 : (sum'.val[i]!).val = (sum.val[i]!).val + y.2[i]! := b3
        simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
        refine ⟨?_, by rw [Nat.succ_mul]; omega⟩
        show (sum'.val[i]!).val = _
        omega
      · have z4 : bit voids'.val i = if i4.val ≤ i ∧ i < i4.val + groups.val then y.1.testBit (i - i4.val) else bit voids.val i :=
          h1 ▸ z4 i
        show bit voids'.val i = _
        rw [z4, e4, Nat.mul_succ]
        split
        · rename_i c
          have pos : 0 < groups.val := by omega
          have d : i / groups.val = j.val := by
            rw [Nat.div_eq_iff pos, Nat.mul_comm]; omega
          have md := Nat.div_add_mod i groups.val
          rw [d] at md
          rw [decide_eq_true c.2, Bool.true_and, d, ← g2, List.getElem!_eq_getElem?_getD, List.getElem?_concat_length, g2,
            show i % groups.val = i - groups.val * j.val by omega]
          rfl
        · rename_i c
          rw [g6]
          by_cases d : i < groups.val * j.val
          · have : i / groups.val < l.length := by rw [g2]; exact Nat.div_lt_of_lt_mul d
            rw [decide_eq_true d, decide_eq_true (by omega), List.getElem!_eq_getElem?_getD, List.getElem!_eq_getElem?_getD,
              List.getElem?_append_left this]
          · rw [decide_eq_false d, decide_eq_false (by omega), Bool.false_and, Bool.false_and]
  · rintro it it' ⟨sum, voids⟩ e ⟨l, g1, g2, g3, g4, g5, g6⟩
    simp only [relay.all_cells_loop.body, e, bind_tc_ok]
    have mx : max (0#usize).val parts.len.val = parts.val.length := by simp
    rw [mx] at g1 g2 g6
    rw [List.take_of_length_le ll.le] at g1
    refine (spec_ok _).2 ⟨_, rfl, .inr ⟨sum, voids, l, rfl, g1, g2, g3, fun i hi => ?_, by rw [g2, ← h9]; exact g5, fun i => by rw [g2]; exact g6 i⟩⟩
    have := (g4 i hi).1
    dsimp only at this
    omega

theorem round_cells_spec (sum : Slice U32) (k : Cut) (hkb : k.kept.val ≤ k.bits.val) (hb : k.bits.val ≤ 13) :
    relay.round_cells sum k ⦃ r => r.val.length = sum.val.length ∧
      ∀ i < sum.val.length, (r.val[i]!).val = (sum.val[i]!).val / 2 ^ (k.bits.val - k.kept.val) % 2 ^ k.kept.val ⦄ := by
  have p13 : 2 ^ k.kept.val ≤ 2 ^ 13 := Nat.pow_le_pow_right (by norm_num) (by omega)
  have p0 := Nat.two_pow_pos k.kept.val
  unfold relay.round_cells relay.round_cells_loop
  refine index_loop _ (fun j (r : Slice U32) => r.val.length = sum.val.length ∧ ∀ i < sum.val.length, (r.val[i]!).val =
    if i < j then (sum.val[i]!).val / 2 ^ (k.bits.val - k.kept.val) % 2 ^ k.kept.val else (sum.val[i]!).val) _ _ _ _ (by simp)
    ⟨rfl, by simp⟩ ?_ ?_
  · rintro i it it' r hi e ⟨h1, h2⟩
    have hi : i.val < sum.val.length := by simpa using hi
    simp only [relay.round_cells_loop.body, e, bind_tc_ok]
    step with Residue.slice_at_spec r i (by omega) as ⟨a, ha⟩
    step as ⟨i2, e2⟩
    step as ⟨i3, e3, _⟩
    step as ⟨i4, e4, _⟩
    have e4 : i4.val = 2 ^ k.kept.val := by
      rw [e4, Nat.shiftLeft_eq, one_mul, Nat.mod_eq_of_lt]
      simp [U32.size, U32.numBits]; omega
    step as ⟨i5, e5⟩
    simp only [lift, bind_tc_ok]
    have : i.val < r.length := by show _ < r.val.length; omega
    step as ⟨s, hs⟩
    refine ⟨_, rfl, by simp [hs, h1], fun j hj => ?_⟩
    rw [hs, Slice.set_val_eq, set_get _ _ _ (by omega)]
    split
    · rename_i c; subst c
      have := h2 i.val hi
      rw [if_neg (lt_irrefl _), ← ha] at this
      rw [if_pos (by omega), UScalar.val_and, e3, e5, e4, e2, this, Nat.shiftRight_eq_div_pow]
      exact Nat.and_two_pow_sub_one_eq_mod _ _
    · rename_i c; rw [h2 j hj]; simp [show j < i.val + 1 ↔ j < i.val by omega]
  · rintro it it' r e ⟨h1, h2⟩
    simp only [relay.round_cells_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h1, fun i hi => by rw [h2 i hi, if_pos (by simpa using hi)]⟩

theorem pass_one_spec (W : Words64) (m replies : Messages) (len j a n : Usize) {t : ℕ} {R : ℕ → Bytes} (hn : n.val = t)
    (hj : j.val < m.val.length) (ha : a.val + len.val ≤ (owned m.val)[j.val]!.length) (hl : len.val < 2 ^ 62)
    (hR : owned replies.val = (List.range t).map R) (hb : ∀ v < t, (R v).length < 2 ^ 62) :
    relay.pass_lists_loop0_loop0 ⟨0#usize, n⟩ m len replies j a ⦃ r => owned r.val = (List.range t).map fun v =>
      R v ++ if j.val ≠ v then piece (owned m.val)[j.val]! a.val len.val else [] ⦄ := by
  have M := umax W
  rw [owned_at hj, bytes_length] at ha
  rw [owned_at hj]
  unfold relay.pass_lists_loop0_loop0
  refine index_loop _ (fun i (r : Messages) => owned r.val = (List.range t).map fun v =>
    R v ++ if j.val ≠ v ∧ v < i then piece (bytes m.val[j.val].val) a.val len.val else []) _ _ _ _ (by simp) (by simpa using hR) ?_ ?_
  · rintro v it it' r hv e I
    rw [hn] at hv
    have lo : r.val.length = t := by simpa using congrArg List.length I
    simp only [relay.pass_lists_loop0_loop0.body, e, bind_tc_ok]
    show WP.spec (if (v != j) = true then _ else _) _
    split
    · rename_i c
      have c : j.val ≠ v.val := fun d => by simp [nums, d] at c
      step as ⟨x, back, x1, x2⟩
      have ex : bytes x.val = R v.val := by rw [x1]; simpa using map_at _ I v.val (by omega)
      have lx : x.val.length = (R v.val).length := by rw [← ex, bytes_length]
      step as ⟨y, hy⟩
      subst hy
      have := m.val[j.val].property
      step as ⟨i, hi⟩
      step with range_spec _ a i hi ha as ⟨u, u1, u2⟩
      have := hb v.val hv
      step with extend_spec x u (by omega) as ⟨z, hz⟩
      refine ⟨_, rfl, ?_⟩
      have := map_set (fun s : alloc.vec.Vec U8 => bytes s.val) I v.val z
      rw [hz, bytes_append, ex, u1] at this
      simp only [x2, owned, Slice.set_val_eq, this]
      refine List.map_congr_left fun w _ => ?_
      by_cases d : w = v.val
      · subst d; simp [c]
      · simp [Function.update_of_ne d, show w < v.val + 1 ↔ w < v.val by omega]
    · rename_i c
      have c : v.val = j.val := by simpa [nums] using c
      refine (spec_ok _).2 ⟨_, rfl, I.trans (List.map_congr_left fun w _ => ?_)⟩
      rw [if_congr (show j.val ≠ w ∧ w < v.val ↔ j.val ≠ w ∧ w < v.val + 1 by omega) rfl rfl]
  · rintro it it' r e I
    simp only [relay.pass_lists_loop0_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, I.trans (List.map_congr_left fun w hw => by simp [hn, List.mem_range.1 hw])⟩

theorem pass_lists_spec (W : Words64) (m replies : Messages) (parts : Slice (Usize × Usize)) (len : Usize) (chain : mldsa.keccak.Xof)
    {r t : ℕ} {g e : Bytes} {R : ℕ → Bytes} (hl : Lie m parts.val len.val) (hn : parts.val.length ≤ 32) (hs : len.val < 2 ^ 46)
    (hc : Chains chain r g e) (hR : owned replies.val = (List.range t).map R) (hb : ∀ v < t, (R v).length < 2 ^ 46) :
    relay.pass_lists m parts len chain replies ⦃ x y => Chains x r g (e ++ (lifted m parts.val len.val).flatMap (·.2)) ∧
      owned y.val = (List.range t).map fun v => R v ++ ((lifted m parts.val len.val).filter (·.1 ≠ v)).flatMap (·.2) ⦄ := by
  have M := umax W
  have ll : (lifted m parts.val len.val).length = parts.val.length := by simp [lifted]
  unfold relay.pass_lists relay.pass_lists_loop0
  refine index_loop _ (fun n (x : mldsa.keccak.Xof × Messages) => Chains x.1 r g (e ++ ((lifted m parts.val len.val).take n).flatMap (·.2)) ∧
    (owned x.2.val = (List.range t).map fun v => R v ++ (((lifted m parts.val len.val).take n).filter (·.1 ≠ v)).flatMap (·.2)) ∧
    ∀ v, ((((lifted m parts.val len.val).take n).filter (·.1 ≠ v)).flatMap (·.2)).length ≤ n * len.val) _ _ _ _ (by simp)
    ⟨by simpa using hc, by simpa using hR, by simp⟩ ?_ ?_
  · rintro j it it' ⟨ch, out⟩ hj n ⟨I1, I2, I3⟩
    dsimp only at I1 I2
    have hj : j.val < parts.val.length := by simpa using hj
    obtain ⟨q1, q2⟩ := hl _ (List.getElem_mem hj)
    simp only [relay.pass_lists_loop0.body, n, bind_tc_ok]
    step as ⟨r0, a0, hx⟩
    step as ⟨r1, a1, hx'⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (hx.trans hx'.symm)
    rw [← hx] at q1 q2
    dsimp only at q1 q2 ⊢
    have et : (lifted m parts.val len.val).take (j.val + 1) =
        (lifted m parts.val len.val).take j.val ++ [(r0.val, piece (owned m.val)[r0.val]! a0.val len.val)] := by
      rw [List.take_add_one, List.getElem?_eq_getElem (by omega)]
      simp only [lifted, List.getElem_map, ← hx, Option.toList_some]
    have q3 := q2
    step as ⟨v, hv⟩
    rw [owned_at q1, bytes_length, ← hv] at q3
    have := v.property
    step as ⟨i, hi⟩
    step with range_spec v a0 i hi q3 as ⟨u, u1, u2⟩
    rw [hv, ← owned_at q1] at u1
    step with Chains.absorb I1 u as ⟨ch', hch⟩
    have jl : j.val * len.val ≤ 32 * 2 ^ 46 := Nat.mul_le_mul (by omega) hs.le
    step with pass_one_spec W m out len r0 a0 out.len (t := t) (by simpa using congrArg List.length I2) q1 q2 (by omega) I2 (fun v hv => by
      have := hb v hv
      have := I3 v
      rw [List.length_append]; omega) as ⟨out', ho⟩
    refine ⟨_, rfl, by rw [et, List.flatMap_append, ← List.append_assoc, List.flatMap_singleton, ← u1]; exact hch, ?_, fun v => ?_⟩
    · rw [ho, et]
      refine List.map_congr_left fun w _ => ?_
      by_cases d : r0.val = w <;> simp [List.filter_append, d]
    · have := I3 v
      have := piece_length q2
      rw [et, List.filter_append, List.flatMap_append, List.length_append, Nat.succ_mul]
      refine Nat.add_le_add (I3 v) ?_
      generalize piece (owned m.val)[r0.val]! a0.val len.val = z at this
      by_cases d : r0.val = v <;> simp [d, this]
  · rintro it it' ⟨ch, out⟩ n ⟨I1, I2, -⟩
    simp only [relay.pass_lists_loop0.body, n, bind_tc_ok]
    rw [show parts.len.val = (lifted m parts.val len.val).length by simp [ll], List.take_length] at I1 I2
    exact (spec_ok _).2 ⟨_, rfl, I1, I2⟩

theorem cut_reply_spec (W : Words64) {P : Plan} (h : Framed P) {p : ℕ} (hp : p < P.steps.val.length) {k : Cut} (hk : (step P p).kind = .Cut k)
    (m : Messages) (parts : Slice (Usize × Usize)) (round : relay.Round) (publics : Slice store.Data)
    {r t : ℕ} {g e : Bytes} {R : ℕ → Bytes} {x : ℕ → Vec}
    (hl : Lie m parts.val (sent (step P p))) (hn : parts.val.length = (members (step P p).senders.val).card)
    (hc : Chains round.chain r g e) (hR : owned round.replies.val = (List.range t).map R) (hb : ∀ v < t, (R v).length < 2 ^ 46)
    (hx : Shows P publics.val x) :
    relay.cut_reply (step P p) k m parts round publics ⦃ out round' publics' =>
      (out = .Err .Malformed ∧ cutAnswer (step P p) k (lifted m parts.val (sent (step P p))) = none ∧ publics' = publics) ∨
      ∃ a b, out = .Ok b ∧ cutAnswer (step P p) k (lifted m parts.val (sent (step P p))) = some a ∧ bytes b.val = a.sum ∧
        round'.at = round.at ∧ round'.opened = round.opened ∧ round'.parts = round.parts ∧ Chains round'.chain r g (e ++ a.lists.flatMap (·.2)) ∧
        owned round'.replies.val = (List.range t).map (fun v => R v ++ (a.lists.filter (·.1 ≠ v)).flatMap (·.2)) ∧
        Shows P publics'.val (a.keep x) ⦄ := by
  have M := umax W
  have C := cap_eq
  have hs := h.sized hp
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, hpub, -, hpk, -, hcut⟩ := h.steps p hp
  generalize step P p = s at *
  rw [hk] at hcut
  obtain ⟨hring, -, -, hg, -, -, hkb, hb13, ho, u, hu, hvoid⟩ := hcut
  have hpk : s.packed = none := by
    cases e : s.packed with
    | none => rfl
    | some z => have := (hpk z e).2.2.2.2.2; simp [hk] at this
  have hcap := hs.count
  have gl : s.count.val / k.group.val ≤ s.count.val := Nat.div_le_self _ _
  have es : sent s = listBytes s k + (s.count.val * k.bits.val + 7) / 8 := by simp [sent, size, hpk, hk, listBytes]
  have n32 : parts.val.length ≤ 32 := hn ▸ members_le _
  unfold relay.cut_reply
  step with all_cells_spec W s k m parts hs hk hpk ho hl n32 as ⟨res0, hr⟩
  rcases hr with ⟨rfl, e0⟩ | ⟨sum, voids, l, rfl, e0, g1, g2, g3, g4, g5⟩
  · simp only [branch_err, bind_tc_ok, passed_on]
    exact (spec_ok _).2 (.inl ⟨rfl, by rw [cutAnswer, e0]; rfl, rfl⟩)
  simp only [branch_ok, bind_tc_ok, alloc.vec.Vec.deref_mut, lift]
  step as ⟨groups, h1⟩
  step with bytes_spec W groups 1#usize (by omega) (by simp) as ⟨len, h2⟩
  have h2 : len.val = listBytes s k := by rw [h2, h1, listBytes]; simp
  step with round_cells_spec sum.slice k hkb hb13 as ⟨vals, v1, v2⟩
  have v1 : vals.val.length = s.count.val := v1.trans g2
  have ev : nats vals.val = (List.range s.count.val).map fun a => rounded k (l.map (·.2[a]!)).sum := by
    refine List.ext_getElem (by simp [v1]) fun i i1 i2 => ?_
    have hi : i < s.count.val := by simpa using i2
    have := v2 i (by show i < sum.val.length; omega)
    rw [getElem!_pos vals.val i (by omega)] at this
    have e3 : (sum.slice.val[i]!).val = _ := g3 i hi
    simp only [nats, List.getElem_map, List.getElem_range, this, e3, rounded]
  have lt : ∀ y ∈ vals.val, y.val < 2 ^ k.kept.val := fun y hy => by
    have : y.val ∈ nats vals.val := List.mem_map_of_mem hy
    rw [ev] at this
    obtain ⟨i, -, e⟩ := List.mem_map.1 this
    rw [← e]
    exact Nat.mod_lt _ (Nat.two_pow_pos _)
  have el : lifted m parts.val len.val = (lifted m parts.val (sent s)).map fun x => (x.1, x.2.take (listBytes s k)) := by
    simp only [lifted, List.map_map]
    refine List.map_congr_left fun z _ => ?_
    simp only [Function.comp, piece, List.take_take, h2, show min (listBytes s k) (sent s) = listBytes s k by omega]
  step with pass_lists_spec W m round.replies.slice parts len round.chain (fun z hz => by have := hl z hz; exact ⟨this.1, by omega⟩) n32
    (by rw [h2, listBytes]; omega) hc hR hb as ⟨ch, out, o1, o2⟩
  step with put_values_spec W (alloc.vec.Vec.new U8) (alloc.vec.Vec.deref ⟨vals⟩) k.kept (by simp) (by simp; omega) (by omega)
    (by simpa using lt) as ⟨b, hb'⟩
  step with keep_spec publics s.voids (.Words voids) (v := Vec.k ((List.range (s.count.val / k.group.val * l.length)).map fun a =>
      bitK (l[a / (s.count.val / k.group.val)]!.1.testBit (a % (s.count.val / k.group.val))))) hx (fun z hz => by
    obtain rfl : z = u := Option.some.inj ((Option.mem_def.1 hz).symm.trans hu)
    obtain ⟨w1, w2, w3, w4⟩ := hvoid
    rw [w2, w3, ← hn, ← g1]
    refine ⟨⟨w1, w4⟩, rfl, by rw [g4, one_mul], fun c hc i hi _ => ?_, List.map_congr_left fun i hi => ?_⟩
    · obtain rfl : c = 0 := by omega
      rw [g5, decide_eq_false (by omega), Bool.false_and]
    · simp [g5, List.mem_range.1 hi]) as ⟨pub1, k1⟩
  step with keep_spec pub1 s.public (.Residues ⟨vals⟩) (v := residuesOf ((List.range s.count.val).map fun a =>
      rounded k (l.map (·.2[a]!)).sum)) k1 (fun z hz => by
    obtain ⟨⟨w1, w2, w3, w4⟩, -⟩ := hpub z hz
    rw [w2, w3, hring, residuesOf_eq, ← ev]
    have p13 : 2 ^ k.kept.val ≤ 2 ^ 13 := Nat.pow_le_pow_right (by norm_num) (by omega)
    exact ⟨⟨w1, w4⟩, rfl, v1, fun y hy => (lt y hy).trans (p13.trans_lt (by norm_num)), by simp [nats, res]⟩) as ⟨pub2, k2⟩
  rw [el] at o1 o2
  have hb' : bytes b.val = pack k.kept.val (nats vals.val) := by simpa using hb'
  rw [ev] at hb'
  have ea : cutAnswer s k (lifted m parts.val (sent s)) = some ⟨s,
      (lifted m parts.val (sent s)).map fun x => (x.1, x.2.take (listBytes s k)),
      pack k.kept.val ((List.range s.count.val).map fun a => rounded k (l.map (·.2[a]!)).sum),
      put s.public (residuesOf ((List.range s.count.val).map fun a => rounded k (l.map (·.2[a]!)).sum)) ∘
        put s.voids (.k ((List.range (s.count.val / k.group.val * l.length)).map fun a =>
          bitK (l[a / (s.count.val / k.group.val)]!.1.testBit (a % (s.count.val / k.group.val)))))⟩ := by
    rw [cutAnswer, e0, Option.map_some]
  exact .inr ⟨_, b, rfl, ea, hb', o1, o2, k2⟩

end Refine.SeedEngine.Batch.Proof.Relay
