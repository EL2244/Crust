import NistP.Small.Aeneas.Extra.BatchBase
import NistP.Small.Aeneas.Extra.Groups
/-! # The sum of a group of claims -/
namespace NistP.Small.Aeneas
variable [Routines]
open _root_.Aeneas _root_.Aeneas.Std Result WP fastp NistP.SmallBase Finset Batch Expect.Batch
variable {C : Curve} {K : Kit C} {L : Usize} {p : curve.public.Plan} {words : Slice U64}

theorem Kitted.batch (k : Kitted K L p words) {i} (hi : i < 12) (h6 : i ≠ 6) {j : Usize} (hj : j.val = 7 + [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 7].getD i 0) :
    Performs C K.D K.X (system.Field.run K.f) K.free (50 + i) ∧ j.val < 34 ∧ (K.D.run (50 + i)).prog = K.D.extras.getD j.val [] ∧ (K.D.run (50 + i)).prog ≠ [] := by
  have e : (K.D.run (50 + i)).prog = K.D.extras.getD j.val [] := by
    have : (K.D.run (50 + i)).prog = K.D.batches.getD ([0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 7].getD i 0) [] := by interval_cases i <;> rfl
    rw [hj, this, Dump.batches]; split <;> interval_cases i <;> first | exact absurd rfl h6 | simp [List.getD_eq_getElem?_getD, List.getElem?_take, List.getElem?_set]
  refine ⟨k.further.runs _ (by interval_cases i <;> decide), by rw [hj]; interval_cases i <;> decide, e, e ▸ (k.filled _ ?_).resolve_right ?_⟩ <;> rw [hj] <;> interval_cases i <;> first | exact absurd rfl h6 | simp

theorem step_by' {j m} {Q : machine.Memory → Prop}
    (h : ∀ (t : Slice U64) (a b out : Slice U8), out.length = 0 → curve.public.Plan.run p words j m t (a, b) out ⦃ y => Q y.2.1 ⦄) : curve.public.Plan.step p words j m ⦃ Q ⦄ := by
  unfold curve.public.Plan.step
  simp only [Std.lift, bind_tc_ok, uncurry_apply_pair, Array.to_slice_mut]
  exact spec_bind (h _ _ _ _ rfl) fun ⟨_, _, _⟩ hy => by simpa using hy

theorem opened (k : Kitted K L p words) {m} (hc : Constant K.D m K.free) {j : Usize} (hj : j.val = 9) :
    curve.public.Plan.step p words j m ⦃ y => Flagged K y 0 1 ∧ El K y (tight K.D) 4 1 ∧ El K y (tight K.D) 5 1 ⦄ := by
  obtain ⟨o, a, b, c⟩ := k.batch (i := 2) (by decide) (by decide) hj
  refine step_by' fun t x y out ho => spec_mono (batch_items k.fine k.plan o a b c (bef := []) (aft := Dump.both ++ [.element 12 1 30, .element 13 1 31, .element 4 (tight K.D) 0, .element 5 (tight K.D) 0]) (kp := []) (more := [])
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ (fun _ => []) hc (Nat.zero_le _) (Nat.zero_le _) ho nofun nofun fun h => by cases h []) ?_
  rintro ⟨_, m', o'⟩ ⟨l, -, c', v, ⟨u0, _, rfl, e0, u1, _, rfl, e1, u2, _, rfl, e2, u3, _, rfl, e3, u4, _, rfl, e4, u5, _, rfl, e5, rfl⟩, s⟩
  have no : o'.val = [] := List.length_eq_zero_iff.1 (l.trans ho)
  have s : _ = _ := s
  simp only [no, bl, shown, List.map_nil, List.nil_append, Batch.listed, List.flatMap_cons, List.flatMap_nil, List.cons_append, List.cons.injEq, and_true, (ZMod.val_injective _).eq_iff] at s
  obtain ⟨-, rfl, rfl, rfl, rfl, rfl, rfl⟩ := s
  exact ⟨⟨c', e0, e1, e2, e3⟩, e4, e5⟩

theorem closed (k : Kitted K L p words) {m off met v E} (h : Flagged K m off met) (s : Summed K m v E) {j : Usize} (hj : j.val = 18) :
    curve.public.Plan.step p words j m ⦃ y => Constant K.D y K.free ∧ Summed K y v E ∧ slotOf y 17 = off.val ∧ slotOf y 18 = met.val ⦄ := by
  obtain ⟨o, a, b, c⟩ := k.batch (i := 10) (by decide) (by decide) hj
  refine step_by' fun t x y out ho => spec_mono (batch_items k.fine k.plan o a b c (bef := [.element 12 1 30, .element 13 1 31]) (aft := [.number 0, .number 1]) (kp := Dump.both ++ summed K.D) (more := [])
    ⟨rfl, rfl, rfl, (List.append_nil _).symm, rfl, (List.append_nil _).trans (List.append_nil _), rfl⟩ (fun i => if i = 30 then [off.val] else [met.val]) h.constant (Nat.zero_le _) (Nat.zero_le _) ho
    (by simpa [In] using ⟨h.off, h.met⟩) nofun fun h => by cases h [] (off, met) ⟨rfl, rfl⟩) ?_
  rintro ⟨_, m', o'⟩ ⟨l, kp, c', v, ⟨_, rfl, _, rfl, rfl⟩, q⟩
  have no : o'.val = [] := List.length_eq_zero_iff.1 (l.trans ho)
  have q := q (off, met) ⟨rfl, rfl⟩
  simp only [no, bl, shown, List.map_nil, List.nil_append, Batch.listed, List.flatMap_cons, List.flatMap_nil, List.cons_append, List.cons.injEq, and_true] at q
  have el {c e u} (he : e ∈ [2, 3, 4, 5]) (x : El K m c e u) : El K m' c e u := kp.el (fun z hz => by
    simp only [Dump.both, summed, Dump.result, List.take, List.cons_append, List.nil_append, List.flatMap_cons, List.mem_append, Dump.cells]; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> simp [hz]) x
  exact ⟨c', ⟨el (by simp) s.1, el (by simp) s.2.1, el (by simp) s.2.2.1, el (by simp) s.2.2.2⟩, q.2.1, q.2.2⟩

theorem widened_lt (m) : curve.public.widened m ⦃ r => r.val < 16 ⦄ := by
  unfold curve.public.widened machine.WIDE
  have l := m.property
  step*

theorem Flagged.same {m m' off met} (k : Kitted K L p words) (h : Flagged K m off met) (c : Constant K.D m' K.free) (s : ∀ e < 600, e ∈ [0, 1, 12, 13] → ∀ c ∈ K.D.form.element e, m'.val[c]? = m.val[c]?) : Flagged K m' off met :=
  ⟨c, Same.el (s 0 (by decide) (by decide)) (fun _ => id) h.zero, Same.el (s 1 (by decide) (by decide)) (fun _ => id) h.one, Same.el (s 12 (by decide) (by decide)) (fun _ => id) h.off, Same.el (s 13 (by decide) (by decide)) (fun _ => id) h.met⟩

theorem side_either (k : Kitted K L p words) : curve.public.side p.f ⦃ r => r.val = side K.D.consts ∧ (r.val = 3 ∨ r.val = 4) ⦄ := by
  have b : p.f.bits.val = C.bits := by rw [k.plan.field, k.fine.bits]; exact (k.good.ok.of false).bits
  unfold curve.public.side
  step as ⟨r, hr⟩
  rw [hr, b, side, show K.D.consts.bits = C.bits from (k.good.ok.of false).bits]
  rcases k.curve with ⟨h, -⟩ | ⟨h, -⟩ <;> simp [h]
theorem band_either (k : Kitted K L p words) : curve.public.band p.f ⦃ r => r.val = strip K.D.consts ∧ (r.val = 96 ∨ r.val = 88) ⦄ := by
  have b : p.f.bits.val = C.bits := by rw [k.plan.field, k.fine.bits]; exact (k.good.ok.of false).bits
  unfold curve.public.band
  rw [strip, stripOf, show K.D.consts.bits = C.bits from (k.good.ok.of false).bits, ← b]
  split <;> rename_i h <;> simp [UScalar.eq_equiv] at h <;> simp [h]

/-- What sum leaves -/
def Left (K : Kit C) (claims : Slice (curve.public.Claim L)) (random : Slice (Std.Array U8 16#usize)) (m : machine.Memory) : Prop := Constant K.D m K.free ∧ ∃ v E, Summed K m v E ∧
  (slotOf m 17 ≠ 0 → ∃ a ∈ claims.val, ¬ True' C a) ∧ (slotOf m 17 = 0 → slotOf m 18 ≠ 0 → ∃ S : C.Point, Arrived (C.G + S) E v ∧ (S = 0 → Weighted C claims.val (numbersOf random.val)) ∧ (S ≠ 0 → ∃ a ∈ claims.val, ¬ True' C a))

theorem sum_spec (k : Kitted K L p words) (w : Weighs K L p words) (t : Tables K L p words) (b : Bands K L p words) {m} {room start : Slice U64} {claims : Slice (curve.public.Claim L)} {random q}
    (hc : Constant K.D m K.free) (lr : 33792 ≤ room.length) (lc : claims.length ≤ 83) (ln : random.length = claims.length) (ls : K.D.form.entry ≤ start.length) (hq : Roomed K start.val 0 q) (oq : Over 1 (2 • C.G) q) :
    curve.public.Plan.sum p words m room start claims random ⦃ y => y.2.2.length = room.length ∧ match y.1 with
      | .Ok _ => Left K claims random y.2.1
      | .Err _ => ∃ a ∈ claims.val, ¬ True' C a ⦄ := by
  have ko := k.good.ok.of false
  have sz : L.val ≤ 66 := by rw [k.size]; rcases k.curve with h | h <;> omega
  unfold curve.public.Plan.sum
  simp only [Std.lift, bind_tc_ok, uncurry_apply_pair, Array.to_slice_mut]
  refine spec_bind (w m claims random _ hc lc ln (by simp)) fun ⟨r, m1, s1⟩ ⟨l1, h⟩ => ?_
  cases r with
  | Err _ => simpa [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] using h
  | Ok th =>
  obtain ⟨c1, c, x, half, bs, td, sg, hh, eh⟩ := h
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, uncurry_apply_pair]
  refine spec_bind (side_either k) fun g ⟨eg, g34⟩ => ?_
  step as ⟨i, hi⟩
  refine spec_bind (band_either k) fun bd ⟨eb, b98⟩ => ?_
  have lm := m1.property
  have : bd.val ≠ 0 := by omega
  step as ⟨n, hn⟩; step as ⟨pc, hp⟩; step as ⟨a, ha⟩
  refine spec_bind (widened_lt m1) fun wd hw => ?_
  step as ⟨d, hd⟩
  have few := td.few
  have ea : th.rows.val + d.val = c.all := by rw [td.rows, Case.all, td.count]; scalar_tac
  step as ⟨all, hall⟩; step as ⟨a', ha'⟩; step as ⟨m2, h2⟩
  have wl : (~~~a &&& wd).val < 16 := by rw [UScalar.val_and]; exact Nat.and_lt_two_pow _ (n := 4) hw
  have c2 : Constant K.D m2 K.free := by simpa only [Nat.div_eq_of_lt wl, Nat.or_self] using (c1.add k.fine hp ha' rfl h2).1
  refine spec_bind (show curve.public.OPEN ⦃ r => r.val = 9 ⦄ by unfold curve.public.OPEN; step*) fun j hj => spec_bind (opened k c2 hj) fun m3 ⟨h3, e4, e5⟩ => ?_
  refine spec_bind (div_ceil_spec all g (by omega)) fun nt hnt => ?_
  refine spec_bind (t m3 room claims th c x nt g all td h3 e4 e5 lr eg (hall.trans ea) (by rw [hnt, hall, ea])) fun ⟨m4, room1⟩ ⟨l4, off, met, tab, h4, e4, e5, st, on, tt⟩ => ?_
  have lm := m4.property
  refine spec_bind (show machine.DIGITS_AT ⦃ r => r.val = 250 ⦄ by unfold machine.DIGITS_AT machine.SLOT machine.SLOTS; step*) fun da hda => ?_
  step as ⟨m5, h5⟩
  have o5 : Only 250 251 m4 m5 := fun z hz => by rw [h5]; simp [hda, List.getElem?_set_ne (show 250 ≠ z by omega)]
  have z5 : m5.val[250]! = 0#u64 := by rw [h5]; simp [hda, show 250 < m4.val.length by scalar_tac]
  simp only [comb.RESULT, comb.Run.elem, comb.run, bind_tc_ok, uncurry_apply_pair, bind_assoc]
  step as ⟨i2, e2⟩; step as ⟨i3, e3⟩
  rw [k.plan.field]
  refine spec_bind (k.rooms.pick ⟨i2, 1#usize⟩ ⟨i3, 1#usize⟩ 1#usize m5 start [q] (.inl rfl) rfl rfl (by simp) (by simp [e2, e3]) (by simp [e3]) (by simpa using ls) (by simpa using hq)) fun m6 ⟨p6, k6, r6⟩ => ?_
  have p6 := p6 0 (by simp) (by rw [show 250 + 0 / 4 = 250 from rfl, z5]; simp)
  simp only [e2, e3, Nat.zero_div, Nat.add_zero, z5, Nat.reduceAdd, show (0#u64 : U64).val = 0 from rfl, Nat.zero_mod, Ops.entry, List.getD_cons_zero, zero_ne_one, if_false] at p6 r6
  have keep (e) (he : e < 600) (h : e < 2 ∨ 4 ≤ e) : Same (K.D.form.element e) m4 m6 := fun z hz => (r6 e he (by simp; omega) z hz).trans (o5 z (.inr (le_trans (by decide) (k.apart e he z hz).1)))
  have h6 : Flagged K m6 off met := h4.same k (h4.constant.of k.fine.constants fun z hz => (k6 z (by omega)).trans (o5 z (.inl (by omega)))) fun e he h => keep e he (by simp at h; omega)
  have s6 : Summed K m6 q 1 := ⟨K.X.rep_mono k.le.1 p6.1, p6.2, by simpa using (keep 4 (by decide) (by decide)).el (fun _ => id) e4, by simpa using (keep 5 (by decide) (by decide)).el (fun _ => id) e5⟩
  obtain rfl : pc = 119#usize := UScalar.eq_of_val_eq hp
  rw [← k.plan.field]
  refine spec_bind (b m6 room1 _ c (Batch.bitsOf K.D.consts c (drawnOf random) half) tab off met _ q n th.rows all _ few (by simpa [Array.from_slice, show s1.val.length = 168 from sg.1] using sg) st (l4 ▸ lr) h6 s6 oq wl td.rows (hall.trans ea) (by rw [hn, hi, eb, k.size]))
    fun m7 ⟨met', E, v, h7, s7, sum⟩ => ?_
  refine spec_bind (show curve.public.CLOSE ⦃ r => r.val = 18 ⦄ by unfold curve.public.CLOSE curve.public.TABLES; simp only [bind_assoc]; step*) fun j hj => spec_bind (closed k h7 s7 hj) fun m8 ⟨c8, s8, t0, t1⟩ => (spec_ok _).2 ⟨l4, c8, v, E, s8, ?_⟩
  have src (i q) (h : q = 0 ∨ q = 2) : c.source i (q + 1) = c.source i q + 1 := by unfold Case.source; rcases h with rfl | rfl <;> split <;> rfl
  have iff (i) (hi : i < claims.val.length) : True' C claims.val[i] ↔ ∃ A B : C.Point, Formed c x i A B ∧ defect c x i A B = 0 :=
    Batch.claim_iff ⟨src i 0 (.inl rfl), src i 2 (.inr rfl)⟩ fun q hq => (td.numbers i hi q hq).symm
  have cn : c.count = claims.val.length := td.count
  simp only [t0, t1, ne_eq, ZMod.val_eq_zero]
  refine ⟨fun o0 => by_contra fun h => o0 (on.2 fun q _ => teeth_named bs (fun i hi => ?_) q), fun o0 m0 => ?_⟩
  · obtain ⟨A, B, f, -⟩ := (iff i (cn ▸ hi)).1 (by_contra fun c => h ⟨_, List.getElem_mem _, c⟩)
    exact ⟨A, B, f⟩
  choose! T hT using on.1 o0
  have le : 7 * c.all ≤ teeth K.D.consts c := by unfold teeth; rw [← eg]; rcases g34 with h | h <;> rw [h] <;> omega
  have rows : c.rows ≤ c.all ∧ c.count ≤ 7 * (c.all - c.rows) := by unfold Case.all; omega
  have o := (sum m0).2 T (tt T hT (sum m0).1)
  rw [columns_sum ko bs hh eh fun q h => hT q (by omega)] at o
  have fm (i) (hi : i < c.count) : Formed c x i (T (c.keyOf i)) (T (7 * c.rows + i)) := by
    have a := hT (7 * c.rows + i) (by omega)
    rw [Case.tooth, if_pos (by omega), Nat.add_sub_cancel_left] at a
    exact ⟨(tooth_key bs hi).2 ▸ hT _ (by have := (tooth_key bs hi).1; omega), a, (td.ranged i hi).2⟩
  refine ⟨_, o, fun s0 => ⟨fun i => T (c.keyOf i), fun i => T (7 * c.rows + i), fun i hi => ?_, ?_⟩, fun s0 => by_contra fun h => s0 (sum_eq_zero fun i hi => ?_)⟩
  · have := fm i (cn ▸ hi)
    simpa only [Formed, Batch.At, Names, ← src i 0 (.inl rfl), ← src i 2 (.inr rfl), td.numbers i hi, Nat.reduceAdd, Nat.reduceLT, Nat.ofNat_pos, Nat.one_lt_ofNat] using this
  · rw [← s0, cn, sum_range, strip, show K.D.consts.bits = C.bits from ko.bits]
    refine sum_congr rfl fun i _ => ?_
    have : i.val < random.val.length := by have : random.val.length = claims.val.length := ln; omega
    simp only [defect, td.numbers i i.2, Nat.reduceLT, numbersOf, drawnOf, List.getElem?_eq_getElem this, Option.map_some, Option.getD_some, Fin.getElem_fin]
  · have hi := mem_range.1 hi
    obtain ⟨A, B, f, d⟩ := (iff i (cn ▸ hi)).1 (by_contra fun c => h ⟨_, List.getElem_mem _, c⟩)
    rw [(fm i hi).1.unique f.1, (fm i hi).2.1.unique f.2.1, d, zsmul_zero]

end NistP.Small.Aeneas
