import NistP.Small.Aeneas.Glue.Windows
/-! # ECDH by another method -/
namespace NistP.Small.Aeneas
variable [Routines]
open _root_.Aeneas _root_.Aeneas.Std Result WP fastp NistP.SmallBase
open Isa (W)
variable {C : Curve} {K : Kit C} {L : Usize}
set_option maxHeartbeats 400000

omit [Routines] in
theorem copy_slot (m : machine.Memory) (a : Usize) {i} (ha : a.val = 10 * i) (hi : i < 28) (s : Slice U64) (ls : s.val.length = 9) :
    modulus.put m.to_slice a s ⦃ v => slotOf (m.from_slice v) i = num s.val ∧ Only (10 * i) (10 * i + 9) m (m.from_slice v) ⦄ := by
  have lm : m.val.length = 7704 := m.property
  step as ⟨v, hv⟩
  simp only [Array.val_to_slice, Slice.length, ls, ha] at hv
  have lv : v.val.length = 7704 := by simp [hv, ls]; omega
  have vv : (m.from_slice v).val = m.val.take (10 * i) ++ s.val ++ m.val.drop (10 * i + 9) := by rw [Array.from_slice_val _ _ (by simpa using lv), hv]
  have l1 : (m.val.take (10 * i)).length = 10 * i := by simp; omega
  refine ⟨?_, fun c hc => ?_⟩
  · unfold slotOf num
    refine congrArg number (List.ext_getElem (by simp [words, number9, wl, ls]) fun j h1 h2 => ?_)
    have j9 : j < s.val.length := by simpa [wl] using h2
    simp only [words, number9, Small.slot, wl, vv, List.getD_eq_getElem?_getD, List.getElem_map, List.getElem_range', List.getElem?_map, one_mul]
    rw [List.append_assoc, List.getElem?_append_right (by omega), l1, Nat.add_sub_cancel_left, List.getElem?_append_left j9, List.getElem?_eq_getElem j9]; rfl
  · rw [vv]; rcases hc with hc | hc
    · rw [List.append_assoc, List.getElem?_append_left (by omega), List.getElem?_take_of_lt hc]
    · rw [List.getElem?_append_right (by rw [List.length_append]; omega), List.getElem?_drop, List.length_append]; congr 1; omega

/-- The tables, the scale and the numbers that ECDH takes under a method. -/
def Windowed' (K : Kit C) (P : C.Point) (m : machine.Memory) (t0 t : List U64) : Prop := ∃ (Z : C.F) (l : List (C.F × C.F)), Z ≠ 0 ∧ l.length = 32 ∧
  List.Forall₂ (fun x q => Over Z (K.D.consts.chain.entry P x.1 x.2) q) (Expect.windowPlaces K.D.consts) l ∧ Done K.swap 2 t0 ((Expect.windowPlaces K.D.consts).zip l) t ∧
  El K m 1 10 (Z ^ 2) ∧ El K m 1 11 (Z ^ 3) ∧ slotOf m 18 = K.D.consts.extra 0 ∧ slotOf m 23 = K.D.consts.extra 1 ∧ slotOf m 24 = K.D.consts.extra 2

theorem window_point (g : K.Good) (f : Fine K) (fc : fineComb K.D) (fw : fineWindows K.D) (z : K.D.method ≠ 0) (t3 : K.D.has 3 = false) {c : curve.Curve L} (r : Made K c) (p : comb.Program) {shape : Usize} (hs : shape.val = 2)
    (tb : Slice U64) (ht : 704 ≤ tb.length) (point : Std.Array Nine 2#usize) {x y : Nine} (hp : point.val = [x, y]) seed :
    curve.Curve.comb_of c p shape tb point seed true ⦃ u => Constant K.D u.2.1.m K.free ∧ u.2.2.length = tb.length ∧
      match u.1 with
      | .Ok _ => num x.val < C.p ∧ num y.val < C.p ∧ ∃ P, IsAff P (num x.val : C.F) (num y.val) ∧ Windowed' K P u.2.1.m tb.val u.2.2.val
      | .Err _ => ¬ (num x.val < C.p ∧ num y.val < C.p ∧ ∃ P : C.Point, IsAff P (num x.val : C.F) (num y.val)) ⦄ := by
  unfold curve.Curve.comb_of
  apply spec_bind (memory_spec f r.params p)
  rintro ⟨m, back⟩ ⟨hm, rfl : back = _⟩
  simp only [Std.uncurry]
  rw [if_neg (by unfold curve.BARE_POINT; intro z; rw [z] at hs; simp at hs)]
  apply spec_bind (enter_spec g f r.ready hm point hp seed)
  rintro ⟨_ | _, m5⟩ ⟨c5, q⟩ <;>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual, bind_tc_ok, core.convert.FromSame.from, Std.uncurry] at c5 q ⊢
  swap; · exact (spec_ok _).2 ⟨c5, rfl, q⟩
  obtain ⟨lt1, lt2, ⟨P, hP⟩, m4, e0, j, hj, c4, s16, s17, s19, fe, fl, e5⟩ := q
  have oc := on_curve g f r.ready hj e0 c4 (s16 ▸ lt1) (s17 ▸ lt2) s19
  rw [e5, spec_ok, s16, s17] at oc
  obtain ⟨-, b5, k5, -, σ, η, τ, H, pl, en⟩ := oc
  obtain ⟨sa, sb, sc, sd', es, -, -, hc, -⟩ := r.params.shapes
  have s4' : shape.val < 4 := by omega
  step as ⟨s, e⟩
  have sh : Shaped K.D 2 1 s := by simp only [e, es, hs]; exact hc
  have fo : fineOnce K.D := of_decide_eq_true (Bool.and_eq_true_iff.1 fc).1
  obtain ⟨a, win, pre⟩ := (if_neg z).mp r.windows
  have fq := fw
  obtain ⟨-, -, -, -, l27, ne, -, e22, -, -, b1000, -, -, ex⟩ := fq
  have room : a + 27 < c.programs.val.length := by
    have := pre.length_le; have := List.length_pos_iff.2 ne; simp [nl, l27] at *; omega
  have w (i : Usize) (hi : i.val < 2) : c.windows.index_usize i ⦃ v => v.val = [a + 27, K.D.tabled].getD i.val 0 ⦄ := by
    have := c.windows.property
    refine spec_mono (Array.index_usize_spec c.windows i (by scalar_tac)) fun v hv => ?_
    rw [← win, hv, List.getD_eq_getElem _ _ (by simp; omega), List.getElem_map]
  rw [sh.once, r.params.field]
  simp only [beq_self_eq_true, if_true]
  refine spec_bind (w 0#usize (by decide)) fun i (hi : i.val = a + 27) => ?_
  rw [if_pos (by scalar_tac)]
  have me := r.params.method
  refine spec_bind (Pₘ := fun v => v.val = K.D.method) (by
    simp only [lift, spec_ok, UScalar.val_and, me.1]; exact (Nat.and_two_pow_sub_one_eq_mod _ 8).trans (by omega)) fun i1 h1 => ?_
  refine spec_bind (new_tables i1 K.f.bits (by omega) (f.bits ▸ b1000)) fun x hx => ?_
  refine spec_bind (w 1#usize (by decide)) fun made (hmade : made.val = K.D.tabled) => ?_
  step as ⟨s1, h1'⟩
  simp only [lift, bind_tc_ok, Array.to_slice_mut]
  have tab : K.D.tabling <+: nl s1.val := by
    obtain ⟨z, e⟩ := pre
    have : nl s1.val = ((nl c.programs.val).drop a).drop 27 := by simp [nl, h1', hi, List.map_drop, List.drop_drop]
    rw [this, ← e, List.append_assoc, List.drop_left' l27]; exact List.prefix_append ..
  refine spec_bind (window_run g z t3 tab _ rfl c5 b5 (by rwa [k5]) hP.ne_zero pl (en P hP)) ?_
  rintro ⟨_, m6, _⟩ ⟨c6, Z, l, z0, hl, q2, q3, len, el⟩
  refine spec_bind (windows_tables g f fo fw z sh m6 tb (by omega) (by rw [hx, h1]; rfl) hmade len el) fun t d => ?_
  have part (k) (hk : k < 3) (u : Slice U64) {b e : ℕ} (hu : u.val = c.programs.val.slice b e) (eb : b = a + 9 * k) (ee : e = a + 9 * k + 9) : u.val.length = 9 ∧ num u.val = K.D.consts.extra k := by
    subst eb ee
    refine ⟨by simp [hu, List.slice]; omega, ?_⟩
    obtain ⟨z, e⟩ := pre
    have : nl u.val = (((nl c.programs.val).drop a).drop (9 * k)).take 9 := by simp [nl, hu, List.slice, List.map_drop, List.map_take, List.drop_drop]
    rw [ex k hk, ← Shadow.value_nl, this, ← e, List.append_assoc, List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by simp; omega)]
  have cs : machine.CONSTANTS ⦃ v => v.val = 17 ⦄ := by have := T0_val; unfold machine.T0 at this; exact this
  have wk : machine.WORK ⦃ v => v.val = 21 ⦄ := by unfold machine.WORK; step with cs as ⟨_, _⟩; step*
  have sq : windows.SQUARE ⦃ v => v.val = 23 ⦄ := by unfold windows.SQUARE; step with wk as ⟨_, _⟩; step*
  have on : windows.ONES ⦃ v => v.val = 24 ⦄ := by unfold windows.ONES; step with wk as ⟨_, _⟩; step*
  simp only [Std.uncurry, machine.SLOT]
  step as ⟨i2, e2⟩; step as ⟨i3, e3⟩; step as ⟨i4, e4⟩; step as ⟨i5, e5⟩; step as ⟨s7, e7, _⟩
  obtain ⟨l7, n7⟩ := part 0 (by decide) s7 e7 (by omega) (by omega)
  refine spec_bind (copy_slot m6 i3 (i := 18) (by omega) (by decide) s7 l7) fun t1 ⟨v1, o1⟩ => ?_
  generalize m6.from_slice t1 = a1 at *
  step with sq as ⟨i6, e6⟩; step as ⟨i7, e7'⟩; step as ⟨i8, e8⟩; step as ⟨s10, e10, _⟩
  obtain ⟨l10, n10⟩ := part 1 (by decide) s10 e10 (by omega) (by omega)
  refine spec_bind (copy_slot a1 i7 (i := 23) (by omega) (by decide) s10 l10) fun t2 ⟨v2, o2⟩ => ?_
  generalize a1.from_slice t2 = a2 at *
  step with on as ⟨i9, e9⟩; step as ⟨i10, e10'⟩; step as ⟨s13, e13, _⟩
  obtain ⟨l13, n13⟩ := part 2 (by decide) s13 e13 (by omega) (by omega)
  refine spec_bind (copy_slot a2 i10 (i := 24) (by omega) (by decide) s13 l13) fun t3' ⟨v3, o3⟩ => ?_
  generalize a2.from_slice t3' = a3 at *
  have keep {c e v} (x : El K m6 c e v) : El K a3 c e v := o3.el (by decide) (o2.el (by decide) (o1.el (by decide) x))
  exact (spec_ok _).2 ⟨o3.constant f (by decide) (o2.constant f (by decide) (o1.constant f (by decide) c6)), d.1, lt1, lt2, P, hP, Z, l, z0, len, hl, d, keep q2, keep q3,
    (o3.slot (by decide)).trans ((o2.slot (by decide)).trans (v1.trans n7)), (o3.slot (by decide)).trans (v2.trans n10), v3.trans n13⟩

end NistP.Small.Aeneas
