import Refine.GyreHelpedBatch.Proof.Circuit.LinSums
/-! # The forms of the character tests -/
noncomputable section
namespace Refine.GyreHelpedBatch.Attempt
open Aeneas Aeneas.Std Result Rust Classical Finset Common Refine.GyreHelped _root_.GyreHelped.Engine
open gyre_helped hiding Ext
open _root_.GyreHelped.Engine.Circuit hiding Natural Tables Prepares Counts Reads Degrees Live Draws
open _root_.GyreHelped.Ahead (BitPlace TritPlace)
open List (ofFn)

open Aeneas.Std.WP
attribute [-simp] Aeneas.ReduceZMod.reduceZModInv
variable [Wide] {κ : ℕ} {t : Fq} {A : Mat} {kid : Bytes} {τ : ℕ → Fq} {an : Ans κ} {r ph : ℕ} {x : circuit.Attempts}
  {s : shows.Show} {L : Lin κ Fq} {n : ℕ}
section
omit [Wide]
theorem table_eq : circuit.TABLE.val.map (fun a => a.val.map (·.val)) = Circuit.rows := by
  simp only [global_simps]; rfl
theorem table_lt : ∀ i < 64, ∀ j < 7, table i j < q := by decide +kernel
theorem table_cell {i j : ℕ} (hi : i < 64) (hj : j < 7) : ((circuit.TABLE.val[i]!).val[j]!).val = table i j := by
  have l1 : i < circuit.TABLE.val.length := by rw [circuit.TABLE.property]; exact hi
  have l2 : j < circuit.TABLE.val[i].val.length := by rw [circuit.TABLE.val[i].property]; exact hj
  rw [table, ← table_eq, List.getD_eq_getElem (List.map _ circuit.TABLE.val) [] (by rw [List.length_map]; exact l1), List.getElem_map,
    List.getD_eq_getElem _ _ (by rw [List.length_map]; exact l2), List.getElem_map, getElem!_pos _ i l1, getElem!_pos _ j l2]
theorem column_cell {i : ℕ} (hi : i < 6) : (circuit.COLUMN.val[i]!).val = column i ∧ column i < 7 := by
  simp only [global_simps]
  interval_cases i <;> exact ⟨rfl, by decide⟩
theorem theta_lt (d : Fq) : theta d < 8192 := by unfold theta q; omega
theorem c48 : (48140 : Fin κ → Fq) = fun _ => 48140 := (rfl)
theorem c68 : (6846142 : Fin κ → Fq) = fun _ => 6846142 := (rfl)
theorem c32 : (3222806 : Fin κ → Fq) = fun _ => 3222806 := (rfl)
end
theorem theta_spec (h : Inv t A kid τ an r ph x) (hr : 5 < r) (j u : Usize) (k : NK) (hj : j.val = k) (hu : u.val < κ) :
    x.theta j u ⦃ y => y.val = theta (an.o6 k ⟨u.val, hu⟩) ⦄ := by
  have := Wide.max
  have := n1_val; have := n2_val
  have hl := h.fix.len
  have hk := h.fix.lanes
  have k2 := h.fix.range.2
  have b1 : (k.val + 1) * κ ≤ 1536 * κ := Nat.mul_le_mul_right _ k.2
  rw [Nat.add_mul, Nat.one_mul] at b1
  unfold circuit.Attempts.theta
  step as ⟨i, h1⟩
  step as ⟨i1, h2⟩
  rw [hj, hk] at h1
  refine spec_bind (at_spec _ _ (by omega)) fun d h3 => ?_
  have e : Is d (an.o6 k ⟨u.val, hu⟩) := by rw [h3, h2, h1]; exact h.d hr k ⟨u.val, hu⟩
  have := e.lt
  have hq : mldsa.ring.Q.val = q := by simp [mldsa.ring.Q, q]
  unfold q at this hq
  step as ⟨i3, h4⟩
  step as ⟨i4, h5⟩
  step as ⟨i5, h6⟩
  rw [h6, Nat.shiftRight_eq_div_pow, h5, h4, hq, theta, show d.val = _ from e]
theorem borrow_spec (h : Inv t A kid τ an 10 ph x) (hs : IsLin t s (0 : Lin κ Fq) 0) (c : Usize) (k : NK) (hc : c.val = k) :
    x.borrow_form s c ⦃ s' => IsLin t s' (form2 τ an step k) (2 ^ 20) ∧ s'.kind = s.kind ⦄ := by
  have := Wide.max
  have := n1_val; have := n2_val
  have hi := k.2
  have hl := h.fix.len
  obtain ⟨k1, k2⟩ := h.fix.range
  have row : Row' x.pick_r.deref c.val fun s => (.inr (pickR an s k) : Cand) := by rw [hc]; exact row_r h (by omega) k
  have same (sm : Bool) (e : sm = x.same_r.val[c.val]!) (q : sm = true) (u u') : (.inr (pickR an u k) : Cand) = .inr (pickR an u' k) :=
    congrArg _ ((h.picked (by omega)).sameR k (by rw [← hc, ← e, q]) u u')
  have b0 : Is circuit.BORROW.val[0]! (48132 : Fq) := by simp only [global_simps]; unfold Is; decide
  have b1 : Is circuit.BORROW.val[1]! (6846142 : Fq) := by simp only [global_simps]; unfold Is; decide
  have b2 : Is circuit.BORROW.val[2]! (3222806 : Fq) := by simp only [global_simps]; unfold Is; decide
  unfold circuit.Attempts.borrow_form circuit.Attempts.borrow_form_loop circuit.Attempts.with_wrap
  simp only [bind_tc_ok, if_true]
  refine spec_bind (array_get _ _ (by simp)) fun v0 e0 => ?_
  refine spec_bind (add_is (e0 ▸ b0) (show Is 8#u32 (8 : Fq) by unfold Is; decide)) fun w hw => ?_
  refine spec_bind (lin_plus hs hw) fun s1 ⟨a1, c1⟩ => ?_
  refine spec_bind (sum_loop _ (fun s => (x, s)) (List.finRange 3) Fin.val (fun i => rBit τ an k ⟨i.val, by omega⟩ (fun _ => 2 ^ i.val) -
    bitL τ an (.u k ⟨i.val, by omega⟩) fun _ => 2 ^ i.val) 129 _ _ (by simp) (fin_range 3 rfl) a1 ?_ ?_) ?_
  · intro u it it' s' L' m b _ hu e hs hm
    have := b.2
    simp only [List.length_finRange] at hm
    simp only [circuit.Attempts.borrow_form_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    refine spec_bind (at_spec _ _ (by omega)) fun sm h1 => ?_
    refine spec_bind (pow_is u (by omega)) fun w hw => ?_
    refine spec_bind (add_picked_spec h (by omega) hs (by omega) _ sm c u _ row (same sm h1) ⟨b.val, by omega⟩ hu hw) fun s2 ⟨q1, q2⟩ => ?_
    step as ⟨i2, h2⟩
    step as ⟨i3, h3⟩
    step as ⟨i4, h4⟩
    step as ⟨i5, h5⟩
    refine spec_bind (pow_is u (by omega)) fun w' hw' => ?_
    refine spec_bind (neg_is hw') fun w2 hw2 => ?_
    refine spec_bind (add_bit_spec h (by omega) q1 (by omega) (.u k ⟨b.val, by omega⟩) i5 (by simp only [bi]; omega) hw2)
      fun s3 ⟨q3, q4⟩ => ?_
    rw [bitLin_neg, w_u, hu] at q3
    refine (spec_ok _).2 ⟨_, rfl, q3.to ?_ ?_ le_rfl, q4.trans q2⟩
    · rw [rBit]; simp -implicitDefEqProofs only [t_add, t_sub, t_smul, List.append_assoc]
    · rw [rBit]; simp -implicitDefEqProofs only [low_add, low_sub, low_smul]; ring
  · intro it it' s' e
    simp only [circuit.Attempts.borrow_form_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair, spec_ok]
  rintro _ ⟨s2, rfl, a2, c2⟩
  simp only [List.length_finRange, Std.uncurry_apply_pair] at a2 ⊢
  refine spec_bind (at_spec _ _ (by omega)) fun sm h1 => ?_
  refine spec_bind (array_get _ _ (by simp)) fun v1 e1 => ?_
  refine spec_bind (add_picked_spec h (by omega) a2 (by omega) _ sm c _ _ row (same sm h1) 3 rfl (e1 ▸ b1)) fun s3 ⟨a3, c3⟩ => ?_
  step as ⟨i3, h3⟩
  step as ⟨i4, h4⟩
  step as ⟨i5, h5⟩
  step as ⟨i6, h6⟩
  refine spec_bind (array_get _ _ (by simp)) fun v2 e2 => ?_
  refine spec_bind (add_bit_spec h (by omega) a3 (by omega) (.u k 3) i6 (by simp only [bi]; omega) (e2 ▸ b2)) fun s4 ⟨a4, c4⟩ => ?_
  step as ⟨i8, h8⟩
  step as ⟨i9, h9⟩
  step as ⟨i10, h10⟩
  step as ⟨i11, h11⟩
  refine spec_bind (neg_is one_is) fun w1 hw1 => ?_
  refine spec_mono (add_bit_spec h (by omega) a4 (by omega) (.test k 1) i11 (by simp only [bi]; omega) hw1) fun s5 ⟨a5, c5⟩ => ?_
  rw [bitLin_neg, w_u, show weightAt an 10 (.test k 1) = dlt' an step 1 an.o10 k from by rw [weightAt, if_pos (by decide)]; rfl] at a5
  refine ⟨a5.to ?_ ?_ (by omega), by rw [c5, c4, c3, c2, c1]⟩
  all_goals rw [form2, tb1, rBit.eq_1 τ an k 3, c48, c68, c32, c_one]; simp only [c_pow]
  · simp -implicitDefEqProofs only [t_add, t_sub, t_smul, t_zero, t_held, t_pub, List.nil_append, List.append_nil]
  · simp -implicitDefEqProofs only [low_add, low_sub, low_smul, low_zero, low_held, low_pub, at_const k1 k2]
    ring
theorem form_of_spec (j : Fin 3) (h : Inv t A kid τ an (6 + 2 * j) ph x) (g c : Usize) (hg : g.val = j) (k : NK) (hc : c.val = k) :
    x.form_of g c ⦃ s => IsLin t s (lin t τ an (.form j k)) (2 ^ 20) ∧ s.kind = .Keep ⦄ := by
  have := Wide.max
  have := n1_val; have := n2_val
  have hi := k.2
  have hl := h.fix.len
  have hk := h.fix.lanes
  obtain ⟨k1, k2⟩ := h.fix.range
  unfold circuit.Attempts.form_of
  refine spec_bind (lin_new (κ := κ) (t := t) _) fun s0 ⟨a0, c0⟩ => ?_
  split
  · obtain rfl : j = 2 := Fin.ext (by rw [← hg]; scalar_tac)
    exact spec_mono (borrow_spec h a0 c k hc) fun s e => ⟨e.1, e.2.trans c0⟩
  have j2 : j.val < 2 := by have := j.2; scalar_tac
  have g0 : g = 0#usize ↔ j = 0 := by rw [UScalar.eq_equiv, hg, Fin.ext_iff]; rfl
  have row : Row' x.pick_r.deref c.val fun s => (.inr (pickR an s k) : Cand) := by rw [hc]; exact row_r h (by omega) k
  let tv (s : Fin κ) : ℕ := if j = 0 then tau0 an k s else tau1 an k s
  let cv (s : Fin κ) : Fq := if j = 0 then ((table (tv s) 4 + 1 - th0 an k s : ℕ) : Fq) else (table (tv s) 4 : Fq)
  have tlt (s) : tv s < 64 := by
    have := theta_lt (an.o6 k s)
    simp only [tv, tau0, tau1]; split_ifs <;> omega
  unfold circuit.Attempts.form_of_loop0 circuit.Attempts.form_of_loop1
  refine spec_bind (alloc.vec.from_elem_spec _ _ _ rfl) fun tau ⟨_, z1⟩ => ?_
  refine spec_bind (zeros_spec _) fun cst z2 => ?_
  refine spec_bind (zeros_spec _) fun car z3 => ?_
  let J (n : ℕ) (y : alloc.vec.Vec Usize × alloc.vec.Vec U32 × alloc.vec.Vec U32) : Prop :=
    y.1.val.length = κ ∧ y.2.1.val.length = κ ∧ y.2.2.val.length = κ ∧ ∀ s : Fin κ, s.val < n →
      y.1.val[s.val]!.val = tv s ∧ Is y.2.1.val[s.val]! (cv s) ∧ Is y.2.2.val[s.val]! (th0 an k s : Fq)
  refine spec_bind (index_loop _ J (J κ) _ _ _ (Nat.zero_le _) ⟨z1.trans hk, by simp [z2, hk], by simp [z3, hk], by simp⟩ ?_ ?_) ?_
  · rintro u it it' ⟨ta, co, ca⟩ hu e ⟨j1, j2', j3, j4⟩
    dsimp only at j1 j2' j3 j4
    rw [hk] at hu
    simp only [circuit.Attempts.form_of_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair, Std.lift]
    refine spec_bind (theta_spec h (by omega) c u k hc hu) fun th h1 => ?_
    have tl := theta_lt (an.o6 k ⟨u.val, hu⟩)
    refine spec_bind (Pₘ := fun y => y.val = tv ⟨u.val, hu⟩) ?_ fun i1 h2 => ?_
    · split
      · step as ⟨i2, h2⟩
        simp only [tv, if_pos (g0.1 ‹_›), tau0, UScalar.cast_val_eq, UScalar.val_and, h2, h1, Nat.shiftRight_eq_div_pow]
        rw [show (63#u32).val = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt]
        exact lt_of_lt_of_le (Nat.mod_lt _ (by decide)) (by cases System.Platform.numBits_eq <;> simp [UScalarTy.numBits, *])
      · step as ⟨i2, h2⟩
        simp only [tv, if_neg fun q => ‹¬ _› (g0.2 q), tau1, UScalar.cast_val_eq, h2, h1, Nat.shiftRight_eq_div_pow]
        rw [Nat.mod_eq_of_lt]
        exact lt_of_lt_of_le (show _ < 2 ^ 13 by omega) (by cases System.Platform.numBits_eq <;> simp [UScalarTy.numBits, *])
    have tl' := tlt ⟨u.val, hu⟩
    refine spec_bind (put_spec _ _ (by omega)) fun ⟨_, back1⟩ ⟨_, hb1⟩ => ?_
    refine spec_bind (put_spec _ _ (by omega)) fun ⟨_, back2⟩ ⟨_, hb2⟩ => ?_
    simp only [Std.uncurry_apply_pair]
    refine spec_bind (at_spec _ _ (by rw [hb1]; simpa [j1] using hu)) fun i3 h3 => ?_
    rw [hb1, get_set (by omega), if_pos rfl] at h3
    subst h3
    refine spec_bind (array_get _ _ (by simp; omega)) fun a1 h4 => ?_
    refine spec_bind (array_get _ _ (by simp)) fun i4 h5 => ?_
    have e4 : i4.val = table (tv ⟨u.val, hu⟩) 4 := by rw [h5, h4, h2]; exact table_cell tl' (by decide)
    have l4 := table_lt _ tl' 4 (by decide)
    have ec : (th &&& 1#u32).val = th0 an k ⟨u.val, hu⟩ := by rw [UScalar.val_and, h1]; exact Nat.and_one_is_mod _
    have lc : th0 an k ⟨u.val, hu⟩ < 2 := Nat.mod_lt _ (by decide)
    refine spec_bind (put_spec _ _ (by omega)) fun ⟨_, back3⟩ ⟨_, hb3⟩ => ?_
    simp only [Std.uncurry_apply_pair]
    have fin (co' : alloc.vec.Vec U32) (y : U32) (e : co'.val = co.val.set u.val y) (hy : Is y (cv ⟨u.val, hu⟩)) :
        J (u.val + 1) (back1 i3, co', back2 (th &&& 1#u32)) := by
      refine ⟨by simp [hb1, j1], by simp [e, j2'], by simp [hb2, j3], fun s hs => ?_⟩
      dsimp only
      rw [hb1, hb2, e, get_set (by omega), get_set (by omega), get_set (by omega)]
      split_ifs with q
      · obtain rfl : s = ⟨u.val, hu⟩ := Fin.ext q
        exact ⟨h2, hy, is_lit ec (by unfold Common.q; omega)⟩
      · exact j4 s (by omega)
    split
    · refine spec_bind (at_spec _ _ (by rw [hb3]; simpa [j2'] using hu)) fun i5 h6 => ?_
      refine spec_bind (at_spec _ _ (by rw [hb2]; simpa [j3] using hu)) fun i6 h7 => ?_
      rw [hb3, get_set (by omega), if_pos rfl] at h6
      rw [hb2, get_set (by omega), if_pos rfl] at h7
      subst h6 h7
      step as ⟨i7, h8⟩
      refine spec_bind (add_is (is_lit e4 l4) (is_lit (a := i7) (n := 1 - th0 an k ⟨u.val, hu⟩) (by omega) (by unfold Common.q; omega)))
        fun i8 h9 => ?_
      refine spec_bind (put_u _ _ (by rw [hb3]; simpa [j2'] using hu)) fun ⟨_, back4⟩ ⟨_, hb4⟩ => ?_
      refine (spec_ok _).2 ⟨_, rfl, fin _ i8 (by rw [hb4, hb3, List.set_set]) ?_⟩
      simp only [cv, if_pos (g0.1 ‹_›)]
      rwa [← Nat.cast_add, ← Nat.add_sub_assoc (by omega)] at h9
    · refine (spec_ok _).2 ⟨_, rfl, fin _ i4 (hb3 _) ?_⟩
      simp only [cv, if_neg fun q => ‹¬ _› (g0.2 q)]
      exact is_lit e4 l4
  · rintro it it' ⟨ta, co, ca⟩ e hJ
    simp only [circuit.Attempts.form_of_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, hk ▸ hJ⟩
  rintro ⟨ta, co, ca⟩ ⟨j1, j2', j3, j4⟩
  dsimp only at j1 j2' j3 j4
  simp only [Std.uncurry_apply_pair]
  refine spec_bind (view_at h.fix.view _ cv (by rw [deref_val]; exact holds_ofFn j2' fun s => (j4 s s.2).2.1)) fun a ha => ?_
  refine spec_bind (lin_plus_pub a0 ha) fun s1 ⟨a1, c1⟩ => ?_
  let L1 : Lin κ Fq := if j = 0 then rBit τ an k 10 fun s => (th0 an k s : Fq) else tb0 τ an step k fun _ => 1
  refine spec_bind (Pₘ := fun s2 => IsLin t s2 (0 + Lin.ofPub cv + L1) 128 ∧ s2.kind = s1.kind) ?_ fun s2 ⟨a2, c2⟩ => ?_
  · split
    · simp only [L1, if_pos (g0.1 ‹_›)]
      exact add_picked_lanes_spec h (by omega) a1 (by omega) _ c _ _ row 10 rfl _ _
        (by rw [deref_val]; exact holds_ofFn j3 fun s => (j4 s s.2).2.2)
    · have j0 : j ≠ 0 := fun q => ‹¬ _› (g0.2 q)
      obtain rfl : j = 1 := Fin.ext (by have : j.val ≠ 0 := fun q => j0 (Fin.ext q); show j.val = 1; omega)
      step as ⟨i1, h1⟩
      step as ⟨i2, h2⟩
      step as ⟨i3, h3⟩
      refine spec_mono (add_bit_spec h (by omega) a1 (by omega) (.test k 0) i3 (by simp only [bi]; omega) one_is) fun s2 ⟨q1, q2⟩ => ⟨?_, q2⟩
      rw [show weightAt an (6 + 2 * (1 : Fin 3).val) (.test k 0) = dlt' an step 0 an.o8 k from by rw [weightAt, if_pos (by decide)]; rfl] at q1
      simp only [L1, if_neg j0]
      exact q1.mono (by omega)
  refine spec_bind (Pₘ := fun f => f.val = 11 + 6 * j.val) ?_ fun first hf => ?_
  · split
    · rw [g0.1 ‹_›]; exact (spec_ok _).2 rfl
    · have : j.val ≠ 0 := fun q => ‹¬ _› (g0.2 (Fin.ext q))
      exact (spec_ok _).2 (by show 17 = _; omega)
  refine spec_bind (zeros_spec _) fun wz z4 => ?_
  let T (i : Fin 6) : Lin κ Fq := rBit τ an k ⟨11 + 6 * j.val + i.val, by omega⟩ fun s => (table (tv s) (column i.val) : Fq)
  refine list_loop _ (List.finRange 6) Fin.val _ _ (by simp) (fin_range 6 rfl)
    (fun pre (y : shows.Show × alloc.vec.Vec U32) => IsLin t y.1 (0 + Lin.ofPub cv + L1 + Lin.total (pre.map T)) (128 + 128 * pre.length) ∧
      y.1.kind = .Keep ∧ y.2.val.length = κ) _ _ ⟨a2.to (by simp) (by simp) (by simp), by rw [c2, c1, c0], by simp [z4, hk]⟩ ?_ ?_
  · rintro u it it' ⟨sh, ws⟩ pre b hpre hu e ⟨q1, q2, q3⟩
    dsimp only at q1 q2 q3
    have := b.2
    have hlen : pre.length < 6 := by have := hpre.length_le; simpa using this
    have cc := column_cell (i := u.val) (by omega)
    simp only [circuit.Attempts.form_of_loop1.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    unfold circuit.Attempts.form_of_loop1_loop0
    refine spec_bind (fill_vec _ (fun v o => ∀ hv : v < κ, Is o (table (tv ⟨v, hv⟩) (column b.val) : Fq)) _ ws (q3.trans hk.symm) ?_ ?_)
      fun ws' ⟨w1, w2⟩ => ?_
    · intro v it it' y hv e hy
      rw [hk] at hv
      simp only [circuit.Attempts.form_of_loop1_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair]
      refine spec_bind (at_spec _ _ (by omega)) fun i1 h1 => ?_
      have e1 : i1.val = tv ⟨v.val, hv⟩ := h1 ▸ (j4 ⟨v.val, hv⟩ hv).1
      have := tlt ⟨v.val, hv⟩
      refine spec_bind (array_get _ _ (by simp; omega)) fun i2 h2 => ?_
      refine spec_bind (array_get _ _ (by simp; omega)) fun a h3 => ?_
      refine spec_bind (array_get _ _ (by rw [h2, cc.1]; exact cc.2)) fun i3 h4 => ?_
      refine spec_bind (put_spec _ _ (by omega)) fun ⟨_, back⟩ ⟨_, hb⟩ => ?_
      refine (spec_ok _).2 ⟨i3, _, fun _ => is_lit ?_ (table_lt _ this _ (hu ▸ cc.2)), hb i3, rfl⟩
      rw [h4, h3, h2, cc.1, e1, hu]; exact table_cell this (hu ▸ cc.2)
    · intro it it' y e
      simp only [circuit.Attempts.form_of_loop1_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair, spec_ok]
    step as ⟨i2, h2⟩
    refine spec_bind (add_picked_lanes_spec h (by omega) q1 (by omega) _ c i2 _ row ⟨11 + 6 * j.val + b.val, by omega⟩ (by simp only; omega) _
      (fun s => (table (tv s) (column b.val) : Fq)) (by rw [deref_val]; exact holds_cells hk w1 w2)) fun s3 ⟨u1, u2⟩ => ?_
    exact (spec_ok _).2 ⟨_, rfl, (IsLin.snoc (T := T) u1).mono (by simp [Nat.mul_succ, Nat.add_assoc]), u2.trans q2, w1.trans hk⟩
  · rintro it it' ⟨sh, ws⟩ e ⟨q1, q2, -⟩
    simp only [circuit.Attempts.form_of_loop1.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    refine (spec_ok _).2 ⟨_, rfl, ?_, q2⟩
    have e0 (a : Lin κ Fq) : 0 + a = a := lin_ext (List.nil_append _) (zero_add _) (zero_add _)
    rw [e0] at q1
    refine IsLin.mono ?_ (show 128 + 128 * (List.finRange 6).length ≤ 2 ^ 20 by simp)
    rcases fin3 j with rfl | rfl | rfl
    · exact q1
    · exact q1
    · exact absurd j2 (by decide)
end Refine.GyreHelpedBatch.Attempt
