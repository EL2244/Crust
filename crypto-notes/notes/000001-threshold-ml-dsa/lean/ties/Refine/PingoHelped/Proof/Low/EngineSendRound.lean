import Refine.Pingo.Proof.Engine.Send.Round
import Refine.PingoHelped.Proof.Low.EngineSendOrder
import Refine.PingoHelped.Statement.Engine
/-! # The message of a round of the circuit -/
noncomputable section
namespace Refine.PingoHelped.Eng
open Refine.Pingo Refine.Pingo.Eng
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open Engine (Bit Triple up)
open Finset (range)
open pingo.engine
open Refine.Pingo.Rig (sentIn maskedPlaces width shown batch fairAt)
open Engine.Setting (last replies claim toward shownCoins points delta keep padOf termOf message send group pair)
namespace Sn
open Refine.Pingo.Eng.Sn
variable {Γ : Family}

variable {R : Rig Γ} {L : R.G.Lay} {p : Parts} {n : ℕ} (c : Ctx R L p n) (v : R.G.View)
include c
theorem outputs_loop {r} (h1 : 1 ≤ r) (h2 : r ≤ 25) (o : alloc.vec.Vec circuit.Output) (ho : List.Forall₂ (IsOutput (wide n) n (pointsOf R L v)) o.val (sentIn Γ r))
    (d) (hd : IsPlanes R d (R.K.ofSet "pingo/coin-draw" (List.ofFn v.pid)) (drawnWords Γ n)) (s m : Usize) (g : U8) (w : Usize) (words : alloc.vec.Vec U64)
    (hs : s.val = rowsBelow Γ r * wide n) (hm : m.val = n) (hg : R.τ.byte g.val = R.π.weight R.K.j) (hw : w.val = wide n)
    (hl : (sentIn Γ r).length * n ≤ 64 * words.length ∧ words.length < 2 ^ 30 ∧ (sentIn Γ r).length * n < 2 ^ 30) (hz : ∀ i, bitAt words.val i = false) :
    Engine.send_circuit_loop0 o d s m g w 0#usize words (alloc.vec.Vec.new _) ⦃ s' b u y => s'.val = rowsBelow Γ (r + 1) * wide n ∧
      b.val = (sentIn Γ r).length * n ∧ u.length = words.length ∧
      (∀ i, bitAt u.val i = ((sentIn Γ r)[i / n]?.map fun q => decide (sentBit R L v q (i % n) = 1)).getD false) ∧
      List.Forall₂ (Waits R L n v) y.val (sentIn Γ r) ⦄ := by
  unfold Engine.send_circuit_loop0
  have hn : n ≤ 64 * wide n := by unfold wide; omega
  obtain ⟨b1, b2, b3⟩ := words_lt c
  have big := c.words.max
  have pos := c.pos
  refine yields_loop _ o.val (fun pre (z : Usize × Usize × alloc.vec.Vec U64 × alloc.vec.Vec (circuit.Output × small.Wire)) =>
    z.1.val = (rowsBelow Γ r + closed ((sentIn Γ r).take pre.length)) * wide n ∧ z.2.1.val = pre.length * n ∧ z.2.2.1.length = words.length ∧
    (∀ i, bitAt z.2.2.1.val i = (((sentIn Γ r).take pre.length)[i / n]?.map fun q => decide (sentBit R L v q (i % n) = 1)).getD false) ∧
    List.Forall₂ (Waits R L n v) z.2.2.2.val ((sentIn Γ r).take pre.length)) _ ?_ ?_ (yields_vec _ _ rfl) [] _ rfl (by simp [hs, hz, closed])
  · rintro it it' ⟨a, b, u, y⟩ e ⟨q1, q2, q3, q4, q5⟩
    simp only [Engine.send_circuit_loop0.body, e, bind_tc_ok, spec_ok]
    rw [ho.length_eq, List.take_length] at q1 q4 q5
    exact ⟨_, rfl, by rw [below_succ r h1 h2]; exact q1, ho.length_eq ▸ q2, q3, q4, q5⟩
  · rintro pre x rest it it' ⟨a, b, u, y⟩ eo e ⟨q1, q2, q3, q4, q5⟩
    dsimp only at q1 q2 q3 q4 q5
    obtain ⟨pre', q, rest', es, el, hq⟩ := split₂ (eo ▸ ho)
    have t0 : (sentIn Γ r).take pre.length = pre' := by rw [es, ← el]; simp
    have t1 : (sentIn Γ r).take (pre ++ [x]).length = pre' ++ [q] := by rw [es, List.length_append, ← el]; simp [List.take_append]
    have lt : (pre.length + 1) * n ≤ (sentIn Γ r).length * n := Nat.mul_le_mul_right _ (by rw [es, ← el]; simp)
    rw [t0] at q1 q4 q5
    simp only [Engine.send_circuit_loop0.body, e, bind_tc_ok, lift]
    step with zero_spec R.τ (n := n) w (by omega) as ⟨z, hz0⟩
    have mk (inst) : (@ite _ (x.out.isSome = true) inst (do let m2 ← draw.Planes.wire d a w; let i2 ← a + w; ok (i2, m2)) (ok (a, z))) ⦃ a' mask =>
        a'.val = (rowsBelow Γ r + closed (pre' ++ [q])) * wide n ∧ IsWire R.τ (wide n) n mask fun k => (Rig.circuit Γ).mask ((pointsOf R L v).μ k) q ⦄ := by
      have wn := hq.2.2
      by_cases op : (Rig.circuit Γ).Open q
      · have : x.out = none := by simpa [(wireNo_none q).2 op] using wn
        simp only [this, Option.isSome_none, Bool.false_eq_true, if_false, spec_ok]
        refine ⟨by rw [q1]; simp [closed, List.filter_append, op], hw ▸ hz0.1, fun k hk => ?_⟩
        rw [← hw, hz0.2 k hk]; simp [Engine.Circuit.mask, op]
      · obtain ⟨t, ht⟩ : ∃ t, x.out = some t := Option.ne_none_iff_exists'.1 fun h => op ((wireNo_none q).1 (by rw [← wn, h]; rfl))
        simp only [ht, Option.isSome_some, if_true]
        have cl : closed (pre' ++ [q]) = closed pre' + 1 := by simp [closed, List.filter_append, op]
        have le : rowsBelow Γ r + closed pre' + 1 ≤ rowsBelow Γ 26 := by
          have := below_succ (Γ := Γ) r h1 h2; have := below_mono (Γ := Γ) (show r + 1 ≤ 26 by omega)
          have : closed (sentIn Γ r) = closed (pre' ++ [q]) + closed rest' := by rw [es]; simp [closed, List.filter_append, List.filter_cons, op]; omega
          omega
        have le' := Nat.mul_le_mul_right (wide n) le
        have le2 : rowsBelow Γ 26 * wide n ≤ 2 ^ 11 * 2 ^ 10 := Nat.mul_le_mul b1 b2
        rw [Nat.add_mul _ 1] at le'
        step with wire_spec c.words hd a w (by unfold drawnWords; omega) (by unfold drawnWords; omega) n (by omega) as ⟨mk, hmk⟩
        step as ⟨a', ha'⟩
        refine ⟨by rw [ha', q1, cl, hw]; ring, hw ▸ hmk.1, fun k hk => ?_⟩
        rw [← hw, hmk.2 k hk]
        simp only [Engine.Circuit.mask, if_neg op]
        rw [mu_eq c v hk, masked_idx (nodup c) h1 h2 es op, q1]
    refine spec_bind (mk _) ?_
    rintro ⟨a', mask⟩ ⟨ha', hmask⟩
    simp only [uncurry_apply_pair]
    step with plus_spec R.τ hn hq.2.1 hmask as ⟨t0', ht0⟩
    step with products_loop R.τ hn x.products _ hq.1 _ _ ht0 as ⟨t1', ht1⟩
    step with bit_times_spec R.τ hn ht1 g as ⟨sent, hsent⟩
    simp only [alloc.vec.Vec.deref_mut]
    have z0 : ∀ i, b.val ≤ i → bitAt u.val i = false := fun i hi => by
      rw [q4, List.getElem?_eq_none (by rw [el]; exact (Nat.le_div_iff_mul_le pos).2 (q2 ▸ hi))]; rfl
    simp only [uncurry_apply_pair]
    refine spec_bind (put_bits_spec _ b _ m ?_ ?_ ?_ ?_) ?_
    · simp [hm, hsent.1]
    · rw [Nat.add_mul] at lt; show _ ≤ 64 * u.length; omega
    · show u.length < _; omega
    · exact z0
    rintro s2 ⟨hs1, hs2⟩
    refine spec_bind (wipe _ (fun _ => ⟨_, rfl⟩) sent) fun _ _ => ?_
    step as ⟨b', hb'⟩
    have yl : y.val.length < Usize.max := by
      have : pre.length + 1 ≤ (pre.length + 1) * n := Nat.le_mul_of_pos_right _ pos
      have := q5.length_eq; omega
    step as ⟨y', hy'⟩
    refine .inl ⟨_, rfl, by rw [t1]; exact ha', by rw [hb', q2, hm]; simp; ring, hs1.trans q3, fun i => ?_, ?_⟩
    · rw [t1]
      show bitAt s2.val i = _
      rw [hs2, q2, hm]
      split_ifs with c1 c2
      · show bitAt u.val i = _
        rw [q4, List.getElem?_append_left (by rw [el]; exact (Nat.div_lt_iff_lt_mul pos).2 c1)]
      · have e1 : i / n = pre'.length := by
          rw [el]; exact Nat.div_eq_of_lt_le (by omega) (by rw [Nat.add_mul]; omega)
        have e2 : i % n = i - pre.length * n := by have := Nat.div_add_mod i n; rw [e1, el, Nat.mul_comm] at this; omega
        rw [e1, List.getElem?_append_right le_rfl, Nat.sub_self, e2]
        have := hsent.2 (i - pre.length * n) (by omega)
        replace this : _ = sentBit R L v q (i - pre.length * n) := this.trans <| by
          dsimp only
          rw [hg, sentBit, Engine.Circuit.opened, Engine.Circuit.form]
          congr 2
          simp only [Pi.add_apply, List.map_map, Points.wire, Function.comp_def]
          rw [show ∀ (l : List (ℕ → R.τ.E)) k, l.sum k = (l.map (· k)).sum from fun l k => by induction l <;> simp [*], List.map_map]
          simp only [Function.comp_def, Pi.mul_apply, Points.wire]; ring
        simp only [List.getElem?_cons_zero, Option.map_some, Option.getD_some, ← this, bitAt, deref_val]
        cases (sent.val[(i - pre.length * n) / 64]!).val.testBit ((i - pre.length * n) % 64) <;> simp
      · rw [List.getElem?_eq_none (by simp [el]; exact (Nat.le_div_iff_mul_le pos).2 (by rw [Nat.succ_mul]; omega))]; rfl
    · rw [t1, hy']; exact List.rel_append q5 (.cons ⟨hq, hmask⟩ .nil)
end Sn

end Refine.PingoHelped.Eng
