import Refine.Pingo.Proof.Engine.Send.Round
import Refine.Pingo.Proof.Engine.Send.New
/-! # The messages -/
noncomputable section
namespace Refine.Pingo.Eng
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
open Sn
variable {Γ : Family} {R : Rig Γ} {L : R.G.Lay} {p : Parts} {n : ℕ} (c : Ctx R L p n) {e : Engine} {v : R.G.View} (h : Frame R p n e v)
include c

theorem weight_of : small.lagrange p.set.len p.place ⦃ g => R.τ.byte g.val = R.π.weight R.K.j ⦄ :=
  lagrange_spec R.τ R.π R.counts (chain_le c).2.1 _ _ _ (by simpa [nats] using congrArg List.length c.parts.set) c.parts.place
theorem said_round (hv : v.len < last L) : R.said L v =
    R.encode n (v.len + 1) (termOf L v (R.table L) R.K.j + ∑ q ∈ Finset.univ.erase R.K.j, padOf L v (R.table L) R.K.j q) := by
  rw [Rig.said, send, if_pos hv, len c]; rfl
include h

theorem send_circuit_spec (hv : v.len < 25) (k) (hk : Ready (wide n) n (pointsOf R L v) k (v.len + 1)) (lines) (hl : Lines R L n v lines.val v.len)
    (ha : e.at.val = rowsBelow Γ (v.len + 1) * wide n) :
    Engine.send_circuit e p k lines ⦃ e' out => Holds R L p n e' v ∧ bytes out.val = R.said L v ⦄ := by
  unfold Engine.send_circuit
  have hr := h.round; have pos := c.pos; have big := c.words.max
  have lt : v.len < last L := by rw [last_eq c]; omega
  have wd : width Γ n (v.len + 1) = (sentIn Γ (v.len + 1)).length * n := by rw [Rig.width, if_pos (by omega)]
  step with count_spec c h.layout as ⟨m, hm⟩
  step with weight_of c as ⟨g, hg⟩
  step as ⟨w, hw⟩
  step with message_bits_spec c h.layout e.round (by omega) as ⟨mb, hmb, hmb'⟩
  step as ⟨i2, hi2⟩
  step with alloc.vec.from_elem_spec core.clone.CloneU64 0#u64 i2 rfl as ⟨words, w1, w2⟩
  step with round_spec c.parts.row e.round (by omega) (hr ▸ hk) as ⟨o, k', ho, hk'⟩
  rw [hr] at ho hk' hmb
  simp only [alloc.vec.IntoIteratorVec.into_iter]
  refine spec_bind ((spec_ok o).2 rfl) ?_
  rintro _ rfl
  step with outputs_loop c v (by omega) (by omega) o ho _ h.drawn e.at m g w words ha hm hg (by rw [hw, hm]; rfl) (by rw [← wd, ← hmb]; simp at hi2; omega)
    (fun i => by
      rw [bitAt, w1]
      by_cases l : i / 64 < i2.val
      · rw [getElem!_pos _ _ (by simpa using l)]; simp
      · rw [getElem!_neg _ _ (by simpa using l)]; exact Nat.zero_testBit _) as ⟨s', b, u, y, q1, q2, q3, q4, q5⟩
  step as ⟨i4, hi4⟩
  step with alloc.vec.from_elem_spec core.clone.CloneU8 0#u8 i4 rfl as ⟨out, o1, o2⟩
  step with bytes_loop u out (by simp at hi2 hi4; omega) as ⟨out1, r1, r2⟩
  refine spec_bind (wipe _ (fun _ => ⟨_, rfl⟩) u) fun _ _ => ?_
  have ln : out1.length = (width Γ n (v.len + 1) + 7) / 8 := by simp at hi4; omega
  step with hide_spec c (e := { e with «at» := s' }) ⟨h.layout, h.order, h.drawn, h.round, h.digest⟩ lt out1 (termOf L v (R.table L) R.K.j)
    (bytes_ext (by rw [encode_length]; simpa [bytes] using ln) fun i hi => by
      have hi : i < 8 * out.length := by simpa [bytes, ← r1] using hi
      rw [r2 i hi, q4]
      by_cases c1 : i < width Γ n (v.len + 1)
      · have hj : i / n < (sentIn Γ (v.len + 1)).length := (Nat.div_lt_iff_lt_mul pos).2 (wd ▸ c1)
        have hk := Nat.mod_lt i pos
        conv_rhs => rw [← Nat.div_add_mod' i n, encode_bit R (show v.len + 1 ≤ 25 by omega) _ _ _ hj hk]
        rw [List.getElem?_eq_getElem hj]
        have : (termOf L v (R.table L) R.K.j).1 (sentIn Γ (v.len + 1))[i / n] (.ofNat _ (i % n)) = sentBit R L v (sentIn Γ (v.len + 1))[i / n] (i % n) :=
          if_pos ⟨sent_round (List.getElem_mem hj), att_mem c hk⟩
        rw [this]; rfl
      · rw [encode_past R (n := n) (r := v.len + 1) _ _ (by omega) (by omega), List.getElem?_eq_none ((Nat.le_div_iff_mul_le pos).2 (by omega))]; rfl) as ⟨out2, h2⟩
  exact ⟨⟨⟨h.layout, h.order, h.drawn, h.round, h.digest⟩, hv, hk', q5, hl, q1⟩, by rw [h2, said_round c lt]⟩

omit c h in
theorem span_shift (k : ℕ) (hk : k ≤ 10) : 1 <<< (3 * k) % Usize.size = 8 ^ k := by
  have : 8 ^ k ≤ 8 ^ 10 := Nat.pow_le_pow_right (by norm_num) hk
  rw [Nat.one_shiftLeft, pow_mul, Nat.mod_eq_of_lt]; · rfl
  have := @usize_big
  have : Usize.max < Usize.size := by scalar_tac
  norm_num at *; omega
theorem send_check_spec (k) (hk : Checks R L n e v k) : Engine.send_check e p k ⦃ out => bytes out.val = R.said L v ⦄ := by
  obtain ⟨k1, k2, k3, k4, k5, -⟩ := hk
  unfold Engine.send_check
  have hr := h.round; have big := c.words.max; have le := last_eq c
  obtain ⟨p1, p2, p3, p4⟩ := c.plan
  obtain ⟨b1, b2, b3⟩ := words_lt c
  have R25 : circuit.ROUNDS.val = 25 := by simp [circuit.ROUNDS]
  obtain ⟨i, hi⟩ : ∃ i, v.len = 25 + i := ⟨v.len - 25, by omega⟩
  rw [show v.len - 25 = i by omega] at k3 k5
  step with levels_spec c h.layout as ⟨plan, hp⟩
  have pl : plan.val.length = Engine.levels (batch Γ n) := by simpa [nats] using congrArg List.length hp
  step as ⟨i0, h0⟩
  step as ⟨lv, hlv⟩
  have li : lv.val = i := by omega
  step with weight_of c as ⟨g, hg⟩
  step as ⟨i2, hi2⟩
  have elt (m : Fin 14) (hm : (Engine.Setting.IsLevel L (v.len + 1) ∧ m.val < 2 * Engine.blocks (Engine.Setting.count L) (v.len + 1 - 25) - 2) ∨
      (v.len + 1 = last L ∧ m = 0)) : Engine.entry (termOf L v (R.table L) R.K.j).2 m.val =
        R.π.weight R.K.j * Engine.Setting.element L (v.len + 1) v.seen (mine R L v) m := (dif_pos m.2).trans (if_pos hm)
  split
  · rename_i c1
    have c1 : i < Engine.levels (batch Γ n) := by rw [← pl, ← li]; exact c1
    obtain ⟨⟨q1, q2⟩, q3, q4⟩ := p4 i c1
    step as ⟨b, hb⟩
    have vb : b.val = Engine.blocks (batch Γ n) (i + 1) := by
      have := congrArg (·[i]?) hp
      simp only [nats, List.getElem?_map, List.getElem?_range c1, List.getElem?_eq_getElem (pl ▸ c1), Option.map_some, Option.some.injEq] at this
      rw [hb, ← this]; simp [li]
    step as ⟨i6, h6⟩
    step as ⟨i7, h7⟩
    step as ⟨i8, h8⟩
    have sz : System.Platform.numBits = 64 := c.words
    step as ⟨s, hs⟩
    have vs : s.val = Engine.span (batch Γ n) (i + 1) := by
      have l : plan.len.val = plan.val.length := rfl
      rw [hs, h8, span_shift _ (by omega), Engine.span]; congr 1; omega
    have sp : 0 < s.val := vs ▸ Nat.pos_of_ne_zero (by simp [Engine.span])
    have szl : Engine.size (batch Γ n) i < 2 ^ 28 := by
      unfold Engine.size; split
      · have := Nat.mul_le_mul (counts c.parts.row).2.1 c.most
        unfold Rig.batch; omega
      · calc _ ≤ 8 ^ 9 := Nat.pow_le_pow_right (by norm_num) (by omega)
          _ < _ := by norm_num
    step with values_spec R.τ k3 b s (by omega) ⟨by omega, by rw [vb, vs]; exact q4, by omega, sp⟩ (fun w => by
      have : i = 0 := by have := k4.1 w; omega
      rw [vs, this, Engine.span]
      exact Dvd.dvd.trans (by norm_num) (pow_dvd_pow 8 (show 2 ≤ _ by omega))) as ⟨vals, hvals⟩
    have vl : vals.val.length = 2 * b.val - 2 := by simpa using congrArg List.length hvals
    have off : offset Γ n i + (2 * b.val - 2) ≤ offset Γ n (Engine.levels (batch Γ n)) := by
      rw [vb]
      exact (Finset.sum_range_succ (fun k => shown Γ n (k + 1)) i).symm.trans_le (Finset.sum_le_sum_of_subset (Finset.range_mono c1))
    have le2 : rowsBelow Γ 26 * wide n ≤ 2 ^ 11 * 2 ^ 10 := Nat.mul_le_mul b1 b2
    have lp : Engine.send_check_loop ⟨0#usize, vals.len⟩ e.drawn e.at g (alloc.vec.Vec.with_capacity U8 i2) vals ⦃ out => bytes out.val =
        (List.range (2 * b.val - 2)).flatMap fun m => R.τ.put (Engine.entry (termOf L v (R.table L) R.K.j).2 m) ⦄ := by
      unfold Engine.send_check_loop
      refine index_loop _ (fun j (out : alloc.vec.Vec U8) => bytes out.val =
        (List.range j).flatMap fun m => R.τ.put (Engine.entry (termOf L v (R.table L) R.K.j).2 m)) _ _ _ _ (by simp) rfl ?_ ?_
      · intro m it it' out hm en ho
        have hm : m.val < 2 * b.val - 2 := by simpa [vl] using hm
        simp only [Engine.send_check_loop.body, en, bind_tc_ok]
        step as ⟨x, hx⟩
        step as ⟨j1, hj1⟩
        step as ⟨j2, hj2⟩
        step with element_spec c.words h.drawn j2 (by unfold drawnWords; omega) (by unfold drawnWords; omega) as ⟨y, hy⟩
        step with ext_plus_spec R.τ x y as ⟨z, hz⟩
        step with scale_spec R.τ z g as ⟨u, hu⟩
        have ol : out.length = m.val * 32 := by
          have := congrArg List.length ho
          rw [flat_length _ _ 32 fun _ => put_length _ _] at this; simpa [bytes] using this
        step with encode_spec R.τ u out (by omega) as ⟨o', ho'⟩
        refine ⟨_, rfl, ?_⟩
        rw [ho', ho, List.range_succ, List.flatMap_append, List.flatMap_singleton, elt ⟨m.val, by omega⟩ (.inl ⟨⟨by show 25 < _; omega, by omega⟩, by
          rw [c.count_eq, show v.len + 1 - 25 = i + 1 by omega, ← vb]; exact hm⟩), hu, hz, hg, hy, Engine.Setting.element, if_neg (by omega)]
        have := congrArg (·[m.val]?) hvals
        simp only [List.getElem?_map, List.getElem?_range hm, List.getElem?_eq_getElem (vl ▸ hm), Option.map_some, Option.some.injEq] at this
        have d : v.len + 1 - R.G.circ.depth = i + 1 := by show v.len + 1 - 25 = _; omega
        simp only [d, Nat.add_sub_cancel]
        rw [level_eq c v c1 (by omega), c.count_eq, ← vb, ← vs, ← this, hx, hj2, hj1, k5]
      · intro it it' out en ho
        simp only [Engine.send_check_loop.body, en, bind_tc_ok, spec_ok]
        exact ⟨_, rfl, by simpa [vl] using ho⟩
    step with lp as ⟨out1, ho1⟩
    refine spec_bind (wipe _ wipe_ext vals) fun _ _ => ?_
    refine spec_mono (hide_spec c h k2 out1 (termOf L v (R.table L) R.K.j) ?_) fun _ a => by rw [a, said_round c k2]
    rw [ho1, Rig.encode, if_neg (by omega), Rig.width, if_neg (by omega), if_pos (by omega), Nat.mul_div_cancel_left _ (by norm_num),
      show v.len + 1 - 25 = i + 1 by omega, Rig.shown, vb]
  · rename_i c1
    have c1 : i = Engine.levels (batch Γ n) := by
      have : ¬ lv.val < plan.val.length := c1
      omega
    step with left_spec R.τ k3 (by rw [Engine.size, if_neg (by omega)]; exact Nat.pos_of_ne_zero (by simp [Engine.span])) as ⟨x, hx⟩
    step with scale_spec R.τ x g as ⟨u, hu⟩
    step with encode_spec R.τ u (alloc.vec.Vec.with_capacity U8 i2) (by simp [alloc.vec.Vec.with_capacity]; omega) as ⟨o', ho'⟩
    refine spec_mono (hide_spec c h k2 o' (termOf L v (R.table L) R.K.j) ?_) fun _ a => by rw [a, said_round c k2]
    rw [ho', Rig.encode, if_neg (by omega), Rig.width, if_neg (by omega), if_neg (by omega)]
    have := elt 0 (.inr ⟨by omega, rfl⟩)
    rw [Engine.Setting.element, if_pos (by omega), c.count_eq, ← c1, ← hx, ← hg, ← hu] at this
    simpa [alloc.vec.Vec.with_capacity, bytes] using congrArg R.τ.put this.symm

omit c h in
theorem fold_put (τ : Tower) {T : ℕ} (j : Fin T) (x : τ.E) (s : Fin T → Bytes) (hs : ∀ q, (s q).length = 32) :
    ((List.finRange T).filter (· ≠ j)).foldl (fun y q => List.zipWith (· ^^^ ·) y (s q)) (τ.put x) = τ.put (x + ∑ q with q ≠ j, τ.get (s q)) := by
  have : ∀ (l : List (Fin T)) x, l.foldl (fun y q => List.zipWith (· ^^^ ·) y (s q)) (τ.put x) = τ.put (x + (l.map fun q => τ.get (s q)).sum) := fun l => by
    induction l with
    | nil => simp
    | cons q l ih => intro x; rw [List.foldl_cons, ← put_add _ _ _ (hs q), ih]; simp [add_assoc]
  rw [this, ← List.sum_toFinset _ ((List.nodup_finRange T).filter _)]
  congr 3; ext; simp
theorem send_verdict_spec (hv : v.len = last L) (x) (hx : extVal R.τ x = delta L v.seen (mine R L v)) :
    Engine.send_verdict e p x ⦃ own out => extVal R.τ own = toward L v (R.table L) R.K.j R.K.j ∧ bytes out.val = R.said L v ⦄ := by
  unfold Engine.send_verdict
  have big := c.words.max; have hT := (chain_le c).2.1
  have sl : p.set.len.val = Γ.row.T := by simpa [nats] using congrArg List.length c.parts.set
  simp only [lift, bind_tc_ok]
  step as ⟨i, hi⟩
  step with planes_draw_spec c.words c.parts h.order (label_ok "pingo/coin-blind" (by simp)) e.g.to_slice (by simp) i (by omega) as ⟨bl, hbl⟩
  step with weight_of c as ⟨g, hg⟩
  step as ⟨i1, hi1⟩
  have eg : bytes e.g.to_slice.val = List.ofFn v.now := by simpa using h.digest
  rw [eg] at hbl
  have lp : Engine.send_verdict_loop ⟨0#usize, p.set.len⟩ e.layout e.order e.drawn e.at e.round e.g e.masked e.stage p.d p.set p.place p.seeds p.pairs
      x bl g ext.Ext.ZERO (alloc.vec.Vec.with_capacity U8 i1) ⦃ own out => extVal R.τ own = toward L v (R.table L) R.K.j R.K.j ∧
        bytes out.val = ((List.finRange _).filter (· ≠ R.K.j)).flatMap fun w => R.τ.put (toward L v (R.table L) w R.K.j) ⦄ := by
    unfold Engine.send_verdict_loop
    refine index_loop _ (fun k (z : ext.Ext × alloc.vec.Vec U8) => (R.K.j.val < k → extVal R.τ z.1 = toward L v (R.table L) R.K.j R.K.j) ∧
      bytes z.2.val = (((List.finRange _).take k).filter (· ≠ R.K.j)).flatMap fun w => R.τ.put (toward L v (R.table L) w R.K.j)) _ _ _ _ (by simp)
      ⟨by simp, rfl⟩ ?_ ?_
    · rintro t it it' ⟨own, out⟩ ht en ⟨q1, q2⟩
      have ht : t.val < Γ.row.T := sl ▸ ht
      simp only [Engine.send_verdict_loop.body, en, Engine.holds, bind_tc_ok, if_true, lift]
      step as ⟨i3, h3⟩
      step with element_spec c.words hbl i3 (by omega) (by omega) as ⟨b, hb⟩
      step as ⟨inp, hinp⟩
      step with times_spec R.τ b x as ⟨y, hy⟩
      step with scale_spec R.τ y g as ⟨u, hu⟩
      step with encode_spec R.τ u (alloc.vec.Vec.with_capacity U8 32#usize) (by simp [alloc.vec.Vec.with_capacity]; omega) as ⟨m1, hm1⟩
      step as ⟨a1, ha1⟩
      step with extend_spec inp a1.to_slice (by simp [hinp]; omega) as ⟨inp1, hinp1⟩
      simp only [alloc.vec.Vec.deref_mut, uncurry_apply_pair]
      refine spec_bind (pad_spec c (label_ok _ (by simp)) _ _) ?_
      intro s8 hs8
      have e1 : bytes m1.val = R.τ.put (Engine.Setting.blinded L v (R.table L) ⟨t.val, ht⟩ R.K.j) := by
        rw [hm1, hu, hy, hg, hb, hx, h3, Engine.Setting.blinded, mul_assoc]
        simp only [Rig.table, Ctx.ofGroup, ← Nat.mul_assoc]; rfl
      have l1 : m1.val.length = 32 := by simpa [bytes, put_length] using congrArg List.length e1
      have e2 : bytes s8.val = R.τ.put (toward L v (R.table L) ⟨t.val, ht⟩ R.K.j) := by
        have ei : bytes (alloc.vec.Vec.deref inp1).val = List.ofFn v.now ++ two t.val := by
          rw [deref_val, hinp1, hinp, ← eg, ← ha1]; simp [bytes]
        rw [hs8, ei, show m1.slice.length = 32 from l1, show bytes m1.slice.val = _ from e1, toward, ← Finset.filter_ne']
        simp only [Rig.table, Ctx.ofTwo]
        exact fold_put R.τ _ _ _ fun _ => by simp [Mldsa.read]
      have l8 : s8.val.length = 32 := by simpa [bytes, put_length] using congrArg List.length e2
      have dv : (alloc.vec.Vec.deref (⟨s8⟩ : alloc.vec.Vec U8)).val = s8.val := by rw [deref_val]; rfl
      have tk := List.take_succ_eq_append_getElem (show t.val < (List.finRange Γ.row.T).length by simpa using ht)
      have br : (if t = p.place then do let own2 ← ext.Ext.decode (alloc.vec.Vec.deref ⟨s8⟩); ok (own2, out, (⟨s8⟩ : alloc.vec.Vec U8))
          else do let out2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out (alloc.vec.Vec.deref ⟨s8⟩); ok (own, out2, ⟨s8⟩)) ⦃ o1 o2 _ =>
          (R.K.j.val < t.val + 1 → extVal R.τ o1 = toward L v (R.table L) R.K.j R.K.j) ∧ bytes o2.val =
            (((List.finRange _).take (t.val + 1)).filter (· ≠ R.K.j)).flatMap fun w => R.τ.put (toward L v (R.table L) w R.K.j) ⦄ := by
        have pl := c.parts.place
        rw [tk, List.filter_append, List.flatMap_append, List.getElem_finRange]
        split
        · rename_i eq
          have ej : (⟨t.val, ht⟩ : Place Γ) = R.K.j := Fin.ext (by rw [← pl, ← eq])
          step with decode_spec R.τ (alloc.vec.Vec.deref ⟨s8⟩) (by show _ ≤ List.length _; rw [dv, l8]) as ⟨o, ho⟩
          refine ⟨fun _ => ?_, by rw [← q2]; simp [← ej]⟩
          rw [ho, dv, e2, List.take_of_length_le (put_length _ _).le, get_put, ej]
        · rename_i ne
          have ej : (⟨t.val, ht⟩ : Place Γ) ≠ R.K.j := fun e => ne (UScalar.eq_of_val_eq (by rw [pl, ← e]))
          have ol : out.val.length ≤ 32 * 17 := by
            have := congrArg List.length q2
            rw [flat_length _ _ 32 fun _ => put_length _ _] at this
            have := (List.length_filter_le (fun w => decide (w ≠ R.K.j)) ((List.finRange Γ.row.T).take t.val))
            simp [bytes] at *; omega
          step with extend_spec out (alloc.vec.Vec.deref ⟨s8⟩) (by rw [dv]; omega) as ⟨o, ho⟩
          refine ⟨fun l => q1 (by have : t.val ≠ R.K.j.val := fun e => ej (Fin.ext e); omega), ?_⟩
          rw [ho, dv, ← q2, List.filter_cons_of_pos (by simpa using ej)]
          simpa [bytes] using e2
      refine spec_bind br ?_
      rintro ⟨o1, o2, o3⟩ ⟨a, b'⟩
      obtain ⟨_, w⟩ := wipe_ext b
      simp only [uncurry_apply_pair, w, bind_tc_ok]
      refine spec_bind (wipe _ (fun _ => ⟨_, rfl⟩) o3) fun _ _ => (spec_ok _).2 ⟨_, rfl, a, b'⟩
    · rintro it it' ⟨own, out⟩ en ⟨q1, q2⟩
      simp only [Engine.send_verdict_loop.body, en, bind_tc_ok, spec_ok]
      exact ⟨_, rfl, q1 (by rw [sl]; exact R.K.j.2), by rwa [List.take_of_length_le (by simp [sl])] at q2⟩
  step with lp as ⟨own, out, h1, h2⟩
  simp only [ct.open_slice, bind_tc_ok, spec_ok]
  refine ⟨h1, ?_⟩
  rw [h2, Rig.said, send, if_neg (by omega)]
  exact List.flatMap_congr fun w hw => by beta_reduce; rw [if_neg (by simpa using (List.mem_filter.1 hw).2)]

end Refine.Pingo.Eng
