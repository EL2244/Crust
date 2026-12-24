import Refine.Ogive.Proof.Circuit.WiresSend
/-! # The wires of a layer that need no message -/
noncomputable section
namespace Refine.Ogive
set_option linter.unusedSectionVars false
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust ogive
open Common hiding fixed part
open Fips204 (part)
open Refine.Mldsa (Poly SignedPoly AllRed)
open Rime.Tie (vz In)
open Desk (vec_index slice_index vec_part part_get nats_get get_set)
open Chain (uadd umul window)
variable [X : ogive.Ext] {φ : Fns} {ρ : Row} {x : wires.Wires} {W : Wires} {s : ℕ}
namespace Wire
omit X in
theorem Put.trans {u v z : List U8} {w k : ℕ} {f g : ℕ → Bool} (a : Put u v w k f) (b : Put v z w k g) : Put u z w k g :=
  ⟨b.1.trans a.1, fun j n hn => by rw [b.2 j n hn, a.2 j n hn]; split <;> rfl⟩
omit X in
theorem Put.same {v : List U8} {w k : ℕ} {f : ℕ → Bool} (h : ∀ n < 8 * w, cell v w k n = f n) : Put v v w k f :=
  ⟨rfl, fun j n hn => by split; exacts [by rw [← h n hn, ‹j = k›], rfl]⟩
theorem add_spec (y : wires.Wires) (wire z side : Usize) (hz : z.val < wire.val) (hw : wire.val < 2048) (h2 : side.val < 2) (w5 : y.w.val ≤ 512)
    (r : (2 * wire.val + side.val) * y.w.val + y.w.val ≤ y.values.val.length) (big : y.values.val.length ≤ 2 ^ 21) :
    wires.Wires.add y wire z side ⦃ u => u = { y with values := u.values } ∧ Put y.values.val u.values.val y.w.val (2 * wire.val + side.val)
      fun n => cell y.values.val y.w.val (2 * wire.val + side.val) n ^^ cell y.values.val y.w.val (2 * z.val + side.val) n ⦄ := by
  have lt := block_le y.w.val (show 2 * z.val + side.val < 2 * wire.val + side.val by omega)
  unfold wires.Wires.add
  refine spec_bind (at_spec y wire side hw h2 w5) fun p hp => spec_bind (at_spec y z side (by omega) h2 w5) fun q hq => ?_
  simp only [lift, alloc.vec.Vec.deref_mut, bind_tc_ok, Std.uncurry_apply_pair]
  refine spec_bind (core.slice.Slice.split_at_mut.spec _ p (by show p.val ≤ y.values.val.length; omega)) ?_
  rintro ⟨⟨before, after⟩, back⟩ ⟨l1, l2, e1, e2, e3⟩
  simp only [Std.uncurry_apply_pair]
  replace e1 : before.val = y.values.val.take p.val := e1
  replace e2 : after.val = y.values.val.drop p.val := e2
  replace l1 : before.val.length = p.val := l1
  replace l2 : after.val.length = y.values.val.length - p.val := l2
  refine spec_bind (Pₘ := fun t => t.val.length = after.val.length ∧ (∀ j < y.w.val, t.val[j]! = after.val[j]! ^^^ before.val[q.val + j]!) ∧
    ∀ j, y.w.val ≤ j → t.val[j]! = after.val[j]!) ?_ fun t ⟨t1, t2, t3⟩ => (spec_ok _).2 ⟨rfl, ?_⟩
  · unfold wires.Wires.add_loop
    refine spec_mono (Rime.Tie.fill_list (fun s : Slice U8 => s.val) _ (fun k u => u = after.val[k]! ^^^ before.val[q.val + k]!) _ _ after
      (by simp) (by show y.w.val ≤ after.val.length; omega) ?_ ?_) fun t ⟨a, b, c⟩ => ⟨a, fun j hj => b j (by simp) hj, fun j hj => c j (.inr hj)⟩
    · intro k it it' u _ hk e l _ rest
      simp only [wires.Wires.add_loop.body, e, bind_tc_ok, lift]
      refine spec_bind (uadd _ _ (by omega)) fun i hi => spec_bind (slice_index before i (by omega)) fun a ha => ?_
      refine spec_bind (slice_index u k (by omega)) fun b hb => spec_bind (slice_set u k _ (by omega)) fun z hz => (spec_ok _).2 ⟨z, _, ?_, hz, rfl⟩
      rw [ha, hb, hi, rest k.val (.inr le_rfl)]
    · intro it it' u e
      simp [wires.Wires.add_loop.body, e]
  have e4 : (back (before, t)).val = before.val ++ t.val := (e3 before t l1 (t1.trans l2)).1
  have e5 : t.val = t.val.take y.w.val ++ y.values.val.drop (p.val + y.w.val) := by
    conv_lhs => rw [← List.take_append_drop y.w.val t.val]
    congr 1
    refine Rime.Tie.ext_get (by simp; omega) fun j hj => ?_
    have := t3 (y.w.val + j) (by omega)
    simp only [List.getElem!_eq_getElem?_getD, List.getElem?_drop, e2, Nat.add_assoc] at this ⊢
    exact this
  show Put _ (back (before, t)).val _ _ _
  rw [e4, e5, e1, ← List.append_assoc, hp]
  refine put_of (by simp; omega) r fun n hn => ?_
  rw [take_get _ (by omega), t2 _ (by omega), testBit_xor, e1, e2, take_get _ (by omega), cell, cell, ← hp, ← hq]
  simp only [List.getElem!_eq_getElem?_getD, List.getElem?_drop]
/-- The values v hold the pieces that K names, and zeros elsewhere. -/
def Has (x : wires.Wires) (W : Wires) (v : List U8) (K : ℕ → ℕ → Bool) : Prop := v.length = x.values.val.length ∧
  ∀ i < W.program.ops.length, ∀ sd < 2, ∀ n < 8 * x.w.val, cell v x.w.val (2 * i + sd) n = (K i sd && W.bit sd i n)
theorem linear_spec (h : IsWires ρ x W s) (v : alloc.vec.Vec U8) {K : ℕ → ℕ → Bool} (hv : Has x W v.val K) (wire side : Usize)
    (hw : wire.val < W.program.ops.length) (h2 : side.val < 2) (k1 : K wire.val side.val = W.program.ops[wire.val]!.isDot)
    (k2 : ∀ z < wire.val, W.program.layer[z]! ≤ W.program.layer[wire.val]! → K z side.val) :
    wires.Wires.linear { x with values := v } wire side ⦃ u => u = { x with values := u.values } ∧
      Has x W u.values.val fun i sd => (i = wire.val ∧ sd = side.val) || K i sd ⦄ := by
  have hc := h.sound
  obtain ⟨a1, -, a3, -, -, a6, -⟩ := sizes h
  obtain ⟨r1, r2⟩ := room h hw h2
  rw [← hv.1] at r1 r2
  have rd := hc.reads _ hw
  have be (n : ℕ) := bit_eq hc side.val n hw
  have grp : (x.groups.val[side.val]!).val = (W.p + 2 * side.val) % 3 := by
    have := h.groups
    rw [← word_get _ (by simpa using h2), this.2]
    obtain e | e : side.val = 0 ∨ side.val = 1 := by omega
    · rw [e]; simp; omega
    · rw [e]; simp
  have old (n : ℕ) (hn : n < 8 * x.w.val) := hv.2 _ hw _ h2 n hn
  unfold wires.Wires.linear
  refine spec_bind (at_spec _ wire side (by omega) h2 a1) fun p hp => ?_
  dsimp only at hp ⊢
  step as ⟨o, ho⟩
  have eo : W.program.ops[wire.val]! = opOf o := by rw [ho, ← h.program.1]; simp [programOf, show wire.val < x.program.ops.val.length by omega]
  rw [eo] at rd be k1
  refine spec_bind (Pₘ := fun r => ∃ f, Put v.val r.1.val x.w.val (2 * wire.val + side.val) f ∧
    (∀ z ∈ nats r.2.val, z < wire.val ∧ W.program.layer[z]! ≤ W.program.layer[wire.val]!) ∧
    ∀ n < 8 * x.w.val, (nats r.2.val).foldl (fun s z => s ^^ W.bit side.val z n) (f n) = W.bit side.val wire.val n) ?_ ?_
  · cases o with
    | Fresh f =>
      obtain ⟨e1, e2⟩ := h.rand _ h2
      have := block_le x.w.val (show f.val < W.program.rands from rd.1)
      have : W.program.rands * x.w.val ≤ 2048 * 512 := Nat.mul_le_mul hc.sizes.2.2.1 a1
      simp only [shared_mul]
      refine spec_bind (uadd _ _ (by omega)) fun q hq => spec_bind (window v p q (by omega) (by omega)) ?_
      rintro ⟨u, back⟩ ⟨u1, u2⟩
      simp only [Std.uncurry_apply_pair]
      refine spec_bind (pair_read _ side h2) fun w hw' => spec_bind (umul _ _ (by omega)) fun i hi => spec_bind (umul _ _ (by omega)) fun i' hi' => ?_
      rw [← e1, bytes_length, ← hw'] at e2
      refine spec_bind (uadd _ _ (by omega)) fun j hj => spec_bind (vec_part w i j x.w.val (by omega) (by omega)) fun z hz => ?_
      have lz : z.val.length = x.w.val := by rw [hz]; exact part_length _ (by omega)
      refine spec_bind (core.slice.Slice.copy_from_slice.step_spec _ _ z (by rw [Slice.length, Slice.length, u1, lz]; simp; omega)) fun z' e' => ?_
      subst z'
      have put := put_of lz (v := v.val) (k := 2 * wire.val + side.val) (f := W.bit side.val wire.val) r1 fun n hn => by
        rw [hz, part_get _ _ _ _ (by omega), hi, ← cell, ← cell_bitAt, h.count.1, hw', e1, be]; rfl
      rw [← hp, ← hq, ← u2 z (by omega)] at put
      exact (spec_ok _).2 ⟨_, put, by simp [nats], by simp [nats]⟩
    | One =>
      refine spec_bind (uadd _ _ (by omega)) fun q hq => spec_bind (window v p q (by omega) (by omega)) ?_
      rintro ⟨u, back⟩ ⟨u1, u2⟩
      simp only [Std.uncurry_apply_pair]
      have lu : u.length = x.w.val := by rw [Slice.length, u1]; simp; omega
      have fill (c : U8) (hb : ∀ k < 8, c.val.testBit k = decide ((W.p + 2 * side.val) % 3 = 0)) : (do
          let s1 ← core.slice.Slice.fill core.clone.CloneU8 u c
          ok (back s1, alloc.vec.Vec.new Usize) : Result _) ⦃ r => ∃ f, Put v.val r.1.val x.w.val (2 * wire.val + side.val) f ∧
          (∀ z ∈ nats r.2.val, z < wire.val ∧ W.program.layer[z]! ≤ W.program.layer[wire.val]!) ∧
          ∀ n < 8 * x.w.val, (nats r.2.val).foldl (fun s z => s ^^ W.bit side.val z n) (f n) = W.bit side.val wire.val n ⦄ := by
        refine spec_bind (core.slice.Slice.fill.spec _ u c ((spec_ok _).2 rfl)) fun z ⟨z1, z2⟩ => ?_
        have put := put_of (z1.trans lu) (v := v.val) (k := 2 * wire.val + side.val) (f := W.bit side.val wire.val) r1 fun n hn => by
          rw [z2, lu, getElem!_pos _ _ (by simp; omega), List.getElem_replicate, hb _ (by omega), be]; rfl
        rw [← hp, ← hq, ← u2 z (by have : z.val.length = _ := z1.trans lu; omega)] at put
        exact (spec_ok _).2 ⟨_, put, by simp [nats], by simp [nats]⟩
      refine spec_bind (pair_read _ side h2) fun g hg => ?_
      rw [← hg] at grp
      split
      · rename_i c
        refine fill _ fun k hk => ?_
        rw [← grp, c]; revert k; decide
      · rename_i c
        refine fill _ fun k hk => ?_
        rw [← grp, decide_eq_false fun e : g.val = 0 => c (UScalar.eq_of_val_eq e)]; simp
    | Only z g =>
      refine spec_bind (pair_read _ side h2) fun i hi => ?_
      rw [← hi] at grp
      simp only [lift, bind_tc_ok]
      refine spec_bind (alloc.vec.from_elem_spec _ _ _ rfl) fun t ⟨t1, _⟩ => (spec_ok _).2
        ⟨fun _ => false, .same fun n hn => by rw [old n hn, k1]; rfl, ?_, fun n hn => ?_⟩
      · intro a ha
        simp only [t1, nats, List.map_replicate, List.mem_replicate] at ha
        rw [ha.2]; exact rd
      · rw [be, t1, ← grp]
        by_cases c : i = g
        · simp [c, nats, opOf, show (core.convert.num.FromUsizeBool.from true).val = 1 from rfl]
        · have : ¬ g.val = i.val := fun e => c (UScalar.eq_of_val_eq e.symm)
          simp [c, nats, opOf, this, show (core.convert.num.FromUsizeBool.from false).val = 0 from rfl]
    | Sum l =>
      simp only [vec_clone' core.clone.CloneUsize (fun _ => rfl), bind_tc_ok]
      exact (spec_ok _).2 ⟨fun _ => false, .same fun n hn => by rw [old n hn, k1]; rfl, rd, fun n hn => (be n).symm⟩
    | Dot l => exact (spec_ok _).2 ⟨W.bit side.val wire.val, .same fun n hn => by rw [old n hn, k1]; rfl, by simp [nats], by simp [nats]⟩
  rintro ⟨w, terms⟩ ⟨f, p1, p2, p3⟩
  simp only [Std.uncurry_apply_pair] at p1 p2 p3 ⊢
  unfold wires.Wires.linear_loop
  refine index_loop _ (fun k (u : wires.Wires) => u = { x with values := u.values } ∧ Put v.val u.values.val x.w.val (2 * wire.val + side.val)
    fun n => ((nats terms.val).take k).foldl (fun s z => s ^^ W.bit side.val z n) (f n)) _ _ _ _ (by simp) ⟨rfl, p1⟩ ?_ ?_
  · rintro a it it' u ha e ⟨h0, h1⟩
    replace ha : a.val < terms.val.length := by simpa using ha
    have la : a.val < (nats terms.val).length := by simpa using ha
    have ew : u.w = x.w := by rw [h0]
    simp only [wires.Wires.linear_loop.body, e, bind_tc_ok]
    step as ⟨z, hz⟩
    have ez : (nats terms.val)[a.val] = z.val := by simp [nats, hz]
    obtain ⟨d1, d2⟩ := p2 _ (ez ▸ List.getElem_mem la)
    refine spec_bind (add_spec u wire z side d1 (by omega) h2 (ew ▸ a1) (by rw [ew, h1.1]; exact r1) (h1.1 ▸ r2)) fun u' ⟨g0, g1⟩ => ?_
    rw [ew] at g1
    refine (spec_ok _).2 ⟨_, rfl, by rw [g0, h0], h1.trans ⟨g1.1, fun j n hn => ?_⟩⟩
    rw [g1.2 j n hn]
    refine if_congr Iff.rfl ?_ rfl
    beta_reduce
    rw [h1.2 _ n hn, h1.2 (2 * z.val + side.val) n hn, if_pos rfl, if_neg (show ¬ 2 * z.val + side.val = _ by omega),
      hv.2 _ (d1.trans hw) _ h2 n hn, k2 _ d1 d2, List.take_add_one, List.getElem?_eq_getElem la, List.foldl_append, ez]
    rfl
  · rintro it it' u e ⟨h0, h1⟩
    simp only [wires.Wires.linear_loop.body, e, bind_tc_ok]
    rw [show (alloc.vec.Vec.len terms).val = (nats terms.val).length by simp, List.take_length] at h1
    refine (spec_ok _).2 ⟨_, rfl, h0, h1.1.trans hv.1, fun i hi sd hd n hn => ?_⟩
    rw [h1.2 _ n hn]
    split
    · rename_i c
      obtain ⟨rfl, rfl⟩ : i = wire.val ∧ sd = side.val := by omega
      beta_reduce
      rw [p3 n hn]; simp
    · rename_i c
      beta_reduce
      rw [hv.2 i hi sd hd n hn, decide_eq_false fun k : i = wire.val ∧ sd = side.val => c (by rw [k.1, k.2]), Bool.false_or]
end Wire
open Wire
theorem settle_spec (h : IsWires ρ x W s) (layer : Usize) (hs : layer.val = s) :
    wires.Wires.settle x layer ⦃ r => IsWires ρ r W (s + 1) ⦄ := by
  obtain ⟨-, -, -, -, -, a6, -⟩ := sizes h
  unfold wires.Wires.settle wires.Wires.settle_loop
  refine index_loop _ (fun k (u : wires.Wires) => u = { x with values := u.values } ∧ Has x W u.values.val fun i _ =>
    W.program.ops[i]!.isDot || decide (W.program.layer[i]! < s) || decide (W.program.layer[i]! = s ∧ i < k)) _ _ _ _ (by simp)
    ⟨rfl, rfl, fun i hi sd hd n hn => by rw [known h hi hd (h.count.1 ▸ hn)]; simp⟩ ?_ ?_
  · rintro k it it' u hk e ⟨h0, h1⟩
    replace hk : k.val < W.program.ops.length := by simpa [a6] using hk
    simp only [wires.Wires.settle_loop.body, e, bind_tc_ok]
    rw [h0]
    refine spec_bind (layer_read h k hk) fun y hy => ?_
    split
    · rename_i c
      replace c : W.program.layer[k.val]! = s := by rw [← hy, c, hs]
      have dep (z : ℕ) (hz : z < k.val) (lo : W.program.layer[z]! ≤ W.program.layer[k.val]!) : (W.program.ops[z]!.isDot ||
          decide (W.program.layer[z]! < s) || decide (W.program.layer[z]! = s ∧ z < k.val)) = true := by
        simp only [Bool.or_eq_true, decide_eq_true_eq]; omega
      refine spec_bind (linear_spec h _ h1 k 0#usize hk (by simp) (by simp only [c]; simp) dep) fun u1 ⟨g0, g1⟩ => ?_
      rw [g0]
      refine spec_bind (linear_spec h _ g1 k 1#usize hk (by simp) (by simp only [c]; simp) fun z hz lo => by rw [dep z hz lo, Bool.or_true])
        fun u2 ⟨g2, g3⟩ => (spec_ok _).2 ⟨_, rfl, g2, g3.1, fun i hi sd hd n hn => ?_⟩
      rw [g3.2 i hi sd hd n hn]
      congr 1
      rw [Bool.eq_iff_iff]
      simp only [Bool.or_eq_true, decide_eq_true_eq, show (0#usize).val = 0 from rfl, show (1#usize).val = 1 from rfl]
      by_cases d : i = k.val
      · subst d; simp only [c]; simp; omega
      · generalize (W.program.ops[i]!.isDot = true) = A
        by_cases A <;> simp only [*, true_or, or_true, false_or, false_and] <;> omega
    · rename_i c
      replace c : W.program.layer[k.val]! ≠ s := fun d => c (UScalar.eq_of_val_eq (by rw [hy, d, hs]))
      refine (spec_ok _).2 ⟨_, rfl, rfl, h1.1, fun i hi sd hd n hn => ?_⟩
      rw [h1.2 i hi sd hd n hn]
      beta_reduce
      congr 2
      refine decide_eq_decide.2 (and_congr_right fun d => ?_)
      have : i ≠ k.val := fun e => c (e ▸ d)
      omega
  · rintro it it' u e ⟨h0, h1⟩
    simp only [wires.Wires.settle_loop.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [h0]
    refine ⟨h.row, h.program, h.groups, h.count, h.rand, h.blind, h1.1.trans h.size, fun i hi sd hd n hn => ?_⟩
    show bitAt (bytes u.values.val) _ = _
    rw [← h.count.1, cell_bitAt, h1.2 i hi sd hd n (h.count.1 ▸ hn)]
    beta_reduce
    rw [Bool.or_assoc]
    congr 2
    rw [Bool.eq_iff_iff]
    have : i < (alloc.vec.Vec.len x.program.ops).val := by simpa [a6] using hi
    simp only [Bool.or_eq_true, decide_eq_true_eq]; omega
end Refine.Ogive
