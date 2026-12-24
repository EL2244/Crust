import Refine.Yedoma.Proof.Layout.FollowDraw
/-! # The code follows steps 5 and 6 in one slot -/
set_option linter.unusedSectionVars false
namespace Refine.Yedoma.Proof.Laying
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow Rust yedoma Classical
open _root_.seed_engine.program (Wire Public Place Picks Family Ring Tie)
open Builder (on Makes)
open Deal (IsDealing Dealing pairs)
open Refine.Yedoma.Pure
variable [X : Engine] {c : gates.Builder} {b : Builder} {p : profile.Profile} {o : items.Order} {d : deal.Dealing} {D : Dealing}

variable (H : Deps)
include H
theorem thetas_f {P V u a} (run : Program.thetas P V u (.of c) = some (a, b)) {place v : Slice Wire} (ep : place.val = P)
    (ev : P.length ≤ v.val.length ∧ ∀ i (h : i < v.val.length), V[i]? = some v.val[i]) :
    layout.thetas c place v u false ⦃ r c' => r.val = a ∧ Builder.of c' = b ⦄ := by
  subst ep
  have hV : place.val.length ≤ V.length := by
    by_contra h
    have := ev.2 V.length (by omega)
    simp at this
  unfold layout.thetas layout.thetas_loop
  refine map_follows _ _ _ (fun x y t => x.2.val = y ∧ Builder.of x.1 = t) _ _ _ (by simp; omega) run ⟨rfl, rfl⟩ ?_ ?_
  · rintro i it it' ⟨c1, out⟩ y t z u' h e hy ⟨rfl, rfl⟩ r
    simp only [layout.thetas_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    rw [List.getElem_zip] at r
    replace h : i.val < place.val.length := by simp at h; omega
    dsimp only at hy r
    replace r := run_bind.1 r
    obtain ⟨w1, u1, r1, r⟩ := r
    replace r := run_bind.1 r
    obtain ⟨w2, u2, r2, r⟩ := r
    have := place.property
    have := ev.1
    step as ⟨x, hx⟩
    subst hx
    simp only [Bool.false_eq_true, if_false, bind_assoc_eq, bind_tc_ok, uncurry_apply_pair]
    step with and_f H r1 as ⟨y, g1, g2⟩
    obtain ⟨y1, c2⟩ := y
    simp only [bind_tc_ok, uncurry_apply_pair] at g1 g2 ⊢
    subst g1 g2
    step as ⟨w, hw⟩
    have : V[i.val] = w := by have := ev.2 i.val (by omega); rw [List.getElem?_eq_getElem (by omega)] at this; simpa [hw] using this
    rw [this] at r2
    step with xor_f H r2 as ⟨y2, c3, g3, g4⟩
    subst g3 g4
    step with open_f H r (r := 0#usize) rfl as ⟨y3, c4, g5, g6⟩
    step as ⟨o, ho⟩
    exact ⟨_, rfl, by simp [ho, g5], g6⟩
  · rintro it it' ⟨c1, out⟩ e h
    simpa [layout.thetas_loop.body, e] using h

theorem sorted_f {x : layout.Sort} {near : Wire × alloc.vec.Vec Wire} {V a} (run : Program.sorted (.of x) (near.1, near.2.val) V (.of c) = some (a, b))
    {v : Slice Wire} (ev : v.val = V) (hx : Fine (.of x)) (hg : Dig (.of x)) : layout.sorted c x near v false ⦃ r c' x' =>
      r.1.val = a.2.1 ∧ r.2 = a.2.2 ∧ Builder.of c' = b ∧ Lot.of x' = a.1 ∧ Fine a.1 ∧ Dig a.1 ⦄ := by
  subst ev
  have := big
  replace run := run_bind.1 run
  obtain ⟨_, _, qn1, run⟩ := run
  obtain ⟨n1, e⟩ := run_need.1 qn1
  cases e
  replace run := run_bind.1 run
  obtain ⟨r, u1, r1, run⟩ := run
  replace run := run_bind.1 run
  obtain ⟨_, _, r2, run⟩ := run
  obtain ⟨l0, e⟩ := run_entry.1 r2
  cases e
  replace run := run_bind.1 run
  obtain ⟨_, _, r3, run⟩ := run
  obtain ⟨l1, e⟩ := run_entry.1 r3
  cases e
  replace run := run_bind.1 run
  obtain ⟨_, _, qn2, run⟩ := run
  obtain ⟨⟨n2, n3, n4, n5, n6⟩, e⟩ := run_need.1 qn2
  cases e
  replace run := run_bind.1 run
  obtain ⟨θ, u2, r4, run⟩ := run
  replace run := run_bind.1 run
  obtain ⟨θ', u3, r5, run⟩ := run
  replace run := run_bind.1 (ite_bind run)
  obtain ⟨borrow, u4, r6, run⟩ := run
  replace run := run_bind.1 run
  obtain ⟨_, u5, r7, run⟩ := run
  cases run
  obtain ⟨w, v1⟩ := near
  have hc : x.count.val ≤ 64 := by have := hx.2; simp only [Lot.of] at this; omega
  obtain ⟨d0, d1, hd⟩ : ∃ d0 d1, x.digits.val = [d0, d1] := List.length_eq_two.1 (by simpa [Lot.of] using n6)
  have e0 : (Lot.of x).digits[0] = .of d0 := by simp [Lot.of, hd]
  have e1 : (Lot.of x).digits[1] = .of d1 := by simp [Lot.of, hd]
  rw [e0] at n2 r4 r5
  rw [e1] at r5
  rw [e0, e1]
  unfold layout.sorted
  dsimp only
  step with sort_f H (kind := x.kind) (w := w) (n := x.count) r1 (dv v1) hx.1 hc n1 as ⟨made, c1, g1, g2⟩
  subst g1 g2
  dsimp only [Digits.of] at n2 n3 n4 n5 r4 r5 r7
  have : x.digits.val.length = 2 := by simp [hd]
  step as ⟨y0, h0⟩
  have h0 : y0 = d0 := by simp [h0, hd]
  subst h0
  step as ⟨s1, hs1, _⟩
  step with same_vec (I := seed_engine.program.Wire.Insts.CoreCloneClone) (fun _ => rfl) s1 as ⟨pay, hpay⟩
  step as ⟨s2, hs2, _⟩
  step as ⟨s3, hs3, _⟩
  step as ⟨y1, h1⟩
  have h1 : y1 = y0 := by simp [h1, hd]
  subst h1
  step with thetas_f H r4 (place := s2) (v := s3) (by simp [hs2]) ⟨by simp [hs3]; omega, by simp [hs3]⟩ as ⟨t0, c2, g3, g4⟩
  subst g4
  step as ⟨y2, back, h2, hb⟩
  have h2 : y2 = y1 := by simp [h2, hd]
  subst h2
  step as ⟨s4, hs4, _⟩
  step as ⟨s5, hs5, _⟩
  have hv3 : (back { y2 with theta := t0 }).val = [{ y2 with theta := t0 }, d1] := by simp [hb, hd]
  have : (back { y2 with theta := t0 }).val.length = 2 := by simp [hv3]
  step as ⟨y3, h3⟩
  have h3 : y3 = d1 := by simp [h3, hv3]
  subst h3
  step with thetas_f H r5 (place := s4) (v := s5) (by simp [hs4]) ⟨by simp [hs5]; omega, by simp [hs5]⟩ as ⟨t1, c3, g5, g6⟩
  subst g6
  step as ⟨y4, back1, h4, hb1⟩
  have h4 : y4 = y3 := by simp [h4, hv3]
  subst h4
  have hv4 : (back1 { y4 with theta := t1 }).val = [{ y2 with theta := t0 }, { y4 with theta := t1 }] := by simp [hb1, hv3]
  step with kind_ne as ⟨k, hk⟩
  have l9 : pay.val.length = 9 := by simp [hpay, hs1]; omega
  have mid : (if k = true then do
        let i ← layout.Sort.lanes { x with digits := back1 { y4 with theta := t1 } }
        let (zeros, c5) ← gates.Builder.Insts.YedomaGatesGatesWirePublic.zeros c3 i
        let (w1, c6) ← gates.Builder.Insts.YedomaGatesGatesWirePublic.not c5 zeros
        let payload2 ← alloc.vec.Vec.push pay w1
        ok (c6, back1 { y4 with theta := t1 }, payload2)
      else ok (c3, back1 { y4 with theta := t1 }, pay)) ⦃ c4 v5 p1 =>
        Builder.of c4 = u4 ∧ v5 = back1 { y4 with theta := t1 } ∧ p1.val = pay.val ++ borrow ∧ borrow.length ≤ 1 ⦄ := by
    rw [run_ite] at r6
    split
    · next t =>
      rw [if_neg (by simpa [Lot.of] using hk.1 t)] at r6
      obtain ⟨z, _, r6, e⟩ := run_map.1 r6
      cases e
      obtain ⟨z0, u6, r8, r6⟩ := run_bind.1 r6
      step as ⟨n, hn⟩
      step with zeros_f H r8 (n := n) hn as ⟨z1, c5, g7, g8⟩
      subst g7 g8
      step with not_f H r6 as ⟨z2, c6, g9, g10⟩
      step as ⟨p2, hp2⟩
      simp [g10, hp2, g9]
    · next t =>
      rw [if_pos (by simpa [Lot.of] using mt hk.2 t)] at r6
      cases r6
      simp
  step with mid as ⟨c4, v5, p1, g7, g8, g9, g10⟩
  subst g7 g8
  step as ⟨s6, hs6, _⟩
  step with extend_spec' seed_engine.program.Wire.Insts.CoreCloneClone (fun _ => rfl) p1 s6 (by simp [g9, l9, hs6]; omega) as ⟨p2, hp2⟩
  step with output_f r7 as ⟨q, hq⟩
  refine ⟨by simp [hp2, g9, hpay, hs1, hs6], hq, by simp [Lot.of, hv4, Digits.of, g3, g5], hx, rfl, ?_⟩
  have := hg.2
  simpa [Lot.of, hd, Digits.of] using this

omit H in
theorem outputs_f {L u} (run : (L.forM fun w => on (Build.output w)) (.of c) = some (u, b)) {l : Slice Wire} (e : l.val = L) :
    layout.outputs c l ⦃ c' => Builder.of c' = b ⦄ := by
  subst e
  rw [forM_as_fold] at run
  unfold layout.outputs layout.outputs_loop
  refine list_follows _ _ _ (fun _ x _ u => Builder.of x = u) _ 0#usize _ _ (by simp) run rfl ?_ ?_
  · rintro k it it' c1 y u z u' - hk e rfl h r
    simp only [layout.outputs_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    step as ⟨w, hw⟩
    step with output_f (w := w) (by simpa [hw] using r) as ⟨q, hq⟩
    exact ⟨_, rfl, hq⟩
  · rintro it it' q e h
    simpa [layout.outputs_loop.body, e] using h

variable (hd : IsDealing d D) (hp : (Profile.of p).Valid)
include hd hp
theorem masked_f {l : layout.Slot} {Y a} (run : Program.masked (.of p) D (.of l) Y (.of c) = some (a, b))
    {pay : Slice (alloc.vec.Vec Wire)} (e : columnsOf pay.val = Y) : layout.masked c d p l pay ⦃ r c' => r.val = a ∧ Builder.of c' = b ⦄ := by
  subst e
  have := big
  replace run := run_bind.1 run
  obtain ⟨_, _, qn1, run⟩ := run
  obtain ⟨⟨n1, n2, n3, n4⟩, e⟩ := run_need.1 qn1
  cases e
  replace run := run_bind.1 run
  obtain ⟨there, u1, r1, run⟩ := run
  replace run := run_bind.1 run
  obtain ⟨payload, u2, r2, run⟩ := run
  replace run := run_bind.1 run
  obtain ⟨words, u3, r3, run⟩ := run
  replace run := run_bind.1 run
  obtain ⟨folded, u4, r4, run⟩ := run
  replace run := run_bind.1 run
  obtain ⟨here, u5, r5, run⟩ := run
  unfold layout.masked
  dsimp only
  step with ((H.lanes H.h64).1 l.masks).1 (n1.le.trans lanes_le) as ⟨n, hn⟩
  step with served_spec l.mask_of.deref n (by simpa [dv, Slot.of, nats] using n2)
    (fun i hi => hn ▸ n3 _ (List.mem_map_of_mem (dv l.mask_of ▸ hi))) as ⟨v, hv⟩
  step with fixed_f H r1 (l := v) (by rw [hv, dv, hn]; rfl) as ⟨there', c1, g1, g2⟩
  subst g1 g2
  have loop' : layout.masked_loop ⟨0#usize, 11#usize⟩ c1 pay there' (alloc.vec.Vec.new _) ⦃ c' o => Builder.of c' = u2 ∧ o.val = payload ⦄ := by
    unfold layout.masked_loop
    refine map_follows _ _ _ (fun x y t => Builder.of x.1 = t ∧ x.2.val = y) _ _ _ (by simp) r2 ⟨rfl, rfl⟩ ?_ ?_
    · rintro i it it' ⟨c2, out⟩ y t z u h e hy ⟨rfl, rfl⟩ r
      simp only [layout.masked_loop.body, e, bind_tc_ok, uncurry_apply_pair]
      rw [List.getElem_range] at r
      replace h : i.val < 11 := by simpa using h
      dsimp only at hy
      step with column_spec pay i (fun x hx => by have := n4 _ (List.mem_map_of_mem hx); omega) as ⟨col, hcol⟩
      step with pick_f r ((dv col).trans hcol) as ⟨w, q, g3, g4⟩
      step as ⟨o, ho⟩
      exact ⟨_, rfl, g4, by simp [ho, g3]⟩
    · rintro it it' ⟨c2, out⟩ e h
      simpa [layout.masked_loop.body, e] using h
  step with loop' as ⟨c2, o, g3, g4⟩
  subst g3
  step with words_f H hd r3 (l := l.masks) rfl as ⟨w, c3, g5, g6, g7⟩
  subst g5 g6
  step with code_f H hp as ⟨code, hc⟩
  step with mask_f H hc hp.known w g7 r4 ((dv o).trans g4) as ⟨f, c4, g8, g9⟩
  subst g9
  have cl : alloc.vec.CloneVec.clone core.clone.CloneU32 l.mask_of = ok l.mask_of := by
    obtain ⟨s', e, h⟩ := spec_imp_exists (Slice.clone_spec (clone := core.clone.CloneU32.clone) (s := l.mask_of.slice) fun _ _ => rfl)
    simp [alloc.vec.CloneVec.clone, e, ← h]
  simp only [cl, bind_tc_ok]
  step with fixed_f H r5 (l := l.mask_of) rfl as ⟨here', c5, g10, g11⟩
  subst g10 g11
  exact pick_each_f run ((dv f).trans g8)

theorem slots_f {l : layout.Slot} {N V a} (run : Program.tabled (.of p) D (.of l) N V (.of c) = some (a, b))
    {near : Slice (Wire × alloc.vec.Vec Wire)} {v : Slice (alloc.vec.Vec Wire)} (en : flagsOf near.val = N) (ev : columnsOf v.val = V)
    (hs : SmallLots (Slot.of l).lots) (hg : ∀ z ∈ (Slot.of l).lots, Dig z) : layout.slots c d p l near v false ⦃ c' l' =>
      Builder.of c' = b ∧ Slot.of l' = a ∧ SmallLots a.lots ∧ ∀ z ∈ a.lots, Dig z ⦄ := by
  subst en ev
  have := big
  replace run := run_bind.1 run
  obtain ⟨all, u1, r1, run⟩ := run
  replace run := run_bind.1 run
  obtain ⟨n, u2, r2, run⟩ := run
  replace run := run_bind.1 run
  obtain ⟨live, u3, r3, run⟩ := run
  replace run := run_bind.1 run
  obtain ⟨_, _, qn1, run⟩ := run
  obtain ⟨n1, e⟩ := run_need.1 qn1
  cases e
  replace run := run_bind.1 run
  obtain ⟨⟨high, low⟩, u4, r4, run⟩ := run
  replace run := run_bind.1 run
  obtain ⟨_, u5, r5, run⟩ := run
  cases run
  rw [show (Slot.of l).lots = l.sorts.val.map Lot.of from rfl] at r1
  have h3 : l.sorts.val.length ≤ 3 := by simpa [Slot.of] using hs.1
  have len : all.length = l.sorts.val.length := by simpa using mapM_length r1
  unfold layout.slots
  have loop' : layout.slots_loop ⟨0#usize, alloc.vec.Vec.len l.sorts⟩ c l.sorts near v false (alloc.vec.Vec.new _) (alloc.vec.Vec.new _)
      ⦃ c' s f g => Builder.of c' = u1 ∧ s.val.map Lot.of = all.map (·.1) ∧ columnsOf f.val = all.map (·.2.1) ∧
        runs g.val = all.map (fun y => (y.2.2, 0, y.1.lanes)) ∧ ∀ z ∈ all, Fine z.1 ∧ Dig z.1 ⦄ := by
    unfold layout.slots_loop
    refine map_follows _ _ _ (fun x y u => Builder.of x.1 = u ∧ Upto Lot.of l.sorts.val y.length x.2.1.val (y.map (·.1)) ∧
      columnsOf x.2.2.1.val = y.map (·.2.1) ∧ runs x.2.2.2.val = y.map (fun y => (y.2.2, 0, y.1.lanes)) ∧ ∀ z ∈ y, Fine z.1 ∧ Dig z.1)
      _ _ _ (by simp) r1 ⟨rfl, .start, rfl, rfl, by simp⟩ ?_ ?_
    · rintro i it it' ⟨c1, s, f, g⟩ y u z u' hi e hy ⟨rfl, h1, h2, h2', h4⟩ r
      simp only [layout.slots_loop.body, e, bind_tc_ok, uncurry_apply_pair]
      rw [List.getElem_zipIdx, List.getElem_map, zero_add] at r
      replace hi : i.val < l.sorts.val.length := by simpa using hi
      dsimp only at h1 h2 h2' r
      replace r := run_bind.1 r
      obtain ⟨_, _, r6, r⟩ := r
      obtain ⟨l1, e1⟩ := run_entry.1 r6
      cases e1
      replace r := run_bind.1 r
      obtain ⟨_, _, r7, r⟩ := r
      obtain ⟨l2, e2⟩ := run_entry.1 r7
      cases e2
      rw [List.getElem_map] at r
      simp only [columnsOf, List.length_map] at l1 l2
      rw [hy] at h1
      have hl := h1.length hi.le
      have mem := List.mem_map_of_mem (f := Lot.of) (List.getElem_mem hi)
      have : f.val.length ≤ 3 := by have := congrArg List.length h2; simp only [columnsOf, List.length_map] at this; omega
      have : g.val.length ≤ 3 := by have := congrArg List.length h2'; simp only [runs, List.length_map] at this; omega
      step as ⟨x1, back, hx1, hb⟩
      rw [h1.get hi] at hx1
      subst hx1
      step as ⟨q, hq⟩
      subst hq
      step as ⟨w, hw⟩
      step with sorted_f H r (v := w.deref) (by simp [dv, hw, columnsOf]) (hs.2 _ mem) (hg _ mem) as ⟨o, c3, x3, g8, g8', g9, g10, g11, g12⟩
      obtain ⟨o1, o2⟩ := o
      dsimp only at g8 g8' ⊢
      step as ⟨f', hf'⟩
      have hv : (back x3).val = s.val.set i.val x3 := by simp [hb]
      have : i.val < (back x3).val.length := by simp [hv]; omega
      step as ⟨x4, hx4⟩
      have : x4 = x3 := by simp [hx4, hv]
      subst this
      have : x4.count.val ≤ 64 := by have := g11.2; rw [← g10] at this; simp only [Lot.of] at this; omega
      step as ⟨k, hk⟩
      step as ⟨g', hg'⟩
      refine ⟨_, rfl, g9, by simpa [hv, hy, g10] using h1.set hi x4, by simpa [hf', columnsOf, g8] using h2,
        by simpa [hg', runs, g8', hk, g10] using h2', List.forall_mem_append.2 ⟨h4, List.forall_mem_singleton.2 ⟨g11, g12⟩⟩⟩
    · rintro it it' ⟨c1, s, f, g⟩ e ⟨h1, h2, h3⟩
      simp only [layout.slots_loop.body, e, bind_tc_ok, uncurry_apply_pair]
      exact spec_of_eq rfl ⟨_, rfl, h1, h2.done len, h3⟩
  step with loop' as ⟨c1, s, f, g, g1, g2, g3, g4, g5⟩
  subst g1
  step with masked_f H hd hp (l := { l with sorts := s }) r2 ((congrArg columnsOf (dv f)).trans g3) as ⟨m, c2, g6, g7⟩
  subst g7
  step with concat_f H r3 ((congrArg runs (dv g)).trans g4) as ⟨lv, c3, g8, g9⟩
  subst g8 g9
  step with tables_f H r4 ((dv m).trans g6) n1 as ⟨hi, lo, c4, g12, g13, g11⟩
  subst g11
  rw [forM_as_fold, List.foldlM_append, ← forM_as_fold] at r5
  obtain ⟨_, u6, r6, r5⟩ := run_bind.1 r5
  step with outputs_f r6 ((dv hi).trans g12) as ⟨c5, g14⟩
  subst g14
  step with outputs_f (by rw [forM_as_fold]; exact r5) ((dv lo).trans g13) as ⟨c6, g15⟩
  exact ⟨g15, by simp_all [Slot.of], ⟨by simp; omega, List.forall_mem_map.2 fun z h => (g5 z h).1⟩,
    List.forall_mem_map.2 fun z h => (g5 z h).2⟩

theorem round_f {N a} {r : layout.Rounding} (run : Program.round (.of p) D N (.of r) (.of c) = some (a, b)) {n : Usize} (en : n.val = N)
    (hn : N ≤ 64) : layout.round c d p r n ⦃ f c' r' => (f.1, f.2.val) = a.2 ∧ Builder.of c' = b ∧ Rounding.of r' = a.1 ⦄ := by
  subst en
  replace run := run_bind.1 run
  obtain ⟨words, u1, r1, run⟩ := run
  replace run := run_bind.1 run
  obtain ⟨_, _, qn1, run⟩ := run
  obtain ⟨n1, e⟩ := run_need.1 qn1
  cases e
  replace run := run_bind.1 run
  obtain ⟨_, _, m1, run⟩ := run
  cases run_modify.1 m1
  replace run := run_bind.1 run
  obtain ⟨⟨w1, flag, payload⟩, u2, r2, run⟩ := run
  replace run := run_bind.1 run
  obtain ⟨_, _, m2, run⟩ := run
  cases run_get.1 m2
  replace run := run_bind.1 run
  obtain ⟨_, _, m3, run⟩ := run
  cases run_modify.1 m3
  replace run := run_bind.1 run
  obtain ⟨picks, u3, r3, run⟩ := run
  replace run := run_bind.1 run
  obtain ⟨pay, u4, r4, run⟩ := run
  replace run := run_bind.1 run
  obtain ⟨fl, u5, r5, run⟩ := run
  cases run
  unfold layout.round
  step with words_f H hd r1 (l := r.lines) rfl as ⟨w, c1, g1, g2, g3⟩
  subst g1 g2
  step with ((H.lanes H.h64).1 r.lines).1 (n1.le.trans lanes_le) as ⟨k, hk⟩
  step as ⟨v, hv⟩
  step with code_f H hp as ⟨code, hc⟩
  step with rounding_f H (c := { c1 with runs := v }) hc hp.known w g3
    (by rw [hk] at hv; simpa only [Builder.of, ← hv, pairs, Rounding.of] using r2) as ⟨made, c3, g4, g5, g6⟩
  subst g6
  step with core.mem.take_spec (alloc.vec.Vec.Insts.CoreDefaultDefault _) c3.tops (alloc.vec.Vec.new _) rfl as ⟨t1, t2, ht⟩
  cases ht
  step as ⟨v3, hv3⟩
  step with fixed_f H (c := { c3 with tops := alloc.vec.Vec.new _ }) r3 hv3 as ⟨by', c4, g7, g8⟩
  subst g7 g8
  step with pick_each_f r4 ((dv made.payload).trans g5) as ⟨o, c5, g9, g10⟩
  subst g10
  step as ⟨s, hs⟩
  step with pick_f r5 (s := s) (by simp [hs, g4]) as ⟨z, q, g11, g12⟩
  simp only [g11, g9, g12, true_and]
  first | rfl | simp [Rounding.of, Builder.of]
end Refine.Yedoma.Proof.Laying
