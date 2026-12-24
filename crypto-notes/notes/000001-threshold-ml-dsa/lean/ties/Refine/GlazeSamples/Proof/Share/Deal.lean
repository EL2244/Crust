import Refine.GlazeSamples.Proof.Share.Points
/-! # Step 3 -/
noncomputable section
namespace Refine.GlazeSamples.Share.Own
open GlazeLasting GlazeLasting.Setup GlazeLasting.Setup.Share
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust glaze_lasting Classical Finset
open Common (Bytes)
open Mldsa (Gives)
open Glaze (F Flow Runs Words64 Vec draws text)
open MoulinUnaided (Word fp_add fp_sub fp_zero fp_centred)
open MoulinUnaided.Wire (Holding packMod write_values_p)
open MoulinUnaided.Ring (big)
theorem runs_then {α β γ : Type} {x : Result α} {k : α → Result γ} {y : Option β} {P : α → β → Prop} {Q : γ → β → Prop} (h : Runs x y P)
    (h' : ∀ a v, P a v → k a ⦃ r => Q r v ⦄) : Runs (x >>= k) y Q :=
  Option.map_id' (x := y) ▸ Glaze.Runs.map h fun a v _ p => h' a v p
attribute [local irreducible] Glaze.Runs
variable [X : glaze_lasting_samples.Ext] [A : Arith.Laws] [L : Streams.Laws] {s : glaze_lasting_samples.setup.shape.Shape} {a : Ask} {p : pairs.Pairs} {π : Pairs}

theorem deal_spec (w64 : Words64) (hs : Shaped s a) (hp : PairsIs p π) (all : π.set = List.range a.N) (dg : Std.Array U8 64#usize) {v} (o : Slice U64)
    (w : Slice moulin_mpc.ring.int192.I192) (ho : Holding o.val v) (lv : v.length = 143360) (lw : w.length = (a.dealtBy π.place).length) :
    Runs (glaze_lasting_samples.setup.share.deal s p dg o w) (deal a π (bytes dg.val) v (w.val.map big)) fun r y => text r.1 = y.1 ∧ AreZ r.2.val y.2 ∧ y.2.length = 143360 := by
  have bg := wide w64
  have ⟨_, hT, hN, t2, tN, _, h32⟩ := hs
  have pl : π.place = p.place.val := by rw [hp.1]
  have own : p.place.val < a.N := by have := hp.2.2.2.2.1; rwa [all, List.length_range, pl] at this
  have s1 : Spells glaze_lasting_samples.setup.share.POINT "glaze-lasting/point" := by unfold glaze_lasting_samples.setup.share.POINT; exact spells _ (by simp)
  have s2 : Spells glaze_lasting_samples.setup.share.COVER "glaze-lasting/deal-cover" := by unfold glaze_lasting_samples.setup.share.COVER; exact spells _ (by simp)
  have few : w.val.length ≤ 143360 := Nat.le_trans (Nat.le_of_eq lw) (dealtBy_length _)
  have below := fun d x => dealtBy_lt (a := a) (d := d) (x := x)
  unfold glaze_lasting_samples.setup.share.deal deal
  dsimp only
  refine Glaze.Runs.bind (spread_spec hs hp all dg w (by omega)) fun u V _ ⟨l1, hu⟩ => ?_
  simp only [moulin_core.secret.Secret.new, moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref, moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut,
    alloc.vec.Vec.deref_mut, Std.lift, bind_tc_ok]
  refine Glaze.Runs.step (spec_mono (centred_spec o ho _ rfl) fun sh hsh => ?_)
  generalize hq : (fun j => decide (j = π.place ∨ ¬ a.Near π.place j)) = q at l1
  generalize eD : a.dealtBy = D at *
  rw [List.range_eq_range', List.length_map]
  refine runs_pure (g := fun x : Bytes × List ZQ × ℕ => (x.1, x.2.1)) ?_
  unfold glaze_lasting_samples.setup.share.deal_loop1
  have := Glaze.Runs.index_loop (fun x : Span × Vec (Vec zq.Zq) × Vec U8 × Usize × Vec zq.Zq =>
      glaze_lasting_samples.setup.share.deal_loop1.body p s.form s.threshold s.parties p.set p.place p.keys dg w x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2)
    (fun (t : Bytes × List ZQ × ℕ) j => (if j = π.place then some V[t.2.2]!
        else if a.Near j π.place then drawsQ (between π (bytes dg.val) "glaze-lasting/point" j π.place) (D j).length
        else (drawsQ (between π (bytes dg.val) "glaze-lasting/deal-cover" j π.place) (D j).length).map (·.map (-·))) >>= fun added =>
      (if j ≠ π.place ∧ ¬ a.Near π.place j then (drawsQ (between π (bytes dg.val) "glaze-lasting/deal-cover" π.place j) w.val.length).map fun c =>
        packZ (List.zipWith (· + ·) V[t.2.2]! c) else some []) >>= fun sent =>
      pure (t.1 ++ sent, addAt t.2.1 (D j) added, if j = π.place ∨ ¬ a.Near π.place j then t.2.2 + 1 else t.2.2))
    (fun j x t => x.1.val.length = u.val.length ∧ (∀ i, t.2.2 ≤ i → i < u.val.length → AreZ x.1.val[i]!.val V[i]!) ∧ text x.2.1 = t.1 ∧ x.2.1.val.length ≤ j * 2 ^ 22 ∧
      x.2.2.1.val = t.2.2 ∧ t.2.2 = ((List.range j).filter q).length ∧ AreZ x.2.2.2.val t.2.1 ∧ t.2.1.length = 143360)
    (fun r t => text r.1 = t.1 ∧ AreZ r.2.val t.2.1 ∧ t.2.1.length = 143360) 0#usize s.parties (u, alloc.vec.Vec.new U8, 0#usize, sh) ([], v.map fun y : F => (y.valMinAbs : ZQ), 0)
    (by simp) ⟨rfl, fun i _ c => (hu i c).1, rfl, by simp, rfl, rfl, hsh, by rw [List.length_map, lv]⟩ ?_ ?_
  · rw [hN] at this
    simpa only [ite_bind, UScalar.ofNatCore_val_eq, Nat.sub_zero] using this
  · rintro j it it' ⟨x, out, r, sh⟩ ⟨b, S, n⟩ - hj e ⟨k1, k2, k3, k4, k5, k6, k7, k8⟩
    rw [hN] at hj
    dsimp only at k1 k2 k3 k4 k5 k6 k7 k8 ⊢
    have room (c : q j.val) : r.val < u.val.length := by rw [l1, k5, k6]; exact count_le q hj c
    have le := filter_le q j.val
    simp only [glaze_lasting_samples.setup.share.deal_loop1.body, e, moulin_core.secret.Secret.new, moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref, moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut,
    alloc.vec.Vec.deref_mut, Std.lift, bind_tc_ok]
    refine Glaze.Runs.step (spec_mono (dealt_by_spec hs j (by omega)) fun dl hd => ?_)
    rw [eD] at hd
    have ld : dl.len.val = (D j.val).length := by rw [← hd]; simp [nats]
    refine Glaze.Runs.bind (Q := fun (z : Vec zq.Zq × Span) added => z.2 = it' ∧ AreZ z.1.val (addAt S (D j.val) added)) ?_ fun ⟨sh', _⟩ added _ ⟨rfl, g1⟩ => ?_
    · by_cases c : j = p.place
      · have := room (by simp [← hq, c, pl])
        rw [if_pos c, if_pos (by rw [c, pl])]
        refine Glaze.Runs.some ?_
        step as ⟨z, hz⟩
        have h1 := k2 r.val (by omega) this
        rw [getElem!_pos x.val _ (by omega), ← hz, k5] at h1
        step with add_at_spec sh.slice dl.deref z.deref k7 (by rw [deref_val, hd]) (by rw [deref_val]; exact h1)
          (fun _ => ⟨by rw [← k5, (hu _ this).2, c, ← pl]; exact lw.le, fun y m => k8 ▸ below _ y m⟩) as ⟨z', hz'⟩
        exact hz'
      rw [if_neg c, if_neg (pl ▸ mt (eq_iff_val ..).2 c)]
      refine Glaze.Runs.step (spec_mono (near_spec hs j p.place (by omega)) fun g hg => ?_)
      rw [← pl] at hg
      refine runs_then (P := fun (z : Vec zq.Zq) added => AreZ z.val (addAt S (D j.val) added)) ?_ fun z _ h => (spec_ok _).2 ⟨rfl, h⟩
      cases g
      · rw [if_neg (by simp), if_neg (by simpa using hg)]
        refine Glaze.Runs.step (spec_mono (between_spec hp all s2 j p.place ⟨hj, own⟩ dg) fun st hst => ?_)
        refine Glaze.Runs.map (ld ▸ pl ▸ drawn_spec st hst dl.len) fun z Z _ ⟨z1, z2⟩ => ?_
        step with take_at_spec sh.slice dl.deref z.deref k7 (by rw [deref_val, hd]) (by rw [deref_val]; exact z1) ⟨by rw [z2], fun y m => k8 ▸ below _ y m⟩ as ⟨z', hz'⟩
        exact hz'
      · rw [if_pos rfl, if_pos (hg.1 rfl), ← Option.map_id' (x := drawsQ _ _)]
        refine Glaze.Runs.step (spec_mono (between_spec hp all s1 j p.place ⟨hj, own⟩ dg) fun st hst => ?_)
        refine Glaze.Runs.map (ld ▸ pl ▸ drawn_spec st hst dl.len) fun z Z _ ⟨z1, z2⟩ => ?_
        step with add_at_spec sh.slice dl.deref z.deref k7 (by rw [deref_val, hd]) (by rw [deref_val]; exact z1) (fun _ => ⟨by rw [z2], fun y m => k8 ▸ below _ y m⟩) as ⟨z', hz'⟩
        exact hz'
    refine Glaze.Runs.bind (Q := fun (z : Vec (Vec zq.Zq) × Vec U8) sent => z.1.val.length = u.val.length ∧
      (∀ i, n + (if q j.val then 1 else 0) ≤ i → i < u.val.length → AreZ z.1.val[i]!.val V[i]!) ∧ text z.2 = b ++ sent ∧ z.2.val.length ≤ (j.val + 1) * 2 ^ 22) ?_
      fun ⟨x', out'⟩ sent _ ⟨g2, g3, g4, g5⟩ => Glaze.Runs.some ?_
    · have stay : x.val.length = u.val.length ∧ (∀ i, n + (if q j.val then 1 else 0) ≤ i → i < u.val.length → AreZ x.val[i]!.val V[i]!) ∧ text out = b ++ [] ∧
          out.val.length ≤ (j.val + 1) * 2 ^ 22 := ⟨k1, fun i c => k2 i (by omega), by simpa using k3, by rw [Nat.succ_mul]; exact Nat.le_add_right_of_le k4⟩
      by_cases c : j.val = π.place
      · rw [if_neg (mt bne_val.1 (not_not.2 (c.trans pl))), if_neg (by simp [c])]; exact Glaze.Runs.ok stay
      rw [if_pos (bne_val.2 (pl ▸ c))]
      refine Glaze.Runs.step (spec_mono (near_spec hs p.place j (by omega)) fun g hg => ?_)
      rw [← pl] at hg
      cases g
      swap
      · rw [if_pos rfl, if_neg (by simp [hg.1 rfl])]; exact Glaze.Runs.ok stay
      have far : ¬ a.Near π.place j.val := by simpa using hg
      have qj : q j.val := by simp [← hq, far]
      have := room qj
      rw [if_neg (by simp), if_pos ⟨c, far⟩, if_pos qj]
      apply Glaze.Runs.step
      step as ⟨z, hz, hb⟩
      obtain ⟨z, back⟩ := z
      dsimp only at hz hb
      have h1 := k2 r.val (by omega) this
      rw [getElem!_pos x.val _ (by omega), ← hz, k5] at h1
      have lz : V[n]!.length = w.val.length := k5 ▸ (hu _ this).2
      refine Glaze.Runs.step (spec_mono (between_spec hp all s2 p.place j ⟨own, hj⟩ dg) fun st hst => ?_)
      refine Glaze.Runs.map (pl ▸ drawn_spec st hst w.len) fun y Y _ ⟨y1, y2⟩ => ?_
      have y2 : Y.length = V[n]!.length := by rw [lz, y2]; simp
      step with add_all_spec z.slice y.deref h1 (by rw [deref_val]; exact y1) y2.le as ⟨z', hz'⟩
      rw [addAt_range _ _ y2] at hz'
      have lb : (back ⟨z'⟩).val.length = u.val.length := by rw [hb]; simpa using k1
      step as ⟨z2, e2⟩
      have e3 : z2.val = z'.val := by rw [e2]; simp [hb]
      have l3 : z2.val.length = w.val.length := by rw [e3, hz'.length, List.length_zipWith, y2, lz, min_self]
      step with A.pack z2.deref out (by rw [deref_val, e3]; exact hz') (by simp only [Slice.length, alloc.vec.Vec.length, deref_val]; omega) as ⟨o', ho'⟩
      refine ⟨lb, fun i c1 c2 => ?_, by rw [text, ho', ← text, k3], ?_⟩
      · rw [hb, alloc.vec.Vec.set_val_eq, set_get _ _ _ _ (by omega), if_neg (by omega)]; exact k2 i (by omega) c2
      · rw [← bytes_length, ho', List.length_append, bytes_length, packZ_length, ← hz'.length, ← e3, l3]; omega
    refine spec_bind (Pₘ := fun g : Bool => g = q j.val) ?_ fun g hg => ?_
    · by_cases c : j = p.place
      · rw [if_pos c]; simp [← hq, c, pl]
      · rw [if_neg c]
        refine spec_bind (near_spec hs p.place j (by omega)) fun g hg => (spec_ok _).2 ?_
        simp [← hq, ← pl ▸ hg, show j.val ≠ π.place from pl ▸ mt (eq_iff_val ..).2 c]
    have c := UScalar.cast_fromBool_val_eq .Usize g
    generalize UScalar.cast_fromBool .Usize g = y at c
    have cy : y.val = if q j.val then 1 else 0 := by rw [c, hg]; cases q j.val <;> rfl
    have cq : (if j.val = π.place ∨ ¬ a.Near π.place j.val then n + 1 else n) = n + if q j.val then 1 else 0 := by
      rw [← hq]; by_cases d : j.val = π.place ∨ ¬ a.Near π.place j.val <;> simp only [d, decide_true, decide_false, if_true, if_false, Bool.false_eq_true, Nat.add_zero]
    refine spec_bind (Usize.add_spec (by rw [cy]; split <;> omega)) fun r' hr => (spec_ok _).2 ⟨_, rfl, g2, cq ▸ g3, g4, g5, by rw [cq, hr, cy, k5], ?_, g1,
      by rw [addAt_length, k8]⟩
    rw [cq, filter_succ, List.length_append, k6]; cases q j.val <;> rfl
  · rintro it it' ⟨x, out, r, sh⟩ t e ⟨-, -, k3, -, -, -, k7, k8⟩
    simp only [glaze_lasting_samples.setup.share.deal_loop1.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, k3, k7, k8⟩

end Refine.GlazeSamples.Share.Own
