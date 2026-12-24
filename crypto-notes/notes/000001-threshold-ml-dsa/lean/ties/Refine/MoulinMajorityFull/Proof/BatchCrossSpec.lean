import Refine.MoulinMajorityFull.Proof.BatchCross
import Refine.MoulinMajorityFull.Proof.BatchTies
import Refine.MoulinMajorityFull.Proof.GateOut
import Moulin.Proof.Signer.Whole.Base
open Moulin Moulin.Proof moulin_majority_full.program
open moulin_majority_full.ntt moulin_majority_full.params
noncomputable section
namespace Refine.MoulinMajorityFull.Batch
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow moulin_majority_full Moulin.Proof MoulinMajority Refine.MoulinMajorityFull.Prog Refine.MoulinMajorityFull.Circ Classical
open moulin_majority_full.program (Program)

def scaleAtRow (r : Row) (a : ℕ) : Fp := ((if a / 256 < 5 then r.sc1 else r.sc2 : ℤ) : Fp)

theorem scaled_spec {pts : Bool → ℕ → Fp} {c : program.Program} {m : Prog} (h : Is c m) (f : m.Fine pts) {sl : program.Wires} {S : ℕ}
    {x : Ys → ℕ → Fp} (hs : IsW c sl (Wv.run S 2816)) (hx : m.Has (Wv.run S 2816) 2816 x) (hr : ¬ m.Waits (Wv.run S 2816))
    (cls : Params) {k : Proof.Class} (hk : ClassReads cls k) (a b : Usize) (hab : a.val < b.val) (hb : b.val ≤ 2816)
    (hfit : m.PreNode (b.val - a.val)) :
    batch.scaled c cls sl a b ⦃ z => ∃ m', Added pts c m z.2 m' (b.val - a.val) ∧ wv z.1 = Wv.run m.wires (b.val - a.val) ∧
      m'.Has (wv z.1) (b.val - a.val) (fun ys i => scaleAtRow k.row a.val * x ys (a.val + i)) ∧ ¬ m'.Waits (wv z.1) ∧
      m'.kept = m.kept ⦄ := by
  unfold batch.scaled N
  step as ⟨i, hi⟩
  refine spec_bind (scale_reads hk i) fun i1 hi1 => ?_
  refine spec_bind (Fips.small_p i1) fun fs efs => ?_
  have hs1 : Fp1 fs (scaleAtRow k.row a.val) := by
    refine ⟨by rw [efs]; exact ZMod.val_lt _, ?_⟩
    rw [efs, ZMod.natCast_zmod_val, hi1, scaleAtRow, hi]
  step with number_spec fs _ hs1 as ⟨sc, hsc⟩
  have hmade := hx.made
  have ha32 : S + a.val < 2 ^ 32 - 1 := lt_missing h (by have := hmade a.val (by simp [Wv.run]; omega); simpa [get_run] using this)
  step with Wires.slice_spec hs ⟨a, b⟩ (by simp; omega) (by simp [Wv.run]; omega) (by simp [Wv.run]; omega) as ⟨w, hw⟩
  simp only [lift, bind_tc_ok]
  set l : List (Wv × By) := [((Wv.run S 2816).slice a.val b.val, By.num (scaleAtRow k.row a.val))] with hl
  have hsl : ((Wv.run S 2816).slice a.val b.val).len = b.val - a.val := by simp [Wv.slice, Wv.run]
  have hhead : (l.headD (⟨0, 0, 0, 0⟩, .one)).1.len = b.val - a.val := by simp [hl, hsl]
  have hxs := hx.slice (a := a.val) (b := b.val) (by omega) hb
  refine spec_mono (lanes_spec h (Array.to_slice (Array.make 1#usize [(w, sc)])) (by simp [Array.to_slice, Array.make]) l
    (by simp [Array.to_slice, Array.make, hl]; exact ⟨hw, hsc⟩)
    ⟨by simp [hl], by rw [hhead]; exact hfit, by
      simp only [hl, List.mem_singleton]; rintro _ rfl; exact ⟨hhead.symm ▸ hsl ▸ rfl, hxs.made, by simp [By.reads]⟩⟩
    (by simp [hl])) ?_
  rintro ⟨w', c'⟩ ⟨is', iw', ex'⟩
  refine ⟨_, ⟨is', ex', lanes_adds f hhead⟩, ?_, ?_, ?_, rfl⟩
  · rw [← iw'.1]; simp [Prog.lanes, Prog.node, hl, hsl]
  · rw [← iw'.1]
    refine (lanes_has m hhead).congr fun ys i hi => ?_
    have v := (hxs.val i (by omega)).2 ys
    simp only [hl, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, By.lane, v, after]
  · rw [← iw'.1]
    exact lanes_ready (by simp only [hl, List.mem_singleton]; rintro _ rfl; exact ⟨by simp [By.reads], ready_slice hr (by simp [Wv.run]; omega)⟩)

theorem flatMap_range_get {α : Type} (g : ℕ → ℕ → α) (w : ℕ) : ∀ (n k b : ℕ), k < n → b < w →
    ((List.range n).flatMap fun k => (List.range w).map (g k))[w * k + b]? = some (g k b)
  | 0, k, b, hk, _ => absurd hk (Nat.not_lt_zero _)
  | n + 1, k, b, hk, hb => by
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    have hl : ((List.range n).flatMap fun k => (List.range w).map (g k)).length = w * n := by
      simp [List.length_flatMap, Nat.mul_comm]
    by_cases q : k < n
    · rw [List.getElem?_append_left (by rw [hl]; nlinarith)]
      exact flatMap_range_get g w n k b q hb
    · have : k = n := by omega
      subst this
      rw [List.getElem?_append_right (by rw [hl]; omega), hl, show w * k + b - w * k = b by omega]
      simp [hb]

theorem lanesOf_pairs (b : Bool) (n per : ℕ) (fx fy : ℕ → Fp) (P : Pairs Fp) (hP : P.length = per)
    (e : ∀ k < n, ∀ j (hj : j < per), fx (per * k + j) = (P[j]'(hP ▸ hj)).1 k ∧ fy (per * k + j) = (P[j]'(hP ▸ hj)).2 k) :
    lanesOf (some b) n per fx fy 0 = (List.range n).map fun i => ⟨P.map fun x => (x.1 i, x.2 i), (0 : ℕ → Fp) i, some b⟩ := by
  unfold lanesOf
  refine List.map_congr_left fun k hk => ?_
  simp only [List.mem_range] at hk
  congr 1
  refine List.ext_getElem (by simp [hP]) fun j h1 h2 => ?_
  simp only [List.length_map, List.length_range] at h1
  simp only [List.getElem_map, List.getElem_range]
  obtain ⟨a1, a2⟩ := e k hk j h1
  rw [a1, a2]

theorem cross_spec {pts : Bool → ℕ → Fp} {c : program.Program} {m : Prog} (h : Is c m) (f : m.Fine pts) {nx : program.Wires} {vn : Wv}
    {xn : Ys → ℕ → Fp} (hn : IsW c nx vn) (hnh : m.Has vn 2816 xn) (hnr : ¬ m.Waits vn) {mir : program.Wires} {vm : Wv}
    {xm : Ys → ℕ → Fp} (hm : IsW c mir vm) (hmh : m.Has vm 2816 xm) (hmr : ¬ m.Waits vm) (cls : Params) {k : Proof.Class}
    (hk : ClassReads cls k) (t : m.PreTake true 256) (hu : ∀ j < 256, m.first true + m.taken true + j ∉ m.used)
    (fit : m.Fits 16384) (hq : m.count + 256 < 2 ^ 31 ∧ m.products + 2816 < 2 ^ 32) :
    batch.cross c cls nx mir ⦃ g => ∃ m', Went pts c m g.2 m' 16384 ∧ m'.taken true = m.taken true + 256 ∧
      m'.taken false = m.taken false ∧ m'.count = m.count + 256 ∧ m'.products = m.products + 2816 ∧
      IsMasked g.2 g.1 (wv g.1.values, (m.taken true, m.taken true + 256), (m.count, m.count + 256)) ∧
      m'.Has (wv g.1.values) 256 (fun ys => below 256 fun i => pts true (m.taken true + i) + ys (m.count + i)) ∧
      (∀ ys, Steps pts ys m m' [maskedOpen true 256 ((List.range 11).map fun b =>
          (fun k' => scaleOf k.row b • slot (xn ys) b k', fun k' => xm ys (11 * k' + b))) 0]
        [.done (below 256 fun i => pts true (m.taken true + i) + ys (m.count + i))]) ∧
      m'.kept = m.kept ∧ (wv g.1.values).listed = 0 ⦄ := by
  unfold batch.cross
  have hmade := hnh.made
  have f1 := fit.1
  step with map_spec h hn program.Mapping.Slots ⟨by show m.wires + vn.len < 2 ^ 32 - 1; rw [hnh.len]; omega, hmade⟩ as ⟨sl, c2, i2, w2, e2⟩
  simp only [mapOf] at i2 w2
  set m1 := (m.map vn .slots).2 with hm1
  have a1 : Adds pts m m1 2816 := map_adds f hnh.len _
  have s1 := map_has hnh Mapping.slots
  have r1 := map_ready hnr Mapping.slots
  have mo : (m.map vn .slots).1 = Wv.run m.wires 2816 := by simp [Prog.map, Prog.node, hnh.len]
  rw [mo] at s1 r1 w2
  simp only [show N = 256#usize from by unfold N; rfl]
  unfold PART_1 dist.COORDINATES POLYNOMIALS
  step as ⟨i, hi⟩
  refine spec_bind (scaled_spec i2 a1.fine w2 s1 r1 cls hk 0#usize i (by simp [hi]) (by simp [hi])
    (by show m1.wires + _ < _; have := a1.grows.wires.2; simp [hi]; omega)) fun z hz => ?_
  obtain ⟨fw, c3⟩ := z
  obtain ⟨m2, a2, wf, hf, rf, k2⟩ := hz
  simp only [hi] at a2 wf hf
  replace a2 : Added pts c2 m1 c3 m2 1280 := by simpa using a2
  step as ⟨i1, hi1⟩
  have g2 := a2.adds.grows
  refine spec_bind (scaled_spec a2.is a2.adds.fine (w2.ext a2.ext) (s1.grows g2) (s1.ready g2 r1) cls hk i1 2816#usize (by simp [hi1])
    (by simp) (by show m2.wires + _ < _; have := g2.wires.2; have := a1.grows.wires.2; simp [hi1]; omega)) fun z hz => ?_
  obtain ⟨sw, c4⟩ := z
  obtain ⟨m3, a3, wsw, hsw, rsw, k3⟩ := hz
  simp only [hi1] at a3 wsw hsw
  replace a3 : Added pts c3 m2 c4 m3 1536 := by simpa using a3
  have g3 := a3.adds.grows
  have g23 := g2.trans g3
  step as ⟨ip, hip⟩
  have wf' : wv fw = Wv.run m1.wires 1280 := by rw [wf]; rfl
  have wsw' : wv sw = Wv.run m2.wires 1536 := by rw [wsw]; rfl
  have mF : m3.Made (Wv.run m1.wires 1280) := wf' ▸ (hf.grows g3).made
  have mG : m3.Made (Wv.run m2.wires 1536) := wsw' ▸ hsw.made
  refine spec_bind (cross_loop_spec a3.is (isW_run c4 wf') (isW_run c4 wsw') mF mG
    (alloc.vec.Vec.with_capacity program.Wire _) (by simp [alloc.vec.Vec.with_capacity]; scalar_tac)) fun ws hws => ?_
  set L : List ℕ := (List.range 256).flatMap fun k => (List.range 11).map fun b =>
    if b < 5 then m1.wires + 256 * b + k else m2.wires + 256 * (b - 5) + k with hL
  have hLl : L.length = 2816 := by
    rw [hL, List.length_flatMap]; simp only [List.length_map, List.length_range, List.map_const', List.sum_replicate, smul_eq_mul]
  have hd : (alloc.vec.Vec.deref ws).val.map (·.val) = L := by rw [deref_val]; exact hws
  have preL : m3.PreList ((alloc.vec.Vec.deref ws).val.map (·.val)) := by
    rw [hd]; unfold PreList; rw [hLl]; have := fit.2; have l1 := a1.grows.lists.2; have l2 := g2.lists.2; have l3 := g3.lists.2
    omega
  step with list_spec a3.is (alloc.vec.Vec.deref ws) preL as ⟨scl, c5, i5, w5, e5⟩
  rw [hd] at i5 w5
  set m4 := (m3.list L).2 with hm4
  have a4 : Adds pts m3 m4 L.length := list_adds a3.adds.fine L
  rw [hLl] at a4
  have hfw3 : m3.Has (Wv.run m1.wires 1280) 1280
      (fun ys i => scaleAtRow k.row 0 * Mapping.slots.apply 2816 (xn ys) (0 + i)) := by
    have h1 := hf.grows g3; rw [wf'] at h1; exact h1
  have hsw3 : m3.Has (Wv.run m2.wires 1536) 1536
      (fun ys i => scaleAtRow k.row 1280 * Mapping.slots.apply 2816 (xn ys) (1280 + i)) := by
    have h1 := hsw; rw [wsw'] at h1; exact h1
  let fx : Ys → ℕ → Fp := fun ys i => if i % 11 < 5 then scaleAtRow k.row 0 * Mapping.slots.apply 2816 (xn ys) (256 * (i % 11) + i / 11)
    else scaleAtRow k.row 1280 * Mapping.slots.apply 2816 (xn ys) (1280 + (256 * (i % 11 - 5) + i / 11))
  have hLg : ∀ i < 2816, L.getD i 0 = if i % 11 < 5 then m1.wires + 256 * (i % 11) + i / 11
      else m2.wires + 256 * (i % 11 - 5) + i / 11 := by
    intro i hi
    have := flatMap_range_get (fun k b => if b < 5 then m1.wires + 256 * b + k else m2.wires + 256 * (b - 5) + k) 11 256
      (i / 11) (i % 11) (by omega) (by omega)
    rw [show 11 * (i / 11) + i % 11 = i by omega] at this
    rw [List.getD_eq_getElem?_getD, hL, this]; rfl
  have hx4 : m4.Has (m3.list L).1 2816 fx := list_has hLl fun i hi => by
    rw [hLg i hi]
    by_cases q : i % 11 < 5
    · simp only [if_pos q, fx]
      have := hfw3.val (256 * (i % 11) + i / 11) (by omega)
      rw [get_run] at this
      simpa [add_assoc] using this
    · simp only [if_neg q, fx]
      have := hsw3.val (256 * (i % 11 - 5) + i / 11) (by omega)
      rw [get_run] at this
      simpa [add_assoc] using this
  have A : Adds pts m m4 (2816 + 1280 + 1536 + 2816) := ((a1.trans a2.adds).trans a3.adds).trans a4
  have G := A.grows
  have q4 := A.quiet
  have hy4 : m4.Has vm 2816 xm := hmh.grows G
  have ry4 : ¬ m4.Waits vm := hmh.ready G hmr
  have rfw3 : ¬ m3.Waits (Wv.run m1.wires 1280) := by rw [← wf']; exact hf.ready g3 rf
  have rsw3 : ¬ m3.Waits (Wv.run m2.wires 1536) := by rw [← wsw']; exact rsw
  have rx4 : ¬ m4.Waits (m3.list L).1 := list_ready fun w hw => by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hw
    have hi' : i < 2816 := hLl ▸ hi
    have e := hLg i hi'
    rw [List.getD_eq_getElem _ _ hi] at e
    rw [e]
    by_cases q : i % 11 < 5
    · rw [if_pos q]
      by_contra hc
      exact rfw3 ⟨256 * (i % 11) + i / 11, by simp [Wv.run]; omega, by rw [get_run, ← add_assoc]; simpa using hc⟩
    · rw [if_neg q]
      by_contra hc
      exact rsw3 ⟨256 * (i % 11 - 5) + i / 11, by simp [Wv.run]; omega, by rw [get_run, ← add_assoc]; simpa using hc⟩
  have lx : (m3.list L).1.len = 2816 := hx4.len
  have ly : vm.len = 2816 := hy4.len
  have t4 : m4.PreTake true 256 := by have := q4.2; unfold PreTake at t ⊢; rw [this, G.same.2.2.1]; exact t
  have used4 : ∀ w ∈ m4.used, w ∈ m.used := fun w hw => (G.used w hw).resolve_right (by
    rintro ⟨b, j, h1, h2, -⟩; rw [q4.2] at h2; omega)
  have mk4 : ∀ i < 256, (m4.take true 256).1.get m4.lists i < m4.one ∧ (m4.take true 256).1.get m4.lists i ∉ m4.used := by
    intro i hi
    simp only [Prog.take, get_run, G.first, G.one, q4.2]
    refine ⟨?_, fun e => hu i hi (used4 _ e)⟩
    have := t; unfold PreTake at this; simp [Prog.first, Prog.one]; omega
  have ex5 : Ext c c5 := e2.trans (a2.ext.trans (a3.ext.trans e5))
  step with masked_spec i5 program.Dealt.Kept 256#usize (Array.make 2#usize [scl, mir] (by simp)) none none
    (d := scl) (by simpa using w5) (by simpa using hm.ext ex5) (by simp) (by simpa [dealtKind] using t4)
    ⟨by rw [lx, ly], by simp [Prog.take, lx, Wv.run], fun i hi => mk4 i (by simpa [Prog.take, Wv.run, dealtKind] using hi),
      by simp [Prog.take, get_run, dealtKind]⟩
    ⟨hx4.made, hy4.made, (none_ready m4).1, rx4, ry4, (none_ready m4).2⟩ (by simp)
    (by show m4.wires + 2 * 256 < 2 ^ 32 - 1; have := G.wires.2; have := fit.1; omega)
    (by rw [q4.count]; have := hq.1; omega)
    (by rw [q4.count, q4.products, lx]; have := hq; refine ⟨?_, ?_⟩ <;> simp <;> omega) as ⟨g, i6, im6, e6⟩
  simp only [dealtKind] at i6 im6
  obtain ⟨gm, fm, pl, hsm, bd⟩ := masked_calls (per := 11) (o := none) (f := 0) a4.fine t4 hx4 hy4 rfl
  set M := m4.masked true 256 (m3.list L).1 vm none with hM
  have ev : M.1.1 = wv g.1.values := im6.1.1
  have tk4 : M.2.taken = fun b => if some true = some b then m4.taken b + 256 else m4.taken b := by
    rw [(bd (fun _ => 0)).2, masks_lanes]
  have ct4 : M.2.count = m4.count + 256 := by rw [(bd (fun _ => 0)).count]; simp [lanesOf]
  refine ⟨M.2, ⟨i6, ex5.trans e6, (G.trans gm).mono (by norm_num), fm⟩, ?_, ?_, ?_, ?_, ?_, ?_, fun ys => ?_,
    k3.trans k2, ev ▸ rfl⟩
  · rw [tk4, q4.2]; simp
  · rw [tk4, q4.2]; simp
  · rw [ct4, q4.count]
  · rw [products_boards (bd (fun _ => 0)), q4.products]; unfold lanesOf
    simp only [List.map_map, Function.comp_def, List.length_map, List.length_range, List.map_const', List.sum_replicate, smul_eq_mul]
  · refine ⟨ev ▸ im6.1, ?_, ?_⟩
    · have := im6.2.1; rw [pl] at this; simpa [q4.2] using this
    · have := im6.2.2; rw [pl] at this; simpa [q4.count] using this
  · refine (ev ▸ hsm).congr fun ys i hi => ?_
    simp [below, hi, q4.2, q4.count]
  · have b1 := (A.boards f ys).trans (bd ys)
    rw [List.nil_append] at b1
    have apl : ∀ j < 11, ∀ k' < 256, Mapping.slots.apply 2816 (xn ys) (256 * j + k') = slot (xn ys) j k' := by
      intro j hj k' hk'
      have e1 : (256 * j + k') / 256 = j := by omega
      have e2 : (256 * j + k') % 256 = k' := by omega
      simp [Mapping.apply, Mapping.whole, Mapping.size, e1, e2, slot, show 256 * j + k' < 2816 by omega]
    have st := b1.masked (n := 256) (b := true) (u := 0)
      (P := (List.range 11).map fun b => (fun k' => scaleOf k.row b • slot (xn ys) b k', fun k' => xm ys (11 * k' + b)))
      (lanesOf_pairs true 256 11 _ _ _ (by simp) fun k' hk j hj => by
        simp only [List.getElem_map, List.getElem_range]
        refine ⟨?_, by simp⟩
        have e1 : (11 * k' + j) % 11 = j := by omega
        have e2 : (11 * k' + j) / 11 = k' := by omega
        simp only [fx, e1, e2]
        split_ifs with q
        · rw [apl j hj k' hk, scaleAtRow, scaleOf, smul_eq_mul, if_pos (by norm_num : 0 / 256 < 5), if_pos q]; push_cast; rfl
        · rw [show 1280 + (256 * (j - 5) + k') = 256 * j + k' by omega, apl j hj k' hk, scaleAtRow, scaleOf, smul_eq_mul,
            if_neg (by norm_num : ¬ 1280 / 256 < 5), if_neg q]; push_cast; rfl)
    simpa using st

end Refine.MoulinMajorityFull.Batch
