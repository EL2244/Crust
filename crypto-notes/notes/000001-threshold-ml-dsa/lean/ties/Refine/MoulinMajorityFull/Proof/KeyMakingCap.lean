import Refine.MoulinMajorityFull.Proof.CircuitAt
import Refine.MoulinMajorityFull.Proof.KeyMakingCapLoop
open Moulin
noncomputable section
namespace Refine.MoulinMajorityFull.Key
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow moulin_majority_full Moulin.Proof MoulinMajority Refine.MoulinMajorityFull.Prog Refine.MoulinMajorityFull.Circ Classical
open moulin_majority_full.program (Program)
variable {pts : Bool → ℕ → Fp} {c : program.Program} {m : Prog}

theorem capped_spec (h : Is c m) (f : m.Fine pts) (tests : circuit.Comparisons) {K : Ys → List (List (Fp × Fp))}
    (hK : ∀ ys, m.SegsAt ys (segsOf tests) (K ys)) (w : m.SegsFree (segsOf tests))
    (hl : (segsOf tests).map (·.length) = [2, 2, 2, 2]) (o : Slice field.Fp) (ov : ℕ → Fp) (ho : o.val.length = 2)
    (hov : ∀ i < 2, Fp1 o.val[i]! (ov i)) (cls : params.Params) (r : Row)
    (hcap : (cls.caps.val[0]!).val = r.cap0 ∧ (cls.caps.val[1]!).val = r.cap1) (t : m.PreTake true 2)
    (hu : ∀ k < 2, m.first true + m.taken true + k ∉ m.used) (fit : m.Fits 64) (hq : m.count + 2 < 2 ^ 31 ∧ m.products + 4 < 2 ^ 32) :
    key.capped c tests o cls ⦃ g c' => ∃ m' bits, Went pts c m c' m' 64 ∧ m'.taken true = m.taken true + 2 ∧
      m'.taken false = m.taken false ∧ m'.count = m.count + 2 ∧
      IsMasked c' g ((wv g.values), (m.taken true, m.taken true + 2), (m.count, m.count + 2)) ∧ m'.Has (wv g.values) 2 bits ∧
      (∀ ys, Steps pts ys m m' [maskedOpen true 2 (capPairs (segsAt (K ys))) (capVals (segsAt (K ys)) ov fun i => if i = 0 then r.cap0 else r.cap1)]
        [.done (bits ys)]) ∧ m'.products = m.products + 4 ∧
      ∀ ys k, k < 2 → bits ys k = pts true (m.taken true + k) + ys (m.count + k) ⦄ := by
  unfold key.capped
  set cap : ℕ → ℕ := fun i => if i = 0 then r.cap0 else r.cap1 with hcp
  have hcap' : ∀ i < 2, (cls.caps.val[i]!).val = cap i := by
    intro i hi; interval_cases i
    · simpa [hcp] using hcap.1
    · simpa [hcp] using hcap.2
  refine spec_bind (capped_loop_spec h f tests hK w hl o ov ho hov cls cap hcap' (fit.mono (by norm_num))) ?_
  rintro ⟨p1, xs, ys, rest⟩ ⟨m1, i1, e1, a1, w1, hx, hy, hr⟩
  dsimp only at i1 e1 hx hy hr ⊢
  have lst : ∀ {mm : Prog} {l : List program.Wire} {n : ℕ} {F : Ys → ℕ → Fp}, Ws mm l n F →
      (mm.list (l.map (·.val))).2.Has (mm.list (l.map (·.val))).1 n F ∧ ¬ (mm.list (l.map (·.val))).2.Waits (mm.list (l.map (·.val))).1 := by
    intro mm l n F hw
    refine ⟨list_has (by simp [hw.1]) fun i hi => ?_, list_ready fun z hz => ?_⟩
    · have := (hw.2 i hi).1
      rwa [List.getD_eq_getElem _ _ (by simp [hw.1, hi]), List.getElem_map, ← getElem!_pos l i (by rw [hw.1]; exact hi)]
    · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hz
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ha
      have := (hw.2 j (hw.1 ▸ hj)).2
      rwa [getElem!_pos l j hj] at this
  have deq : ∀ v : alloc.vec.Vec program.Wire, (alloc.vec.Vec.deref v).val = v.val := fun v => by simp [alloc.vec.Vec.deref]
  step with list_spec i1 xs.deref (by rw [deq]; show m1.lists.length + _ < _; simp [hx.1]; have := fit.2; have := a1.grows.lists.2; omega) as ⟨xs1, p2, i2, iw2, e2⟩
  rw [deq] at i2 iw2
  set mX := (m1.list (xs.val.map (·.val))).2 with hmX
  have ax : Adds pts m1 mX 4 := by simpa [hx.1] using list_adds a1.fine (xs.val.map (·.val))
  obtain ⟨hxX, rxX⟩ := lst hx
  step with list_spec i2 ys.deref (by rw [deq]; show mX.lists.length + _ < _; simp [hy.1]; have := fit.2; have := a1.grows.lists.2; have := ax.grows.lists.2; omega) as ⟨ys1, p3, i3, iw3, e3⟩
  rw [deq] at i3 iw3
  set mY := (mX.list (ys.val.map (·.val))).2 with hmY
  have ay : Adds pts mX mY 4 := by simpa [hy.1] using list_adds ax.fine (ys.val.map (·.val))
  obtain ⟨hyY, ryY⟩ := lst (hy.grows ax.grows)
  step with list_spec i3 rest.deref (by rw [deq]; show mY.lists.length + _ < _; simp [hr.1]; have := fit.2; have := a1.grows.lists.2; have := ax.grows.lists.2; have := ay.grows.lists.2; omega) as ⟨rest1, p4, i4, iw4, e4⟩
  rw [deq] at i4 iw4
  set mR := (mY.list (rest.val.map (·.val))).2 with hmR
  have ar : Adds pts mY mR 2 := by simpa [hr.1] using list_adds ay.fine (rest.val.map (·.val))
  obtain ⟨hrR, rrR⟩ := lst ((hr.grows ax.grows).grows ay.grows)
  have A : Adds pts m mR (4 + 4 + 4 + 2) := ((a1.trans ax).trans ay).trans ar
  have q5 := A.quiet
  have G := A.grows
  have hx5 := hxX.grows (ay.grows.trans ar.grows)
  have hy5 := hyY.grows ar.grows
  have rx5 := hxX.ready (ay.grows.trans ar.grows) rxX
  have ry5 := hyY.ready ar.grows ryY
  have t5 : mR.PreTake true 2 := by have := q5.2; unfold PreTake at t ⊢; rw [this, G.same.2.2.1]; exact t
  have used5 : ∀ w ∈ mR.used, w ∈ m.used := fun w hw => (G.used w hw).resolve_right (by
    rintro ⟨b, k, h1, h2, -⟩; rw [q5.2] at h2; omega)
  have mk5 : ∀ i < 2, (mR.take true 2).1.get mR.lists i < mR.one ∧ (mR.take true 2).1.get mR.lists i ∉ mR.used := by
    intro i hi
    simp only [Prog.take, get_run, G.first, G.one, q5.2]
    refine ⟨?_, fun e => hu i hi (used5 _ e)⟩
    have := t; unfold PreTake at this; simp [Prog.first, Prog.one]; omega
  have lx : (m1.list (xs.val.map (·.val))).1.len = 4 := hxX.len
  have ly : (mX.list (ys.val.map (·.val))).1.len = 4 := hyY.len
  have lr : (mY.list (rest.val.map (·.val))).1.len = 2 := hrR.len
  step with masked_spec i4 program.Dealt.Kept 2#usize (Array.make 2#usize [xs1, ys1] (by simp)) (some rest1)
    (some (mY.list (rest.val.map (·.val))).1) (d := xs1) (by simpa using (iw2.ext e3).ext e4) (by simpa using iw3.ext e4)
    (by simpa using iw4) (by simpa [dealtKind] using t5)
    ⟨by rw [lx, ly], by simp [Prog.take, lx, Wv.run], fun i hi => mk5 i (by simpa [Prog.take, Wv.run, dealtKind] using hi),
      by simp [Prog.take, get_run, dealtKind]⟩
    ⟨hx5.made, hy5.made, (none_ready mR).1, rx5, ry5, (none_ready mR).2⟩ (by simp only [Option.mem_def, Option.some.injEq, forall_eq']; exact ⟨by simpa using lr, hrR.made, rrR⟩)
    (by show mR.wires + 2 * 2 < 2 ^ 32 - 1; have := G.wires.2; have := fit.1; omega) (by have := hq.1; simp only [Prog.count, q5.1] at this ⊢; omega)
    ⟨by have := hq.1; simp only [Prog.count, q5.1] at this ⊢; simp; omega, by have := hq.2; rw [lx]; simp only [Prog.products, q5.1] at this ⊢; omega⟩ as ⟨g, c7, i7, im7, e7⟩
  simp only [dealtKind] at i7 im7
  have hx5' : mR.Has (m1.list (xs.val.map (·.val))).1 (2 * 2) fun ys => capX (K ys) := hx5
  have hy5' : mR.Has (mX.list (ys.val.map (·.val))).1 (2 * 2) fun ys => capY (K ys) := hy5
  obtain ⟨gm, fm, pl, hsm, bd⟩ := masked_calls (per := 2) (o := some (mY.list (rest.val.map (fun x : program.Wire => x.val))).1)
    (f := fun ys => capVals (segsAt (K ys)) ov cap) ar.fine t5 hx5' hy5' hrR
  set M := mR.masked true 2 (m1.list (xs.val.map (·.val))).1 (mX.list (ys.val.map (·.val))).1 (some (mY.list (rest.val.map (·.val))).1) with hM
  have ev : M.1.1 = wv g.values := by simpa using im7.1.1
  have tk5 : M.2.taken = fun b => if some true = some b then mR.taken b + 2 else mR.taken b := by
    rw [(bd (fun _ => 0)).2, masks_lanes]
  have ct5 : M.2.count = mR.count + 2 := by rw [(bd (fun _ => 0)).count]; simp [lanesOf]
  refine ⟨M.2, fun ys => below 2 fun i => pts true (m.taken true + i) + ys (m.count + i),
    ⟨by simpa using i7, e1.trans (e2.trans (e3.trans (e4.trans e7))), (G.trans gm).mono (by norm_num), fm⟩,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun ys k hk => by simp [below, hk]⟩
  · rw [tk5, q5.2]; simp
  · rw [tk5, q5.2]; simp
  · rw [ct5, Prog.count, q5.1]; rfl
  · have im := im7
    refine ⟨ev ▸ im.1, ?_, ?_⟩
    · have := im.2.1; rw [pl] at this; simpa [q5.2] using this
    · have := im.2.2; rw [pl] at this; simpa [Prog.count, q5.1] using this
  · refine (ev ▸ hsm).congr fun ys i hi => ?_
    simp [below, hi, q5.2, Prog.count, q5.1]
  · intro ys
    have b1 := (A.boards f ys).trans (bd ys)
    rw [List.nil_append] at b1
    refine b1.masked (n := 2) (b := true) (lanesOf_eq_v true 2 2 _ _ _ _ (by simp [capPairs]) fun k hk j hj => ?_)
    interval_cases j
    · simp [capPairs, capX, capY, segsAt]
    · simp [capPairs, capX, capY, segsAt, show (2 * k + 1) % 2 = 1 by omega]
  · have p5 : mR.products = m.products := q5.products
    rw [← p5]
    simp [hM, Prog.masked, Prog.take, Prog.showLess, Prog.claim, Prog.unmasked, Prog.lanes, Prog.node, Prog.combine,
      Prog.products, Wv.run, Function.comp_def, lx]

end Refine.MoulinMajorityFull.Key
