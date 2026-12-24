import Refine.MoulinMajorityFull.Proof.KeyMakingVec
import Refine.MoulinMajorityFull.Proof.PortRevalue
import Moulin.Proof.Signer.Whole.Base
import MoulinMajority.Proof.Packed.Base
open Moulin
noncomputable section
namespace Refine.MoulinMajorityFull.Key
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow moulin_majority_full Moulin.Proof MoulinMajority Refine.MoulinMajorityFull.Prog Refine.MoulinMajorityFull.Circ Classical
open moulin_majority_full.program (Program)
variable {pts : Bool → ℕ → Fp} {c : program.Program} {m : Prog}

theorem keep_adds (h : m.Fine pts) (l : List Fp) : Adds pts m (m.keep l).2 0 := by
  unfold Prog.keep
  split
  · exact h.adds 0
  · next e =>
    refine ⟨⟨⟨rfl, rfl, rfl, rfl, rfl⟩, by simp, fun _ _ => ⟨rfl, fun _ => rfl⟩, by simp, List.prefix_append _ _,
      fun _ => le_rfl, fun _ hw => .inl hw, List.prefix_rfl⟩, ⟨h.one, h.dealt, h.taken, h.unused, h.claims, h.shown, fun e' => absurd e' e⟩,
      ⟨rfl, rfl⟩⟩

theorem lanesOf_eq (b : Bool) (n per : ℕ) (fx fy : ℕ → Fp) (P : Pairs Fp) (hP : P.length = per)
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

theorem gram_spec (h : Is c m) (f : m.Fine pts) {s : program.Wires} {v : Wv} {x : Ys → ℕ → Fp} (hv : IsW c s v)
    (hx : m.Has v 2816 x) (hr : ¬ m.Waits v) (cls : params.Params) (r : Row) (hc : ScalesOf cls r)
    (hs : ∀ b, (scaleAt cls b).natAbs < 2 ^ 31) (t : m.PreTake true 128)
    (hu : ∀ k < 128, m.first true + m.taken true + k ∉ m.used) (hk : m.kept.length + 2816 < 2 ^ 31)
    (fit : m.Fits 16384) (hq : m.count + 128 < 2 ^ 31 ∧ m.products + 1408 < 2 ^ 32) :
    key.gram c s cls ⦃ g c' => ∃ m' half, Went pts c m c' m' 16384 ∧ m'.taken true = m.taken true + 128 ∧
      m'.taken false = m.taken false ∧ m'.count = m.count + 128 ∧
      IsMasked c' g ((wv g.values), (m.taken true, m.taken true + 128), (m.count, m.count + 128)) ∧
      m'.Has (wv g.values) 128 half ∧
      (∀ ys, Steps pts ys m m' [MoulinMajority.gram r (x ys)] [gramRest r (half ys)]) ∧
      m'.products = m.products + 1408 ∧ (wv g.values).listed = 0 ∧
      ∀ ys k, k < 128 → half ys k = pts true (m.taken true + k) + ys (m.count + k) ⦄ := by
  unfold key.gram
  have hm : m.Made v := hx.made
  have f1 := fit.1
  step with map_spec h hv program.Mapping.Slots ⟨by show m.wires + v.len < 2 ^ 32 - 1; rw [hx.len]; omega, hm⟩ as ⟨slots, c2, i2, w2, e2⟩
  set m1 := (m.map v .slots).2 with hm1
  have a1 : Adds pts m m1 2816 := map_adds f hx.len _
  have s1 := map_has hx Mapping.slots
  have r1 := map_ready hr Mapping.slots
  step with squares_spec cls hs as ⟨sq, hsq, hsq'⟩
  simp only [mapOf] at i2 w2
  have okq : ∀ a ∈ sq.val, FpOk a := by
    intro a ha
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
    have := (hsq' i (by omega)).1
    rwa [getElem!_pos sq.val i hi] at this
  have km : m1.kept = m.kept := by simp [hm1, Prog.map, Prog.node]
  have dq : (sq.deref : Slice U64).val = sq.val := by simp [alloc.vec.Vec.deref]
  step with keep_spec i2 (sq.deref) (by rw [dq]; exact okq) (by show m1.kept.length + _ < _; rw [dq, km, List.length_map, hsq]; omega) as ⟨kq, c3, i3, k3, e3⟩
  rw [dq] at i3 k3
  set sqv := sq.val.map fpOf with hsqv
  set m2 := (m1.keep sqv).2 with hm2
  have k3' : kq.val = m.kept.length := by rw [k3]; show m1.kept.length = _; rw [km]
  step with kept_spec field.Fp.ONE 1 kq one_fp (by omega) as ⟨b, hb⟩
  step as ⟨s2, hs2⟩
  have a2 : Adds pts m1 m2 0 := keep_adds a1.fine sqv
  set l : List (Wv × By) := [((m.map v .slots).1, .kept 1 m.kept.length)] with hl
  have lenv : v.len = 2816 := hx.len
  have mo : (m.map v .slots).1 = Wv.run m.wires 2816 := by simp [Prog.map, Prog.node, lenv]
  have w1' : m1.wires = m.wires + 2816 := by simp [hm1, Prog.map, Prog.node, lenv]
  have w2' : m2.wires = m1.wires := by have := a2.grows.wires; omega
  have made2 : m2.Made (m.map v .slots).1 := (s1.grows a2.grows).made
  have kl2 : m2.follows = false → m2.kept.length = m.kept.length + 2816 := by
    intro e
    have e1 : m1.follows = false := by rw [← a2.grows.same.1]; exact e
    simp [hm2, Prog.keep, e1, km, hsqv, hsq]
  have pre : m2.PreLanes l := ⟨by simp [hl], by simp [hl, PreNode, mo, Wv.run, w2', w1']; omega,
    by simp only [hl, List.mem_singleton]; rintro _ rfl; exact ⟨rfl, made2, by simp [By.reads]⟩⟩
  have hk2 : ∀ z ∈ l, ∀ s f, z.2 = .kept s f → m2.follows = false → f + z.1.len ≤ m2.kept.length := by
    simp only [hl, List.mem_singleton]; rintro _ rfl s f e d
    simp only [By.kept.injEq] at e; rw [← e.2, kl2 d, mo]; simp [Wv.run]
  step with lanes_spec i3 s2 (by simp [hs2]) l (by simp [hs2, hl]; exact ⟨w2.ext e3, k3' ▸ hb⟩) pre hk2 as ⟨scaled, c4, i4, w4, e4⟩
  have hl1 : (l.headD (⟨0, 0, 0, 0⟩, .one)).1.len = 2816 := by simp [hl, mo, Wv.run]
  let gv : Ys → ℕ → Fp := fun ys i => ((scaleAt cls (i / 256) ^ 2 : ℤ) : Fp) * Mapping.slots.apply 2816 (x ys) i
  replace i4 := Prog.Is.relane (m := m2) (l := l) (g := gv) i4 hl1 (by
    simp only [hl, List.mem_singleton]; rintro _ rfl
    exact ⟨fun _ => rfl, s1.ready a2.grows r1⟩) fun d' v i hi => by
      have v2 := ((s1.grows a2.grows).val i hi).2 (m2.path v)
      have d1 : m1.follows = false := a2.grows.same.1.symm.trans d'
      have kd : m2.kept = m.kept ++ sqv := by simp [hm2, Prog.keep, d1, km]
      simp only [gv, hl, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, By.lane, one_mul, v2, kd]
      congr 1
      rw [List.getD_append_right _ _ _ _ (by omega), Nat.add_sub_cancel_left, hsqv, List.getD_eq_getElem _ _ (by simp [hsq]; omega)]
      have := (hsq' i hi).2
      rw [getElem!_pos sq.val i (by omega)] at this
      simpa [fpOf] using this.symm
  replace w4 : IsW c4 scaled (m2.node 2816 gv false).1 := by
    rw [← show (m2.lanes l).1 = (m2.node 2816 gv false).1 by simp only [Prog.lanes, Prog.node, hl1]]; exact w4
  set m3 := (m2.node 2816 gv false).2 with hm3
  have a3 : Adds pts m2 m3 2816 := node_adds a2.fine _ _ _
  have s3 := node_has m2 2816 gv false
  have r3 : ¬ m3.Waits (m2.node 2816 gv false).1 := node_ready _ _ _ rfl
  have f3 : m3.Fits 1408 := by
    refine ⟨?_, ?_⟩
    · have := a3.grows.wires.2; have := a2.grows.wires.2; have := a1.grows.wires.2; omega
    · have := a3.grows.lists.2; have := a2.grows.lists.2; have := a1.grows.lists.2; have := fit.2; omega
  step with by_slot_spec i4 a3.fine w4 s3 r3 false f3 as ⟨xs, c5, m4, ad4, iw5, has5, rd5⟩
  have g14 : m1.Grows m4 (0 + 2816 + 1408) := (a2.grows.trans a3.grows).trans ad4.adds.grows
  have f4 : m4.Fits 1408 := by
    refine ⟨?_, ?_⟩
    · have := g14.wires.2; have := a1.grows.wires.2; omega
    · have := g14.lists.2; have := a1.grows.lists.2; have := fit.2; omega
  step with by_slot_spec ad4.is ad4.adds.fine (w2.ext (e3.trans (e4.trans ad4.ext))) (s1.grows g14) (s1.ready g14 r1) true f4 as ⟨ys5, c6, m5, ad5, iw6, has6, rd6⟩
  have A : Adds pts m m5 (2816 + 0 + 2816 + 1408 + 1408) := (((a1.trans a2).trans a3).trans ad4.adds).trans ad5.adds
  have q5 := A.quiet
  have hx5 : m5.Has (wv xs) (11 * 128) _ := has5.grows ad5.adds.grows
  have hy5 : m5.Has (wv ys5) (11 * 128) _ := has6
  have rx5 : ¬ m5.Waits (wv xs) := has5.ready ad5.adds.grows rd5
  have t5 : m5.PreTake true 128 := by have := q5.2; unfold PreTake at t ⊢; rw [this, A.grows.same.2.2.1]; exact t
  have G := A.grows
  have used5 : ∀ w ∈ m5.used, w ∈ m.used := fun w hw => (G.used w hw).resolve_right (by
    rintro ⟨b, k, h1, h2, -⟩; rw [q5.2] at h2; omega)
  have mk5 : ∀ i < 128, (m5.take true 128).1.get m5.lists i < m5.one ∧ (m5.take true 128).1.get m5.lists i ∉ m5.used := by
    intro i hi
    simp only [Prog.take, get_run, G.first, G.one, q5.2]
    refine ⟨?_, fun e => hu i hi (used5 _ e)⟩
    have := t; unfold PreTake at this; simp [Prog.first, Prog.one]; omega
  have lx : (wv xs).len = 1408 := hx5.len
  have ly : (wv ys5).len = 1408 := hy5.len
  have g128 : key.GRAM.val = 128 := by simp [key.GRAM]
  step with masked_spec ad5.is program.Dealt.Kept key.GRAM (Array.make 2#usize [xs, ys5] (by simp)) none none
    (d := xs) (by simpa using iw5.ext ad5.ext) (by simpa using iw6) (by simp) (by simpa [dealtKind, g128] using t5)
    ⟨by rw [lx, ly], by simp [Prog.take, g128, lx, Wv.run], fun i hi => mk5 i (by simpa [Prog.take, Wv.run, g128, dealtKind] using hi),
      by simp [Prog.take, get_run, dealtKind, g128]⟩
    ⟨hx5.made, hy5.made, (none_ready m5).1, rx5, rd6, (none_ready m5).2⟩ (by simp)
    (by show m5.wires + 2 * key.GRAM.val < 2 ^ 32 - 1; rw [g128]; have := G.wires.2; omega) (by have := hq.1; simp only [Prog.count, q5.1] at this ⊢; omega)
    (by have := hq; rw [g128, lx]; simp only [Prog.count, Prog.products, q5.1] at this ⊢; exact ⟨by omega, by omega⟩) as ⟨g, c7, i7, im7, e7⟩
  simp only [dealtKind, g128] at i7 im7
  obtain ⟨gm, fm, pl, hsm, bd⟩ := masked_calls (per := 11) (o := none) (f := 0) ad5.adds.fine t5 hx5 hy5 rfl
  set M := m5.masked true 128 (wv xs) (wv ys5) none with hM
  have ev : M.1.1 = wv g.values := im7.1.1
  have tk5 : M.2.taken = fun b => if some true = some b then m5.taken b + 128 else m5.taken b := by
    rw [(bd (fun _ => 0)).2, masks_lanes]
  have ct5 : M.2.count = m5.count + 128 := by rw [(bd (fun _ => 0)).count]; simp [lanesOf]
  refine ⟨M.2, fun ys => below 128 fun i => pts true (m.taken true + i) + ys (m.count + i),
    ⟨i7, e2.trans (e3.trans (e4.trans (ad4.ext.trans (ad5.ext.trans e7)))), (G.trans gm).mono (by norm_num), fm⟩,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun ys k hk => by simp [below, hk]⟩
  · rw [tk5, q5.2]; simp
  · rw [tk5, q5.2]; simp
  · rw [ct5, Prog.count, q5.1]; rfl
  · refine ⟨ev ▸ im7.1, ?_, ?_⟩
    · have := im7.2.1; rw [pl] at this; simpa [q5.2] using this
    · have := im7.2.2; rw [pl] at this; simpa [Prog.count, q5.1] using this
  · refine (ev ▸ hsm).congr fun ys i hi => ?_
    simp [below, hi, q5.2, Prog.count, q5.1]
  · intro ys
    have b1 := (A.boards f ys).trans (bd ys)
    rw [List.nil_append] at b1
    have apl : ∀ j < 11, ∀ k < 256, Mapping.slots.apply 2816 (x ys) (256 * j + k) = slot (x ys) j k := by
      intro j hj k hk
      have e1 : (256 * j + k) / 256 = j := by omega
      have e2 : (256 * j + k) % 256 = k := by omega
      simp [Mapping.apply, Mapping.whole, Mapping.size, e1, e2, slot, show 256 * j + k < 2816 by omega]
    have st := b1.masked (n := 128) (b := true) (u := 0)
      (P := (List.range 11).map fun b => (fun k => scaleOf r b ^ 2 • slot (x ys) b k, fun k => slot (x ys) b (255 - k))) (lanesOf_eq true 128 11 _ _ _ (by simp) fun k hk j hj => by
        simp only [List.getElem_map, List.getElem_range]
        have e1 : (11 * k + j) % 11 = j := by omega
        have e2 : (11 * k + j) / 11 = k := by omega
        rw [e1, e2]
        simp only [slotOf, Bool.false_eq_true, if_false, if_true]
        refine ⟨?_, apl j hj (255 - k) (by omega)⟩
        show ((scaleAt cls ((256 * j + k) / 256) ^ 2 : ℤ) : Fp) * Mapping.slots.apply 2816 (x ys) (256 * j + k) = _
        rw [apl j hj k (by omega), show (256 * j + k) / 256 = j by omega, hc j, scaleOf, smul_eq_mul]
        split_ifs <;> push_cast <;> rfl)
    rw [gram_eq]
    exact st.bind trivial (gramRest r)
  · have p5 : m5.products = m.products := q5.products
    rw [← p5]
    simp [hM, Prog.masked, Prog.take, Prog.showLess, Prog.claim, Prog.unmasked, Prog.lanes, Prog.node, Prog.combine,
      Prog.products, Wv.run, Function.comp_def, lx]
  · rw [← ev]
    simp [hM, Prog.masked, Prog.unmasked, Prog.lanes, Prog.node, Wv.run]

end Refine.MoulinMajorityFull.Key
