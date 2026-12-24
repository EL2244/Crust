import Refine.MoulinMajorityFull.Proof.CircuitBlockSums
import MoulinMajority.Proof.Packed.Base
open Moulin Moulin.Proof.Nonce MoulinMajority
open moulin_majority_full.dist
noncomputable section
namespace Refine.MoulinMajorityFull.Circ
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow moulin_majority_full Moulin.Proof Refine.MoulinMajorityFull.Prog Classical
open moulin_majority_full.program (Program)
variable {pts : Bool → ℕ → Fp} {c : program.Program} {m : Prog}

theorem times_kept (h : Is c m) (f : m.Fine pts) {x y : program.Wires} {vx vy : Wv} {n : ℕ} {fx fy : Ys → ℕ → Fp} (hx : IsW c x vx)
    (hy : IsW c y vy) (x1 : m.Has vx n fx) (y1 : m.Has vy n fy) (x2 : ¬ m.Waits vx) (y2 : ¬ m.Waits vy) (t : m.PreTake false n)
    (fit : m.Fits n) (hc : m.Spare n) :
    c.times x y ⦃ w c' => ∃ m' p, m'.kept = m.kept ∧ Went pts c m c' m' (2 * n) ∧ m.Takes m' n ∧ wv w = Wv.run m.wires n ∧ m'.Has (wv w) n p ∧
      ∀ ys, Steps pts ys m m' [mulShared n (fx ys) (fy ys)] [.done (p ys)] ⦄ := by
  obtain ⟨g, f', v, s⟩ := times_calls f t x1 y1
  obtain rfl := x1.len
  have := hc.1
  refine spec_mono (times_spec h hx hy t (fresh f t) y1.len.symm ⟨x1.made, y1.made, (none_ready m).1, x2, y2, (none_ready m).2⟩ fit.1
    (by omega) ⟨by omega, hc.2⟩) ?_
  rintro ⟨w, c'⟩ ⟨a, b, e⟩
  exact ⟨(m.times vx vy).2, _, rfl, ⟨a, e, g, f'⟩, times_takes .., b.1.symm, b.1 ▸ v, s⟩
theorem times_went (h : Is c m) (f : m.Fine pts) {x y : program.Wires} {vx vy : Wv} {n : ℕ} {fx fy : Ys → ℕ → Fp} (hx : IsW c x vx)
    (hy : IsW c y vy) (x1 : m.Has vx n fx) (y1 : m.Has vy n fy) (x2 : ¬ m.Waits vx) (y2 : ¬ m.Waits vy) (t : m.PreTake false n)
    (fit : m.Fits n) (hc : m.Spare n) :
    c.times x y ⦃ w c' => ∃ m' p, Went pts c m c' m' (2 * n) ∧ m.Takes m' n ∧ wv w = Wv.run m.wires n ∧ m'.Has (wv w) n p ∧
      ∀ ys, Steps pts ys m m' [mulShared n (fx ys) (fy ys)] [.done (p ys)] ⦄ :=
  spec_mono (times_kept h f hx hy x1 y1 x2 y2 t fit hc) fun ⟨_, _⟩ ⟨m', p, _, a⟩ => ⟨m', p, a⟩
theorem pairs_kept (h : Is c m) (f : m.Fine pts) {w : program.Wires} {B g : ℕ} {b : Ys → ℕ → Fp} (hw : wv w = Wv.run B (2 * g))
    (hb : Holds m w (2 * g) b) (g0 : 0 < g) (t : m.PreTake false g) (fit : m.Fits (2 * g)) (hc : m.Spare g) :
    circuit.pairs c w ⦃ w' c' => ∃ m' p, m'.kept = m.kept ∧ Went pts c m c' m' (2 * g) ∧ m.Takes m' g ∧ wv w' = Wv.run m.wires g ∧
      m'.Has (wv w') g p ∧ ∀ ys, Steps pts ys m m' [MoulinMajority.paired g (b ys)] [.done (p ys)] ⦄ := by
  unfold circuit.pairs
  have hs := hb.has
  have hr := hb.ready
  rw [hw] at hs hr
  have top := lt_missing h (hs.val 1 (by omega)).1
  rw [get_run] at top
  step with Wires.len_spec (isW_run c hw) as ⟨i, hi⟩
  have hi : i.val = 2 * g := hi
  step with Wires.slice_spec (isW_run c hw) ⟨1#usize, i⟩ (by simp; omega) hi.le (by simp [Wv.run]; omega) as ⟨w1, h1⟩
  step with Wires.every_spec h1 rfl 2#usize (by simp) (by simp) (by simp [Wv.slice, Wv.run]) as ⟨w2, h2⟩
  step with Wires.every_spec (isW_run c hw) rfl 2#usize (by simp) (by simp) (by simp [Wv.run]) as ⟨w3, h3⟩
  simp only [hi, show (1#usize).val = 1 from rfl, show (2#usize).val = 2 from rfl] at h2 h3
  have a := (hs.slice (a := 1) (by omega) le_rfl).every rfl (s := 2) (by omega)
  have b' := hs.every rfl (s := 2) (by omega)
  rw [show (2 * g - 1 + 2 - 1) / 2 = g by omega] at a
  rw [show (2 * g + 2 - 1) / 2 = g by omega] at b'
  exact times_kept h f h2 h3 (a.congr fun ys i _ => by rw [after, add_comm]) b' (ready_every (ready_slice hr le_rfl) rfl (by omega))
    (ready_every hr rfl (by omega)) t (fit.mono (by omega)) hc
theorem dist_rows : (∀ i < 14, (dist.M.val[i]!).val = Nonce.M (.ofNat 14 i)) ∧ ∀ i < 14, (dist.V.val[i]!).val = Nonce.V (.ofNat 14 i) := by
  unfold dist.M dist.V; decide
theorem one_sign (e : ℕ → Fp) (a k i : ℕ) : (none : Option Fp).getD 0 + (([(1, a + k)] : List (Fp × ℕ)).map fun z => z.1 * e (z.2 + i)).sum =
    after k (after a e) i := by simp [after, add_assoc]
theorem block_new_spec (h : Is c m) (f : m.Fine pts) (r : m.Rooted) (runs : Array program.Wires 22#usize) {a : ℕ}
    (hr : ∀ j < 22, wv runs.val[j]! = Wv.run (a + 11264 * j) 11264) (ha : a + 247808 ≤ m.signs) (fit : m.Fits 45056) :
    circuit.Block.new c runs ⦃ b c' => ∃ m', Added pts c m c' m' 45056 ∧ BlockAt m' b (after a (m.sign pts)) ∧
      wv b.product = Wv.run 0 0 ⦄ := by
  unfold circuit.Block.new SIGNS BITS
  have e0 : SignsAre pts m (m.sign pts) := fun _ _ => rfl
  step with weighed_spec h f r e0 runs hr ha (fit.mono (by omega)) dist.M Nonce.M dist_rows.1 as ⟨la, c1, m1, a1, h1⟩
  have g1 := a1.adds.grows
  step with weighed_spec a1.is a1.adds.fine (r.grows g1) (e0.adds f r a1.adds) runs hr (g1.same.2.1 ▸ ha)
    (Fits.after (fit.mono (by omega)) g1) dist.V Nonce.V dist_rows.2 as ⟨lb, c2, m2, a2, h2⟩
  have b2 := a1.trans a2
  have g2 := b2.adds.grows
  step with counted_spec a2.is a2.adds.fine (r.grows g2) (e0.adds f r b2.adds) runs hr (g2.same.2.1 ▸ ha)
    (Fits.after (fit.mono (by omega)) g2) as ⟨lc, c3, m3, a3, h3⟩
  have b3 := b2.trans a3
  have g3 := b3.adds.grows
  have ha3 : a + 11264 * 21 + 11264 ≤ m3.signs := by rw [g3.same.2.1, add_assoc]; exact ha
  step as ⟨i, hi⟩
  step as ⟨w, hw⟩
  have e1 : w = runs.val[21]! := by rw [hw]; simp only [hi]; simp_lists
  step with signs_new_spec a3.is (r.grows g3) (e1 ▸ hr 21 (by omega)) ha3 as ⟨s, _, hs⟩
  step with term_spec c3 hs (sign_room (r.grows g3) ha3 (by omega)) _ _ one_fp as ⟨p, hp⟩
  simp only [lift, bind_tc_ok]
  step with lanes_are_spec a3.is a3.adds.fine (r.grows g3) (e0.adds f r b3.adds) (n := 11264) none [(1, a + 11264 * 21)]
    (Array.to_slice (Array.make 1#usize [p])) (by exact .cons hp .nil) (List.forall_mem_singleton.2 ha3) (fun _ => by simp)
    (Fits.after (fit.mono (by omega)) g3) (by simp) as ⟨sg, c4, m4, a4, h4, _⟩
  step with Wires.dealt_spec c4 ⟨0#usize, 0#usize⟩ le_rfl (by simp) as ⟨w2, hw2⟩
  have g4 := a4.adds.grows
  exact ⟨m4, (b3.trans a4).mono (by omega), ⟨holds_congr h4 fun _ i _ => one_sign .., ((h1.grows a2.adds.grows).grows a3.adds.grows).grows g4,
    (h2.grows a3.adds.grows).grows g4, h3.grows g4⟩, hw2.1.symm.trans (by simp)⟩
theorem lb_lc_spec (h : Is c m) (f : m.Fine pts) {b : circuit.Block} {e : ℕ → Fp} (hb : BlockAt m b e) (t : m.PreTake false 11264)
    (fit : m.Fits 22528) (hc : m.Spare 11264) :
    circuit.Block.lb_lc b c ⦃ b' c' => ∃ m' made, Went pts c m c' m' 22528 ∧ m.Takes m' 11264 ∧ b' = { b with product := b'.product } ∧
      wv b'.product = Wv.run m.wires 11264 ∧ m'.Has (wv b'.product) 11264 made ∧
      ∀ ys cx, Steps pts ys m m' [nonceBlock e cx] [blockEnd e (made ys) cx] ⦄ := by
  unfold circuit.Block.lb_lc
  step as ⟨w, hw⟩
  step as ⟨w1, hw1⟩
  have e1 : w = b.sums.val[1]! := by rw [hw]; simp_lists
  have e2 : w1 = b.sums.val[2]! := by rw [hw1]; simp_lists
  subst e1 e2
  step with times_went h f (hb.lb.isW c) (hb.lc.isW c) hb.lb.has hb.lc.has hb.lb.ready hb.lc.ready t (fit.mono (by omega)) hc
    as ⟨w2, c', m', p, a1, a2, a3, a4, a5⟩
  exact ⟨m', p, a1, a2, a3, a4, fun ys cx => (a5 ys).bind trivial fun made => blockEnd e made cx⟩
theorem showLess_products {x w : Wv} {n : ℕ} (y : Wv) (hx : x.len = n) (hw : w.len = n) (n0 : 0 < n) :
    (m.showLess x y none w none).2.products = m.products + n := by
  simp [showLess, claim, Prog.products, hx, hw, n0.ne', Nat.div_self n0, Function.comp_def]
theorem nonces_spec (h : Is c m) (f : m.Fine pts) {b : circuit.Block} {e : ℕ → Fp} {made g : Ys → ℕ → Fp} (hb : BlockAt m b e)
    (hp : Holds m b.product 11264 made) {masks : program.Wires} {v : Wv} (hv : IsW c masks v) (hg : m.Has v 11264 g)
    (dealt : ∀ i < 11264, v.get m.lists i < m.one ∧ v.get m.lists i ∉ m.used)
    (once : ∀ i < 11264, ∀ j < 11264, v.get m.lists i = v.get m.lists j → i = j) (f' : (m.spend v).Fine pts)
    (fit : m.Fits 33792) (hc : m.Spare 11264) :
    circuit.Block.nonces b c masks ⦃ r c' => ∃ m' x, Went pts c (m.spend v) c' m' 33792 ∧ m'.taken = m.taken ∧
      m'.count = m.count + 11264 ∧ m'.products = m.products + 11264 ∧ Places r.1 (m.count, m.count + 11264) ∧ wv r.2 = Wv.run x 11264 ∧
      m'.Has (wv r.2) 11264 (fun ys i => g ys i + ys (m.count + i)) ∧
      ∀ ys, Steps pts ys m m' [blockEnd e (made ys) (g ys)] [.done (below 11264 (after m.count ys))] ⦄ := by
  unfold circuit.Block.nonces
  step with Wires.is_empty_spec (hp.isW c) as ⟨z, hz⟩
  have z0 : ¬ z = true := by rw [hz, hp.has.len]; simp
  step
  step as ⟨w, hw⟩
  have e1 : w = b.sums.val[0]! := by rw [hw]; simp_lists
  subst e1
  have o : fpOf field.Fp.ONE = 1 := one_fp.2
  have fit1 := fit.1
  have cnt := hc.1
  step with combine_spec h (hb.la.isW c) (hp.isW c) _ _ one_fp.1 one_fp.1 ⟨by simp, by
    simp only [List.headD_cons, PreNode, hb.la.has.len]; omega, by
    exact List.forall_mem_cons.2 ⟨⟨rfl, hb.la.has.made, fun _ e => nomatch e⟩, List.forall_mem_singleton.2
      ⟨hp.has.len.trans hb.la.has.len.symm, hp.has.made, fun _ e => nomatch e⟩⟩⟩ as ⟨ly, c1, i1, w1, x1⟩
  rw [o] at i1 w1
  have a1 : Adds pts m (m.combine (wv b.sums.val[0]!) 1 (wv b.product) 1).2 11264 :=
    lanes_adds (l := [(_, .num 1), (_, .num 1)]) f hb.la.has.len
  have s1 : Adds pts (m.spend v) ((m.combine (wv b.sums.val[0]!) 1 (wv b.product) 1).2.spend v) 11264 :=
    lanes_adds (l := [(wv b.sums.val[0]!, .num 1), (wv b.product, .num 1)]) f' hb.la.has.len
  have v1 := combine_has hb.la.has hp.has 1 1
  have r1 := combine_ready hb.la.ready hp.ready 1 1
  have l1 : (m.combine (wv b.sums.val[0]!) 1 (wv b.product) 1).2.lists = m.lists ∧
    (m.combine (wv b.sums.val[0]!) 1 (wv b.product) 1).2.used = m.used := ⟨rfl, rfl⟩
  generalize m.combine (wv b.sums.val[0]!) 1 (wv b.product) 1 = q1 at *
  have t1 := a1.grows.wires.2
  step with map_spec i1 w1 .Mixer ⟨by simp only [PreNode, v1.len]; omega, v1.made⟩ as ⟨mx, c2, i2, w2, x2⟩
  have a2 := map_adds a1.fine v1.len .mixer
  have s2 : Adds pts (q1.2.spend v) ((q1.2.map q1.1 .mixer).2.spend v) 11264 := map_adds s1.fine v1.len .mixer
  have v2 := map_has v1 .mixer
  have r2 := map_ready r1 .mixer
  have l2 : (q1.2.map q1.1 .mixer).2.lists = m.lists ∧ (q1.2.map q1.1 .mixer).2.used = m.used := l1
  simp only [mapOf] at i2 w2
  generalize q1.2.map q1.1 .mixer = q2 at *
  have a := a1.trans a2
  have t2 := a.grows.wires.2
  have sg := hb.sg.grows a.grows
  have g2 := hg.grows a.grows
  have sp := hc.quiet a.quiet
  have rv : ¬ q2.2.Waits v := fun ⟨i, hi, e⟩ => by
    rw [l2.1, (a.fine.dealt _ (a.grows.one ▸ (dealt i (hg.len ▸ hi)).1.le)).1] at e; cases e
  step with show_less_spec i2 (Array.make 2#usize [b.sg, mx]) none none (masks := masks) (vx := wv b.sg) (vy := q2.1) (by exact sg.isW c2) (by exact w2) ((hv.ext x1).ext x2) .none
    ⟨by rw [sg.has.len, v2.len], by rw [sg.has.len, hg.len]; rfl, by rw [hg.len, l2.1, l2.2, a.grows.one]; exact dealt,
      by rw [hg.len, l2.1]; exact once⟩ ⟨sg.has.made, v2.made, g2.made, sg.ready, r2, rv⟩ (by simp)
    (by simp only [PreNode, hg.len]; omega) none (by rw [hg.len, sg.has.len]; exact ⟨by have := sp.1; omega, sp.2⟩) as ⟨sh, c3, i3, p3, x3⟩
  obtain ⟨g3, f3, e3, b3⟩ := showLess_calls (per := 1) s2.fine sg.has v2 g2 (by omega) none
  have n3 : (q2.2.showLess (wv b.sg) q2.1 none v none).2.products = q2.2.products + 11264 :=
    showLess_products _ sg.has.len hg.len (by omega)
  have k3 := (b3 0).count
  have tk := (b3 0).2
  rw [masks_lanes] at tk
  generalize q2.2.showLess (wv b.sg) q2.1 none v none = q3 at *
  have cq : q2.2.count = m.count := a.quiet.count
  rw [e3, cq] at p3
  have k3 : q3.2.count = m.count + 11264 := by rw [k3, ← cq]; simp [lanesOf]; rfl
  have g3' := (g2.spend v).grows g3
  have t3 : q3.2.wires ≤ q2.2.wires := g3.wires.2
  have ps : sh.start.val = m.count := p3.1
  step with unmasked_spec i3 (((hv.ext x1).ext x2).ext x3) sh ⟨by simp, by simp only [List.headD_cons, PreNode, hg.len]; omega, by
    have := (has_rep f3.val_one 11264).made
    simp [hg.len, g3'.made, By.reads, By.one, Wv.rep, ps, k3] at this ⊢
    exact this⟩ (by omega) as ⟨nx, c4, i4, w4, x4⟩
  obtain ⟨a4, v4⟩ := unmasked_calls f3 g3' (sh.start.val, sh.end.val)
  refine ⟨_, q3.2.wires, ⟨i4, ((x1.trans x2).trans x3).trans x4, ((((s1.trans s2).grows).trans g3).trans a4.grows).mono (by omega), a4.fine⟩,
    a4.quiet.2.trans (tk.trans (a.quiet.2 ▸ funext fun _ => rfl)), a4.quiet.count.trans k3,
    by rw [a4.quiet.products, n3, a.quiet.products], p3, by rw [← w4.1]; simp [unmasked, lanes, node, hg.len], by rw [← w4.1, ← ps]; exact v4, fun ys => ?_⟩
  have bd : Boards pts ys m _ _ := ((a.boards f ys).trans (show Boards pts ys q2.2 q3.2 _ from b3 ys)).trans (a4.boards f3 ys)
  refine bd.tell ?_
  rw [List.nil_append, List.append_nil, lanesOf]
  refine List.map_congr_left fun i hi => ?_
  have hi := List.mem_range.1 hi
  simp only [List.range_one, List.map_cons, List.map_nil, one_mul, add_zero, Mapping.apply, Mapping.size, Mapping.whole,
    Nat.mod_self, Nat.sub_zero, if_pos hi, Nat.div_eq_of_lt hi, Nat.mod_eq_of_lt hi, mul_zero, zero_add, smul_eq_mul]
end Refine.MoulinMajorityFull.Circ
