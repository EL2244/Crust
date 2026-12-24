import Refine.GraupelKeygen.Proof.Program.EarlyBase
import Refine.MoulinUnaided.Proof.Scalar
/-! # The loops of rounds 4 and 5 -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Refine.GraupelKeygen.Program.Early
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow _root_.Moulin Rust moulin_mpc Finset
open Refine.MoulinUnaided Refine.MoulinUnaided.Prog Layout
open Refine.MoulinUnaided.Wire (Abort)
open graupel_keygen (draws.places.MAIN draws.places.OPENING draws.places.LOCK_KEY draws.places.LOCK_KEYS draws.places.OK
  draws.places.G draws.places.G_OK)
open graupel_keygen.program (Secrets Tests)
variable [graupel_keygen.Ext] {R : Prog.Run} {p : program.Program} {ls : List Line} {h c : ℕ} (s : St R p ls h c)

theorem p_val : moulin_core.field.P ⦃ r => r.val = Moulin.P ⦄ := Refine.MoulinUnaided.p_spec
theorem snoc (f : ℕ → Line) (j : ℕ) : ls ++ (List.range j).map f ++ [f j] = ls ++ (List.range (j + 1)).map f := by
  simp [List.range_succ]
include s
theorem locks_loop {x : Secrets} (hp : ls ++ (List.range 5).map .lock <+: order) (hm : MapsAre x.maps)
    (pr : At p x.products.val[0]! 153728 (twin · 0) ∧ At p x.products.val[1]! 153728 (twin · 1)) {g o : program.Wires}
    (hg : Has R p g 4800 (lockKey R.vals)) (rg : Rdys p g) (ho : Has R p o 30464 (smallPoints (okey R.vals))) (ro : Rdys p o)
    (e0 : x.lock_products.val = []) (hc : c + 2 ^ 22 < 2 ^ 31) :
    Secrets.multiply_locks_loop ⟨0#usize, draws.places.LOCK_KEYS⟩ x.round x.sets x.maps x.squares x.products x.thinning
      x.trit_twins x.trits x.sk x.ok x.g x.lock_products x.square_points x.correlation x.a x.a_squares x.norm_squares x.tests p g o
      ⦃ y => Go R p y.2 ls ((List.range 5).map .lock) h c (2 ^ 22) ∧
        Each R y.2 y.1.val 5 30464 fun j i => times R.vals (.lock j) (30464 * j + i) i ⦄ := by
  unfold Secrets.multiply_locks_loop
  refine index_loop _ (fun j (y : alloc.vec.Vec program.Wires × program.Program) =>
    Go R p y.2 ls ((List.range j).map .lock) h c (j * 2 ^ 19) ∧
      Each R y.2 y.1.val j 30464 fun j i => times R.vals (.lock j) (30464 * j + i) i) _ _ _ _ (by simp)
    ⟨go_of (Later.refl R p) s (by simp) (by omega), ⟨by simp [e0], fun k hk => absurd hk (by simp)⟩⟩ ?_ ?_
  · rintro j it it' ⟨v, p1⟩ hj e ⟨g1, ev⟩
    have hj : j.val < 5 := lock_keys_val ▸ hj
    dsimp only at g1 ev
    have s1 := g1.st
    have f1 := s1.good.toFormed
    simp only [Secrets.multiply_locks_loop.body, e, bind_tc_ok]
    refine spec_bind (Pl.mul_is (n := 960 * j.val) (by rw [lock_key_val]) (by omega)) fun i1 h1 => ?_
    refine spec_bind (Pl.add_is (n := j.val + 1) (by simp) (by omega)) fun i2 h2 => ?_
    refine spec_bind (Pl.mul_is (n := 960 * (j.val + 1)) (by rw [lock_key_val, h2]) (by omega)) fun i3 h3 => ?_
    refine spec_bind (has_slice f1 (hg.mono g1.later) (by omega) (by omega)) fun w hw => ?_
    rw [show i3.val - i1.val = 960 by omega, h1] at hw
    refine spec_bind (spread_spec s1.good hw.1 (hw.2 (rg.mono hg.valid g1.later)) (s1.room (by omega))) ?_
    rintro ⟨k, p2⟩ ⟨q2, hk, rk⟩
    have hk : Has R p2 k 15360 (spread R.vals j) := hk.congr fun i _ => by rw [spread, Nat.add_assoc]
    have s2 := quiet s1 q2
    refine spec_bind (points_small_spec s2.good hm hk rk (s2.room (by omega))) ?_
    rintro ⟨t, p3⟩ ⟨q3, ht, rt⟩
    have s3 := quiet s2 q3
    refine spec_bind (concat_points s3.good ht rt (s3.room (by omega))) ?_
    rintro ⟨u, p4⟩ ⟨q4, hu, ru⟩
    have s4 := quiet s3 q4
    have l4 : Later R p1 p4 := (q2.toLater.trans q3.toLater).trans q4.toLater
    have l := g1.later.trans l4
    refine spec_bind lock_products_val fun i4 h4 => ?_
    refine spec_bind (Pl.mul_is (n := 30464 * j.val) (by rw [h4]) (by omega)) fun i5 h5 => ?_
    refine spec_bind lock_products_val fun i6 h6 => ?_
    refine spec_bind (product_masks_spec s4.good.toFormed ⟨pr.1.mono l, pr.2.mono l⟩ (by omega)) fun a ha => ?_
    rw [h5, h6] at ha
    refine spec_bind (Pl.array_at _ (by decide)) ?_
    rintro _ rfl
    refine spec_bind (Pl.array_at _ (by decide)) ?_
    rintro _ rfl
    refine spec_bind (product_line s4 (prefix_step hp hj) (n := 30464) (t := 30464 * j.val) rfl (by omega) (fun _ _ => rfl) hu (ho.mono l)
      ru (ro.mono ho.valid l) (fun i _ => ⟨?_, ?_⟩) ha.1 ha.2 (by omega)) ?_
    · rw [value, if_pos (by omega), show 2 * i / 2 = i by omega]
    · rw [value, if_neg (by omega), show (2 * i + 1) / 2 = i by omega]
    rintro ⟨z, p5⟩ ⟨g5, hz⟩
    refine spec_bind (Pl.push_is _ _ (by rw [ev.1]; omega)) fun v' h' => spec.ret ⟨(v', p5), rfl,
      go_of (l.trans g5.later) g5.st (snoc _ _) (by omega), ?_⟩
    rw [h']; exact each_push (ev.mono (l4.trans g5.later)) hz
  · rintro it it' ⟨v, p1⟩ e ⟨g1, ev⟩
    simp only [Secrets.multiply_locks_loop.body, e, bind_tc_ok]
    rw [lock_keys_val] at g1 ev
    exact spec.ret ⟨_, rfl, g1.weaken (by omega), ev⟩

theorem pairs_loop {t : Tests} {m : gadgets.Masks} (hp : ls ++ (List.range 6).map .pairs <+: order) (hm : MasksAt p m 0)
    (a : Each R p t.candidates.val 6 44 (bitOf R.vals)) (row : ∀ w ∈ t.candidates.val, InRow w) (r : AllRdy p t.candidates.val)
    (e0 : t.pairs.val = []) (hc : c + 2 ^ 11 < 2 ^ 31) :
    Tests.impl.pairs t p m ⦃ y => Go R p y.2.1 ls ((List.range 6).map .pairs) h c (2 ^ 11) ∧ MasksAt y.2.1 y.2.2 132 ∧
      ∃ v, y.1 = { t with pairs := v } ∧ Each R y.2.1 v.val 6 22 (pair R.vals) ⦄ := by
  unfold Tests.impl.pairs Tests.impl.pairs_loop
  refine index_loop _ (fun j (y : Tests × program.Program × gadgets.Masks) =>
    Go R p y.2.1 ls ((List.range j).map .pairs) h c (j * 2 ^ 8) ∧ MasksAt y.2.1 y.2.2 (22 * j) ∧
      ∃ v, y.1 = { t with pairs := v } ∧ Each R y.2.1 v.val j 22 (pair R.vals)) _ _ _ _ (by simp)
    ⟨go_of (Later.refl R p) s (by simp) (by omega), hm, t.pairs, rfl, ⟨by simp [e0], fun k hk => absurd hk (by simp)⟩⟩ ?_ ?_
  · rintro j it it' ⟨t1, p1, m1⟩ hj e ⟨g1, m1', v, et, ev⟩
    obtain rfl : t1 = _ := et
    have hj : j.val < 6 := candidates_val ▸ hj
    dsimp only at g1 ev m1'
    have s1 := g1.st
    have bl : (Line.pairs j).blind = 163464 + 22 * j.val := by
      generalize j.val = k at hj
      interval_cases k <;> first | rfl | decide +kernel
    simp only [Tests.impl.pairs_loop.body, e, bind_tc_ok]
    refine spec_bind (Pl.div_is (d := 2) rfl (by norm_num)) fun i hi => ?_
    rw [bits_val] at hi
    refine spec_bind (take_spec s1.good.toFormed m1' (by omega)) ?_
    rintro ⟨w, m2⟩ ⟨hw, m2'⟩
    rw [show i.val = 22 by omega] at hw m2'
    refine spec_bind (index_at _ (by rw [a.1]; exact hj)) ?_
    rintro _ rfl
    obtain ⟨hb, rb⟩ := each_rdy a r g1.later hj
    refine spec_bind (bit_pairs_spec s1 (prefix_step hp hj) hb rb
      (row _ (by rw [getElem!_pos t.candidates.val j.val (a.1 ▸ hj)]; exact List.getElem_mem _)) (bl ▸ hw) (by omega)) ?_
    rintro ⟨z, p2⟩ ⟨g2, hz⟩
    refine spec_bind (Pl.push_is _ _ (by rw [ev.1]; omega)) fun v' h' => spec.ret ⟨(_, p2, m2), rfl,
      go_of (g1.later.trans g2.later) g2.st (snoc _ _) (by omega), MasksAt.mono m2' g2.later, v', rfl, ?_⟩
    rw [h']; exact each_push (ev.mono g2.later) hz
  · rintro it it' ⟨t1, p1, m1⟩ e ⟨g1, a1⟩
    simp only [Tests.impl.pairs_loop.body, e, bind_tc_ok]
    rw [candidates_val] at g1 a1
    exact spec.ret ⟨_, rfl, g1.weaken (by omega), a1⟩

theorem tie_locks_spec {x : Secrets} (hp : ls ++ (List.range 5).map (fun j => .tie (143040 + 15360 * j) 15360) <+: order)
    (hm : MapsAre x.maps) (a : SetsAre x.sets.val ls)
    (e : Each R p x.lock_products.val 5 30464 fun j i => times R.vals (.lock j) (30464 * j + i) i)
    (r : AllRdy p x.lock_products.val) (hc : c + 2 ^ 21 < 2 ^ 31) :
    Secrets.tie_locks x p ⦃ y => let ms := (List.range 5).map fun j => Line.tie (143040 + 15360 * j) 15360
      Go R p y.2 ls ms h c (2 ^ 21) ∧ ∃ z, y.1 = { x with sets := z } ∧ SetsAre z.val (ls ++ ms) ⦄ := by
  unfold Secrets.tie_locks Secrets.tie_locks_loop
  refine index_loop _ (fun j (y : Secrets × program.Program) =>
    Go R p y.2 ls ((List.range j).map fun j => .tie (143040 + 15360 * j) 15360) h c (j * 2 ^ 18) ∧
      ∃ z, y.1 = { x with sets := z } ∧ SetsAre z.val (ls ++ (List.range j).map fun j => .tie (143040 + 15360 * j) 15360)) _ _ _ _
    (by simp) ⟨go_of (Later.refl R p) s (by simp) (by omega), x.sets, rfl, by simpa using a⟩ ?_ ?_
  · rintro j it it' ⟨x1, p1⟩ hj e' ⟨g1, z, ex, sz⟩
    obtain rfl : x1 = _ := ex
    have hj : j.val < 5 := lock_keys_val ▸ hj
    dsimp only at g1
    have s1 := g1.st
    simp only [Secrets.tie_locks_loop.body, e', bind_tc_ok]
    refine spec_bind (index_at _ (by rw [e.1]; exact hj)) ?_
    rintro _ rfl
    obtain ⟨hb, rb⟩ := each_rdy e r g1.later hj
    refine spec_bind (runs_spec s1.good.toFormed (n := 119) (len := 256) hb row_val (by norm_num)) fun v hv => ?_
    refine spec_bind (from_small_spec s1.good hm (v := v.deref) (X := fun i => times R.vals (.lock j) (30464 * j.val + i) i)
      (by first | exact hv.1 | simpa using hv.1) (by first | exact hv.2.1 rb | simpa using hv.2.1 rb) (s1.room (by omega))) ?_
    rintro ⟨w, p2⟩ ⟨q2, hw, rw⟩
    have s2 := quiet s1 q2
    refine spec_bind g_ok_val fun g hg => ?_
    refine spec_bind (Pl.mul_is (n := 15360 * j.val) (by rw [opening_val]) (by omega)) fun i hi => ?_
    refine spec_bind (Pl.add_is (n := 143040 + 15360 * j.val) (by rw [hg, hi]) (by omega)) fun i1 h1 => ?_
    refine spec_bind (tie_spec s2 (x := { x with sets := z }) sz (prefix_step hp hj) h1
      (hw.congr fun i hi => secret_lock hj hi) rw (by omega)) ?_
    rintro ⟨x2, p3⟩ ⟨g3, z', ex, sz'⟩
    exact spec.ret ⟨(x2, p3), rfl, go_of ((g1.later.trans q2.toLater).trans g3.later) g3.st (snoc _ _) (by omega), z', ex,
      snoc (ls := ls) _ _ ▸ sz'⟩
  · rintro it it' ⟨x1, p1⟩ e' ⟨g1, a1⟩
    simp only [Secrets.tie_locks_loop.body, e', bind_tc_ok]
    rw [lock_keys_val] at g1 a1
    exact spec.ret ⟨_, rfl, g1.weaken (by omega), a1⟩

theorem compare_spec {t : Tests} (a : Each R p t.candidates.val 6 44 (bitOf R.vals)) (ra : AllRdy p t.candidates.val)
    (b : Each R p t.pairs.val 6 22 (pair R.vals)) (rb : AllRdy p t.pairs.val) (e : CmpsAre R p t.ranges [] True)
    (hc : c + 2 ^ 12 < 2 ^ 31) :
    Tests.compare_with_p t p ⦃ y => Go R p y.2 ls [] h c (2 ^ 12) ∧ ∃ C, y.1 = { t with ranges := C } ∧
      CmpsAre R y.2 C ((List.range 6).map fun c => digits R.vals c Moulin.P) True ⦄ := by
  unfold Tests.compare_with_p Tests.compare_with_p_loop
  refine index_loop _ (fun j (y : Tests × program.Program) => Go R p y.2 ls [] h c (j * 2 ^ 9) ∧ ∃ C, y.1 = { t with ranges := C } ∧
      CmpsAre R y.2 C ((List.range j).map fun c => digits R.vals c Moulin.P) True) _ _ _ _ (by simp)
    ⟨go_of (Later.refl R p) s (by simp) (by omega), t.ranges, rfl, by simpa using e⟩ ?_ ?_
  · rintro j it it' ⟨t1, p1⟩ hj e' ⟨g1, C, et, hC⟩
    obtain rfl : t1 = _ := et
    have hj : j.val < 6 := candidates_val ▸ hj
    dsimp only at g1 hC
    have s1 := g1.st0
    simp only [Tests.compare_with_p_loop.body, e', bind_tc_ok]
    refine spec_bind (index_at _ (by rw [a.1]; exact hj)) ?_
    rintro _ rfl
    refine spec_bind (index_at _ (by rw [b.1]; exact hj)) ?_
    rintro _ rfl
    refine spec_bind p_val fun k hk => ?_
    obtain ⟨ha, ra'⟩ := each_rdy a ra g1.later hj
    obtain ⟨hb, rb'⟩ := each_rdy b rb g1.later hj
    refine spec_bind (push_spec s1.good s1.one hC (by simp; omega) ha ra' hb rb' (by rw [hk]; decide +kernel) (s1.room (by omega))) ?_
    rintro ⟨C', p2⟩ ⟨q2, hC'⟩
    refine spec.ret ⟨(_, p2), rfl, go_of (g1.later.trans q2.toLater) (quiet s1 q2) (by simp) (by omega), C', rfl, ?_⟩
    rw [List.range_succ, List.map_append, ← hk]
    exact hk ▸ hC'
  · rintro it it' ⟨t1, p1⟩ e' ⟨g1, a1⟩
    simp only [Tests.compare_with_p_loop.body, e', bind_tc_ok]
    rw [candidates_val] at g1 a1
    exact spec.ret ⟨_, rfl, g1.weaken (by omega), a1⟩
end Refine.GraupelKeygen.Program.Early
