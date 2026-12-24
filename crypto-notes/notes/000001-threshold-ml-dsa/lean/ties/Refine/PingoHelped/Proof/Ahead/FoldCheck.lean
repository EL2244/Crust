import Refine.PingoHelped.Proof.Ahead.FoldHalve
/-! # Helpers ahead: the check on any count of levels -/
noncomputable section
namespace Refine.PingoHelped.Ahead
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical Refine.Pingo pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open List (range finRange ofFn)
open glaze_helped (ahead.binary.Big ahead.Sizes)
open Glaze (Runs)
open Refine.Pingo.Signer (sizes)
open glaze_helped.ahead field ControlFlow
open Folding (Triple)
open Refine.Pingo.Cl (V push_is small_is signed_is neg_is grow)

theorem coins_any (hw : Words64) (h : Digest) (sent masks : Slice Fe) {v μ : List F} {one half zz o z} (n : Usize) (hn : n.val ≤ 9)
    (hv : Upto sent.val (2 * n.val) (v[·]!)) (hμ : Upto masks.val (2 * n.val) (μ[·]!)) (ho : Is one o) (hh : Is half 2⁻¹) (hz : Is zz z) (c0 : V)
    (e0 : c0.val = []) : fold.check_loop0 ⟨0#usize, n⟩ h sent masks one half c0 zz ⦃ h' c z' => bytes h'.val = digestAt v (bytes h.val) n.val ∧
      Upto c.val n.val (coinOf v (bytes h.val)) ∧ Is z' (zOf v μ o (bytes h.val) z n.val) ⦄ := by
  unfold fold.check_loop0
  have := @usize_big
  refine index_loop _ (fun k (s : Digest × V × Fe) => bytes s.1.val = digestAt v (bytes h.val) k ∧
    Holds s.2.1.val ([] ++ (range k).map (coinOf v (bytes h.val))) ∧ Is s.2.2 (zOf v μ o (bytes h.val) z k)) _ _ _ _ (by simp)
    ⟨rfl, by simp [e0, Holds], hz⟩ ?_ ?_
  · rintro i it it' ⟨g, c, y⟩ hi e ⟨hg, hc, hy⟩
    dsimp only at hg hc hy
    simp only [fold.check_loop0.body, e, bind_tc_ok]
    step as ⟨k, ek⟩
    step with hv.slice k (by omega) as ⟨f, hf⟩
    step as ⟨k1, e1⟩
    step as ⟨k2, e2⟩
    step with hv.slice k2 (by omega) as ⟨f1, hf1⟩
    step with level_is hw i (by omega) g hf hf1 as ⟨t, g1, ht, hg1⟩
    rw [ek, e2, e1, hg] at ht hg1
    step as ⟨k3, e3⟩
    step with hv.slice k3 (by omega) as ⟨f2, hf2⟩
    step with mul_is hf2 ho as ⟨f3, hf3⟩
    step as ⟨k4, e4⟩
    step with hμ.slice k4 (by omega) as ⟨f4, hf4⟩
    step with add_is hf3 hf4 as ⟨a0, h0⟩
    step as ⟨k5, e5⟩
    step as ⟨k6, e6⟩
    step with hv.slice k6 (by omega) as ⟨f5, hf5⟩
    step with mul_is hf5 ho as ⟨f6, hf6⟩
    step as ⟨k7, e7⟩
    step as ⟨k8, e8⟩
    step with hμ.slice k8 (by omega) as ⟨f7, hf7⟩
    step with add_is hf6 hf7 as ⟨a2, h2⟩
    step with sub_is ht one_is as ⟨t1, ht1⟩
    step as ⟨f8, hf8⟩
    step with sub_is ht hf8 as ⟨t2, ht2⟩
    step with mul_is ht1 ht2 as ⟨f9, hf9⟩
    step with mul_is hf9 hh as ⟨f10, hf10⟩
    step with mul_is hf10 h0 as ⟨f11, hf11⟩
    step with mul_is ht ht2 as ⟨f12, hf12⟩
    step with sub_is hy h0 as ⟨f13, hf13⟩
    step with mul_is hf12 hf13 as ⟨f14, hf14⟩
    step with sub_is hf11 hf14 as ⟨f15, hf15⟩
    step with mul_is ht ht1 as ⟨f16, hf16⟩
    step with mul_is hf16 hh as ⟨f17, hf17⟩
    step with mul_is hf17 h2 as ⟨f18, hf18⟩
    step with add_is hf15 hf18 as ⟨z1, hz1⟩
    step with push_is hc (by simp; omega) ht as ⟨c1, hc1⟩
    refine ⟨_, rfl, hg1, grow _ (coinOf v (bytes h.val)) _ ▸ hc1, hz1.congr ?_⟩
    rw [e3, e4, e6, e5, e8, e7, zOf]
    simp only [coinOf]
    push_cast
    ring
  · rintro it it' ⟨g, c, y⟩ e ⟨hg, hc, hy⟩
    simp only [fold.check_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hg, (holds_upto hc).2, hy⟩

theorem weights_any (n : Usize) (hn : n.val ≤ 9) {c : V} {s} (hc : Upto c.val n.val s) {w : V} (hw : Upto w.val (2 ^ n.val) fun _ => 1) :
    fold.check_loop1 ⟨0#usize, n⟩ n c w ⦃ r => Upto r.val (2 ^ n.val) (weightOf' n.val s n.val) ⦄ := by
  unfold fold.check_loop1
  refine index_loop _ (fun k (x : V) => Upto x.val (2 ^ n.val) fun j => if j < 2 ^ k then weightOf' n.val s k j else 1) _ _ _ _ (by simp)
    (hw.congr le_rfl fun _ _ => by simp [weightOf']) ?_ ?_
  · intro l it it' x hl e h2
    simp only [fold.check_loop1.body, e, bind_tc_ok]
    step with pow_spec l (by omega) as ⟨m, hm⟩
    rw [← hm] at h2
    have m2 : 2 * m.val ≤ 2 ^ n.val := by rw [hm, ← pow_succ']; exact Nat.pow_le_pow_right (by norm_num) hl
    have : 2 ^ n.val ≤ 2 ^ 9 := Nat.pow_le_pow_right (by norm_num) hn
    have := @usize_big
    let G (q j : ℕ) := if j < q ∨ (m.val ≤ j ∧ j < m.val + q) then weightOf' n.val s (l.val + 1) j else if j < m.val then weightOf' n.val s l.val j else 1
    unfold fold.check_loop1_loop0
    refine spec_bind (Pₘ := fun y => Upto y.val (2 ^ n.val) (G m.val)) ?_ ?_
    · refine index_loop _ (fun q (y : V) => Upto y.val (2 ^ n.val) (G q)) _ _ _ _ (by simp) (h2.congr le_rfl fun j _ => by simp [G]) ?_ ?_
      · intro i jt jt' y hi e g
        have lo : G i.val i.val = weightOf' n.val s l.val i.val := by simp only [G]; rw [if_neg (by omega), if_pos hi]
        simp only [fold.check_loop1_loop0.body, e, bind_tc_ok]
        step with g.read i (by omega) as ⟨f, hf⟩
        step as ⟨u, hu, _⟩
        step as ⟨u1, hu1, _⟩
        step with hc.read u1 (by omega) as ⟨f1, hf1⟩
        rw [show u1.val = n.val - 1 - l.val by omega] at hf1
        step with mul_is (hf.congr lo) hf1 as ⟨f2, hf2⟩
        step as ⟨i1, e1⟩
        step with g.write i1 (by omega) as ⟨_, back, hb⟩
        have g4 := (hb _ _ hf2).2
        step with g4.read i (by omega) as ⟨f3, hf3⟩
        step as ⟨i2, e2⟩
        step with g4.read i2 (by omega) as ⟨f4, hf4⟩
        rw [Function.update_of_ne (by omega)] at hf3
        replace hf3 := hf3.congr lo
        rw [e2, ← e1, Function.update_self] at hf4
        step with sub_is hf3 hf4 as ⟨f5, hf5⟩
        step with g4.write i (by omega) as ⟨_, back1, hb1⟩
        refine ⟨_, rfl, (hb1 _ _ hf5).2.congr le_rfl fun j _ => ?_⟩
        by_cases c : j = i.val
        · subst c; simp only [Function.update_self, G]; rw [if_pos (by omega), weightOf', if_pos (by omega)]
        rw [Function.update_of_ne c]
        by_cases c' : j = i1.val
        · subst c'; simp only [Function.update_self, G]
          rw [if_pos (by omega), weightOf', if_neg (by omega), ← hm, e1, Nat.add_sub_cancel_left]
        rw [Function.update_of_ne c']
        exact if_congr (by omega) rfl rfl
      · intro jt jt' y e g
        simp only [fold.check_loop1_loop0.body, e, bind_tc_ok]
        exact (spec_ok _).2 ⟨_, rfl, g⟩
    · intro y g
      refine (spec_ok _).2 ⟨_, rfl, g.congr le_rfl fun j _ => ?_⟩
      rw [pow_succ', ← hm]
      simp only [G]
      by_cases c : j < 2 * m.val
      · rw [if_pos (by omega), if_pos c]
      · rw [if_neg (by omega), if_neg c, if_neg (by omega)]
  · intro it it' x e h2
    simp only [fold.check_loop1.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h2.congr le_rfl fun j hj => if_pos hj⟩

theorem dots_any {x y w : V} {X Y W} (m : Usize) (hx : Upto x.val m.val X) (hy : Upto y.val m.val Y) (hw : Upto w.val m.val W) :
    fold.check_loop2 ⟨0#usize, m⟩ x y w Fe.ZERO Fe.ZERO ⦃ a b =>
      Is a (∑ i ∈ Finset.range m.val, W i * X i) ∧ Is b (∑ i ∈ Finset.range m.val, W i * Y i) ⦄ := by
  unfold fold.check_loop2
  refine index_loop _ (fun k (s : _ × _) => Is s.1 (∑ i ∈ Finset.range k, W i * X i) ∧ Is s.2 (∑ i ∈ Finset.range k, W i * Y i))
    _ _ _ _ (by simp) ⟨zero_is, zero_is⟩ ?_ ?_
  · rintro i it it' ⟨a, b⟩ hi e ⟨ha, hb⟩
    simp only [fold.check_loop2.body, e, bind_tc_ok, alloc.vec.Vec.index_slice_index]
    step with hw.read i hi as ⟨f, hf⟩
    step with hx.read i hi as ⟨f1, hf1⟩
    step with mul_is hf hf1 as ⟨f2, hf2⟩
    step with add_is ha hf2 as ⟨a1, ha1⟩
    step with hw.read i hi as ⟨f3, hf3⟩
    step with hy.read i hi as ⟨f4, hf4⟩
    step with mul_is hf3 hf4 as ⟨f5, hf5⟩
    step with add_is hb hf5 as ⟨b1, hb1⟩
    exact ⟨_, rfl, ha1.congr (Finset.sum_range_succ _ _).symm, hb1.congr (Finset.sum_range_succ _ _).symm⟩
  · rintro it it' ⟨a, b⟩ e h
    simp only [fold.check_loop2.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h⟩

theorem check_any (hw : Words64) {c t m} (hc : Spans c t m) (n : ℕ) (hn : n ≤ 9) (hm : m ≤ 2 ^ n) (h : Digest) (sent masks : Slice Fe) {v μ : List F}
    (uv : Upto sent.val (2 * n + 1) (v[·]!)) (um : Upto masks.val (2 * n) (μ[·]!)) (lm : masks.length = 2 * n) {one o} (ho : Is one o) :
    fold.check c h sent masks one ⦃ y => Is y (checked v μ o n 0 t (bytes h.val)) ⦄ := by
  obtain ⟨lx, ly, ux, uy, cz, z0⟩ := hc
  unfold fold.check
  have := @usize_big
  step as ⟨f0, hf0⟩
  step as ⟨half, hh⟩
  have hh : Is half 2⁻¹ := hh.congr (by rw [hf0.2]; rfl)
  step as ⟨lv, hlv⟩
  have hlv : lv.val = n := by rw [hlv]; simp [lm]
  subst hlv
  step with coins_any hw h sent masks lv hn (uv.congr (by omega) fun _ _ => rfl) um ho hh cz (alloc.vec.Vec.with_capacity Fe lv) rfl as ⟨h1, cs, z, g1, g2, g3⟩
  step with pow_spec lv hn as ⟨w, hw'⟩
  step with alloc.vec.from_elem_spec Fe.Insts.CoreCloneClone Fe.ONE w rfl as ⟨ws, hws, _⟩
  step with weights_any lv hn g2 (w := ws) (by rw [hws, hw']; exact upto_replicate one_is _) as ⟨ws1, g4⟩
  have lc : (alloc.vec.Vec.len c.x).val = m := by simpa using lx
  step with dots_any (alloc.vec.Vec.len c.x) (lc ▸ ux) (lc ▸ uy) (g4.congr (by omega) fun _ _ => rfl) as ⟨a, b, ha, hb⟩
  step as ⟨k, hk⟩
  step with uv.slice k (by omega) as ⟨s, hs⟩
  rw [hk] at hs
  simp only [lift, bind_tc_ok]
  step with encode_is hs as ⟨p, hp⟩
  step with (laws hw).xof _ _ fold_named as ⟨st, hst⟩
  · simp
  have e : parts (Array.make 3#usize [(Array.make 1#usize [fold.LAST]).to_slice, h1.to_slice, p.to_slice]).to_slice.val =
      [[10], bytes h1.val, putF v[2 * lv.val]!] := by
    have : byte fold.LAST = 10 := by unfold fold.LAST; rfl
    simp [parts, hp, this]
  rw [e, g1] at hst
  step as ⟨γ, _, hγ, _⟩
  step with mul_is hs ho as ⟨f1, hf1⟩
  step with sub_is ha hf1 as ⟨f2, hf2⟩
  step with mul_is hγ hf2 as ⟨f3, hf3⟩
  step with mul_is hs hb as ⟨f4, hf4⟩
  step with add_is hf3 hf4 as ⟨f5, hf5⟩
  refine spec_mono (sub_is hf5 g3) fun r hr => hr.congr ?_
  have cut : ∀ (U W : ℕ → F), (∀ i, m ≤ i → U i = 0) → ∑ i ∈ Finset.range m, W i * U i = ∑ i ∈ Finset.range (2 ^ lv.val), W i * U i := fun U W z =>
    Finset.sum_subset (Finset.range_mono hm) fun i _ hi => by rw [z i (by simpa using hi), mul_zero]
  rw [lc, cut _ _ fun i hi => (z0 i hi).1, cut _ _ fun i hi => (z0 i hi).2]
  exact (checked_eq v μ o (bytes h.val) t.Z lv.val lv.val 0 t.X t.Y (by omega)).symm

end Refine.PingoHelped.Ahead
