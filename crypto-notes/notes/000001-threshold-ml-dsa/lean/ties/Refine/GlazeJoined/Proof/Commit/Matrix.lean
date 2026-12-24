import Refine.GlazeJoined.Proof.Commit.Leaves
/-! # The matrix of one polynomial -/
noncomputable section
namespace Refine.GlazeJoined
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_joined Classical Finset
open Common (Bytes)
open Mldsa (Gives read)
open Glaze (F Four Flow Runs Words64 Holds Canon cshake fp fourOf ip text strs stream digest two eight)
open Glaze.Argument (Rows After At InterpIs Fps used eval)
open glaze_proof.field (Fp)
open Glaze.Argument (push_loop getD_map_range map_range_getD)
open ControlFlow
open Glaze.Argument (Reads many sample part Sized sample_fp_runs sample_fps_runs Rows.push reads_map)
attribute [local irreducible] Glaze.Runs
attribute [local simp] zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
open glaze_proof.pcs

abbrev Mat := alloc.vec.Vec Fps
theorem Grid.put {v : List Fps} {m n g} (h : Grid v m n g) {i : ℕ} (hi : i < v.length) (c : Usize) {w : Fp} (cw : Canon w) :
    Grid (v.set i (v[i].set c w)) m n fun r k => if k = c.val ∧ r = i then fp w else g r k := by
  refine (h.set i (a := Function.update (g i) c.val (fp w)) (by rw [alloc.vec.Vec.set_val_eq]; exact (h.2 i hi).set _ cw rfl)).congr fun r _ k _ => ?_
  by_cases q : r = i
  · subst q; rw [Function.update_self, Function.update_apply]; simp
  · rw [Function.update_of_ne q, if_neg fun z => q z.2]
theorem coefficient_spec (a : Slice Fp) (A : List F) (ha : Holds a.val A) (i : Usize) : coefficient a i ⦃ x => Canon x ∧ fp x = A.getD i.val 0 ⦄ := by
  unfold coefficient
  have := ha.length
  dsimp only
  split
  · rename_i c
    have c : i.val < a.val.length := by scalar_tac
    step as ⟨x, ex⟩
    exact ⟨ex ▸ ha.canon c, ex ▸ ha.get c⟩
  · exact (spec_ok _).2 ⟨Glaze.zero_canon, by rw [Glaze.zero_fp, List.getD_eq_default _ _ (by scalar_tac)]⟩

variable (sh : Shape) (P W D : ℕ) (nuj delta : Usize) (a : Slice Fp) (A : List F)
  (hn : sh.mu.val = 17 ∧ sh.lp.val = P ∧ P ≤ 6 ∧ nuj.val = W ∧ (1 ≤ W ∧ W ≤ 4) ∧ delta.val = D ∧ D ≤ 17 ∧ (D ≤ 17 * (W - 1) ∨ D = 0)) (ha : Holds a.val A)
include hn
theorem hide_runs (ys : List (List F)) (c : Usize) (hc : c.val = ys.length + 1 ∧ c.val < W) {f j} (s : Coins) (hs : Gives s f j)
    (m : Mat) (hm : Grid m.val (17 + P) W fun r k => cell W D A ys k r) :
    Runs (poly_matrix_loop0_loop0_loop0 sh ⟨0#usize, sh.lp⟩ s nuj delta m c) (many P (sample f) j) fun r y =>
      Gives r.1 f y.2 ∧ Grid r.2.val (17 + P) W fun r k => cell W D A (ys ++ [y.1]) k r := by
  unfold poly_matrix_loop0_loop0_loop0
  obtain ⟨vm, vp, _, vn, _, vd, _, _⟩ := hn
  have := usize_big
  refine (counts_range 0#usize sh.lp (by simp [vp])).many _ _
    (fun zs j (x : Coins × Mat) => Gives x.1 f j ∧ Grid x.2.val (17 + P) W fun r k => cell W D A (ys ++ [zs]) k r) _ _ _
    ⟨hs, by simpa only [cell_open] using hm⟩ ?_ ?_
  · rintro i it it' ⟨s, m⟩ zs j hi hz e ⟨h1, hm⟩
    have hi : i.val = zs.length := by simpa using hi
    have lm := hm.1
    dsimp only at h1 hm lm
    simp only [poly_matrix_loop0_loop0_loop0.body, e, bind_tc_ok]
    refine Runs.last (sample_fp_runs s h1) ?_
    rintro ⟨x, s'⟩ y - ⟨cx, ex, g⟩
    dsimp only at cx ex g ⊢
    step as ⟨i1, e1⟩
    step as ⟨v, back, ev, eb⟩
    step as ⟨i2, e2⟩
    have fv := hm.2 i1.val (by omega)
    have := fv.length
    subst ev
    step as ⟨u, back1, eu, eb1⟩
    obtain ⟨cu, du⟩ := fv.get (i := i2.val) (by omega)
    rw [← eu] at cu du
    step as ⟨u1, c1, d1⟩
    have m1 := hm.put (i := i1.val) (by omega) i2 c1
    step as ⟨i3, e3⟩
    subst eb eb1
    rw [← alloc.vec.Vec.set_val_eq] at m1
    generalize m.set i1 _ = m' at m1 ⊢
    have l1 := m1.1
    have rest (i4 : Usize) (d : ℕ) (hd : (if ys.length + 2 < W then 0 else D) = d) (e4 : i4.val = d + zs.length) : (do
        let (v2, back2) ← m'.index_mut_usize i4
        let (f2, back3) ← v2.index_mut_usize c
        let f3 ← Fp.Insts.CoreOpsArithSubAssignFp.sub_assign f2 x
        ok (cont (it', s', back2 (back3 f3))) : Result (ControlFlow (Span × Coins × Mat) (Coins × Mat))) ⦃ r => ∃ t, r = cont (it', t) ∧
          Gives t.1 f y.2 ∧ Grid t.2.val (17 + P) W fun r k => cell W D A (ys ++ [zs ++ [y.1]]) k r ⦄ := by
      have : d ≤ 17 := by split at hd <;> omega
      step as ⟨v2, back2, ev2, eb2⟩
      have fv := m1.2 i4.val (by omega)
      have := fv.length
      subst ev2
      step as ⟨t, back3, et, eb3⟩
      obtain ⟨ct, dt⟩ := fv.get (i := c.val) (by omega)
      rw [← et] at ct dt
      step as ⟨t1, c2, d2⟩
      refine ⟨(s', _), rfl, g, ?_⟩
      simp only [eb2, eb3, alloc.vec.Vec.set_val_eq]
      refine (m1.put (by omega) c c2).congr fun r _ k _ => ?_
      beta_reduce at dt du ⊢
      rw [if_neg (by omega)] at dt
      rw [cell_cut W D A ys zs y.1 (by omega) hd, d2, dt, d1, du, ex, e4, hc.1,
        show i2.val = ys.length by omega, show i1.val = 17 + zs.length by omega]
      exact ite_congr rfl (fun q => by rw [q.1, q.2]) fun _ => ite_congr rfl (fun q => by rw [q.1, q.2]) fun _ => rfl
    split
    · rename_i q
      exact rest i 0 (if_pos (by scalar_tac)) (by omega)
    · rename_i q
      step as ⟨i4, e4⟩
      exact rest i4 D (if_neg (by scalar_tac)) (by omega)
  · rintro it it' ⟨s, m⟩ zs j e - h
    simp only [poly_matrix_loop0_loop0_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h⟩
include ha
theorem fill_runs {f j} (s : Coins) (hs : Gives s f j) (m : Mat) (hm : Grid m.val (17 + P) W 0) :
    Runs (poly_matrix_loop0 sh ⟨0#usize, nuj⟩ a s nuj delta m) (many (W - 1) (many P (sample f)) j) fun r y =>
      Gives r.2 f y.2 ∧ Grid r.1.val (17 + P) W fun r k => cell W D A y.1 k r := by
  unfold poly_matrix_loop0
  obtain ⟨vm, vp, _, vn, _, vd, _, _⟩ := id hn
  have := usize_big
  let G (c r' : ℕ) (r k : ℕ) : F := if k < c ∨ k = c ∧ r < r' then cell W D A [] k r else 0
  have put (c r : Usize) (x : Fp) (m : Mat) (it' : Span) (hc : c.val < W) (hr : r.val < 17 + P) (cx : Canon x) (ex : fp x = cell W D A [] c.val r.val)
      (hm : Grid m.val (17 + P) W (G c.val r.val)) : (do
        let (v, back) ← m.index_mut_usize r
        let (_, back1) ← v.index_mut_usize c
        ok (cont (it', back (back1 x))) : Result (ControlFlow (Span × Mat) Mat)) ⦃ y => ∃ t, y = cont (it', t) ∧ Grid t.val (17 + P) W (G c.val (r.val + 1)) ⦄ := by
    have := hm.1
    step as ⟨v, back, ev, eb⟩
    have := (hm.2 r.val (by omega)).length
    subst ev
    step as ⟨_, back1, _, eb1⟩
    refine ⟨_, rfl, ?_⟩
    simp only [eb, eb1, alloc.vec.Vec.set_val_eq]
    refine (hm.put (by omega) c cx).congr fun r' _ k _ => ?_
    simp only [G]
    split
    · rename_i q; rw [q.1, q.2, if_pos (by omega), ex]
    · exact if_congr (by omega) rfl rfl
  refine (counts_range 0#usize nuj (n := W) (by simp [vn])).plain _ _ (fun c (m : Mat) => Grid m.val (17 + P) W (G c 0)) _ _
    (hm.congr fun _ _ _ _ => by simp [G]) ?_ ?_
  · intro c it it' m _ hc e hm
    have hc : c.val < W := by simpa using hc
    simp only [poly_matrix_loop0.body, e, bind_tc_ok]
    step as ⟨i, ei⟩
    split
    · rename_i q
      have q : c.val + 1 < W := by scalar_tac
      refine spec_bind (Pₘ := fun t : Mat => Grid t.val (17 + P) W (G (c.val + 1) 0)) ?_ fun t ht => (spec_ok _).2 ⟨t, rfl, ht⟩
      unfold poly_matrix_loop0_loop1
      refine index_loop _ (fun r (m : Mat) => Grid m.val (17 + P) W (G c.val r)) _ _ _ _ (by simp) hm ?_ ?_
      · intro r it it' m hr e hm
        simp only [poly_matrix_loop0_loop1.body, e, bind_tc_ok, alloc.vec.Vec.index_mut_slice_index]
        have : c.val * sh.mu.val ≤ 4 * 17 := Nat.mul_le_mul (by omega) (by omega)
        step as ⟨i0, e0⟩
        step as ⟨i1, e1⟩
        step with coefficient_spec a A ha i1 as ⟨x, cx, ex⟩
        exact put c r x m it' hc (by omega) cx (by rw [ex, e1, e0, vm]; simp [cell, hid, q, show r.val < 17 by omega, mul_comm]) hm
      · intro it it' m e hm
        simp only [poly_matrix_loop0_loop1.body, e, bind_tc_ok]
        refine (spec_ok _).2 ⟨_, rfl, hm.congr fun r _ k _ => ?_⟩
        simp only [G]
        split_ifs with q1 q2 q2
        · rfl
        · omega
        · obtain rfl : k = c.val := by omega
          simp [cell, hid, show ¬ r < 17 by omega, q.ne]
        · rfl
    · rename_i q
      have q : c.val + 1 = W := by scalar_tac
      step as ⟨i1, e1⟩
      refine spec_bind (Pₘ := fun t : Mat => Grid t.val (17 + P) W (G (c.val + 1) 0)) ?_ fun t ht => (spec_ok _).2 ⟨t, rfl, ht⟩
      unfold poly_matrix_loop0_loop2
      refine index_loop _ (fun r (m : Mat) => D ≤ r ∧ Grid m.val (17 + P) W (G c.val r)) _ _ _ _ (by omega) ⟨vd.ge, hm.congr fun r _ k _ => ?_⟩ ?_ ?_
      · simp only [G]
        split_ifs with q1 q2 q2
        · rfl
        · omega
        · obtain rfl : k = c.val := by omega
          simp [cell, hid, show ¬ c.val + 1 < W by omega, show ¬ D ≤ r by omega]
        · rfl
      · rintro r it it' m hr e ⟨lo, hm⟩
        simp only [poly_matrix_loop0_loop2.body, e, bind_tc_ok, alloc.vec.Vec.index_mut_slice_index]
        have : c.val * sh.mu.val ≤ 4 * 17 := Nat.mul_le_mul (by omega) (by omega)
        step as ⟨i0, e0⟩
        step as ⟨i2, e2⟩
        step as ⟨i3, e3⟩
        step with coefficient_spec a A ha i3 as ⟨x, cx, ex⟩
        refine spec_mono (put c r x m it' hc (by omega) cx (by rw [ex, e3, e2, e0, vm, vd]; simp [cell, hid, q, lo, mul_comm]) hm) ?_
        rintro _ ⟨t, rfl, ht⟩
        exact ⟨t, rfl, by omega, ht⟩
      · rintro it it' m e ⟨-, hm⟩
        simp only [poly_matrix_loop0_loop2.body, e, bind_tc_ok]
        exact (spec_ok _).2 ⟨_, rfl, hm.congr fun r _ k _ => if_congr (by omega) rfl rfl⟩
  · intro it it' m e hm
    simp only [poly_matrix_loop0.body, e, bind_tc_ok]
    refine Runs.last (Q := fun (r : Mat × Coins) y => Gives r.2 f y.2 ∧ Grid r.1.val (17 + P) W fun r k => cell W D A y.1 k r) ?_
      (by rintro ⟨m, s⟩ y - h; exact (spec_ok _).2 ⟨_, rfl, h⟩)
    unfold poly_matrix_loop0_loop0
    refine (counts_range 1#usize nuj (n := W - 1) (by simp; omega)).many _ _
      (fun ys j (x : Coins × Mat) => Gives x.1 f j ∧ Grid x.2.val (17 + P) W fun r k => cell W D A ys k r) _ _ _
      ⟨hs, hm.congr fun r _ k hk => if_pos (by simp; omega)⟩ ?_ ?_
    · rintro c it it' ⟨s, m⟩ ys j hi hz e ⟨h1, hm⟩
      simp only [poly_matrix_loop0_loop0.body, e, bind_tc_ok]
      refine Runs.last (hide_runs sh P W D nuj delta A hn ys c (by simp at hi; omega) s h1 m hm) ?_
      rintro ⟨s', m'⟩ y - h
      exact (spec_ok _).2 ⟨_, rfl, h⟩
    · rintro it it' ⟨s, m⟩ zs j e - h
      simp only [poly_matrix_loop0_loop0.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, h⟩

end Refine.GlazeJoined
