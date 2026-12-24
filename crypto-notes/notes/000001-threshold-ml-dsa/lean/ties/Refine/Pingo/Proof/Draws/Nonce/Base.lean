import Refine.Pingo.Proof.Draws.Centres
import Refine.Pingo.Proof.Draws.Round
import Refine.Glaze.Proof.Draw.Stream
import Refine.GlazeProof.Proof.Runs
import Refine.Gauss.Main
import Refine.Pingo.Proof.Wire.Bits
/-! # The integer draw of a nonce -/
noncomputable section
namespace Refine.Pingo
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open Refine.Glaze (Runs firstKept draws retry)
open _root_.Pingo.Squares (Vectors horner variance)
open _root_.Pingo.Relation (spin adjoint)
namespace Nc
open Dr Rn Sq

theorem secret_spec {d f i} (h : Gives d f i) : nonce.secret d ⦃ z d' => bytes z.val.val = read f i 64 ∧ Gives d' f (i + 64) ⦄ := by
  unfold nonce.secret
  simp only [zeroize.Zeroizing.new, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, bind_tc_ok, core.array.Array.index_mut,
    core.ops.index.IndexMutSlice, core.slice.index.Slice.index_mut, core.slice.index.SliceIndexRangeFullSlice,
    core.slice.index.SliceIndexRangeFullSlice.index_mut, uncurry_apply_pair]
  have ls : (Array.repeat 64#usize 0#u8).to_slice.length = 64 := by simp
  step with Glaze.fill_spec d _ h as ⟨d', y, g1, g2, g3⟩
  rw [ls] at g1 g2 g3
  exact ⟨by rw [back_val _ _ g1, g2], g3⟩

abbrev vars (r : Coin.Row) (p : Bool) : ℕ × ℕ := ((variance r p).toNat, 1)
/-- s holds the variances of the row, the shape of the sampler, and the sums of the rounder. -/
def Ready (s : nonce.Samplers) (r : Coin.Row) : Prop := ints s.variances.val = [variance r false, variance r true] ∧
  Gauss.IsShape s.shape (vars r false) (vars r true) 5 6 ∧ round.Rounder.new = ok s.rounder
theorem new_spec {d r} (h : OnRow d r) : nonce.Samplers.new d.row ⦃ s => Ready s r ⦄ := by
  have t : ∀ r ∈ Coin.rows.take 10, Gauss.Fits (vars r false) (vars r true) 5 6 ∧ 0 < r.active ∧ r.active < 18 ∧ r.dev1 < 2 ^ 20 ∧
      r.dev2 < 2 ^ 20 := by decide +kernel
  obtain ⟨t1, t2, t3, t4, t5⟩ := t r h.2
  have m0 := variance_mem h false
  have m1 := variance_mem h true
  have d1 := h.1.dev1; have d2 := h.1.dev2
  have var : shape.variances d.row ⦃ v => ints v.val = [variance r false, variance r true] ⦄ := by
    unfold shape.variances
    simp only [lift, bind_tc_ok]
    have a : (UScalar.hcast .I64 d.row.active).val = r.active := by
      rw [UScalar.hcast_val_eq, h.1.active]; exact b64 (by omega) (by omega)
    have p1 : 0 ≤ d.row.dev1.val * d.row.dev1.val ∧ d.row.dev1.val * d.row.dev1.val < 2 ^ 40 := by rw [d1]; constructor <;> nlinarith
    have p2 : 0 ≤ d.row.dev2.val * d.row.dev2.val ∧ d.row.dev2.val * d.row.dev2.val < 2 ^ 40 := by rw [d2]; constructor <;> nlinarith
    have c : shape.CELL.val = 5592406 := by simp [shape.CELL]
    step as ⟨i, e⟩
    step as ⟨i1, e1⟩
    step as ⟨i2, e2⟩
    step as ⟨i3, e3⟩
    have v1 : i1.val = variance r false := by
      rw [e1, e, a, d1, Int.tdiv_eq_ediv_of_nonneg (by positivity)]; simp [variance, sq]
    have v3 : i3.val = variance r true + 5592406 := by
      rw [e3, e2, a, d2, Int.tdiv_eq_ediv_of_nonneg (by positivity)]; simp [variance, sq]
    step as ⟨i4, e4⟩
    simp [ints, v1, e4, v3, c]
  unfold nonce.Samplers.new
  step with var as ⟨v, hv⟩
  have lv : v.val.length = 2 := v.property
  obtain ⟨a, b, e⟩ := List.length_eq_two.1 lv
  have ab : a.val = variance r false ∧ b.val = variance r true := by simpa [e, ints] using hv
  simp only [lift, bind_tc_ok, L_eq, K_eq]
  step as ⟨x, ex⟩
  step as ⟨y, ey⟩
  have vx : (IScalar.hcast .U64 x).val = (variance r false).toNat := by
    rw [IScalar.hcast_val_eq, ex]; simp only [e, List.getElem_cons_zero, ab.1]; congr 1; exact Int.emod_eq_of_lt (by omega) (by show _ < 2 ^ 64; omega)
  have vy : (IScalar.hcast .U64 y).val = (variance r true).toNat := by
    rw [IScalar.hcast_val_eq, ey]; simp only [e, List.getElem_cons_succ, List.getElem_cons_zero, ab.2]; congr 1
    exact Int.emod_eq_of_lt (by omega) (by show _ < 2 ^ 64; omega)
  step with Gauss.new_spec (IScalar.hcast .U64 x, 1#u64) (IScalar.hcast .U64 y, 1#u64) 5#usize 6#usize (by rw [vx, vy]; exact t1) as ⟨s, hs⟩
  obtain ⟨w, hw⟩ := rounder_new
  rw [vx, vy] at hs
  rw [hw]
  simp only [bind_tc_ok, spec_ok]
  exact ⟨hv, hs, hw⟩

abbrev Blocks := zeroize.Zeroizing (alloc.vec.Vec (Std.Array U8 136#usize))
theorem block_fill (t l : Usize) (ht : t.val < 80) (hl : l.val < 4) (w : Slice Lanes) (lw : w.length = 17) (b : Blocks) (lb : b.val.length = 320)
    (f : ℕ → Flow) (hw : WordsOf w.val f (17 * t.val)) :
    nonce.Samplers.draw_loop0_loop0_loop0_loop0 ⟨0#usize, stream.WORDS⟩ b t w l ⦃ r => r.val.length = 320 ∧
      bytes (r.val.val[4 * t.val + l.val]!).val = read (f l.val) (136 * t.val) 136 ∧ ∀ n ≠ 4 * t.val + l.val, r.val.val[n]! = b.val.val[n]! ⦄ := by
  have W : stream.WORDS.val = 17 := by simp [stream.WORDS]
  have := LANES_val
  unfold nonce.Samplers.draw_loop0_loop0_loop0_loop0
  refine index_loop _ (fun k (r : Blocks) => r.val.length = 320 ∧
    (bytes (r.val.val[4 * t.val + l.val]!).val).take (8 * k) = read (f l.val) (136 * t.val) (8 * k) ∧
    ∀ n ≠ 4 * t.val + l.val, r.val.val[n]! = b.val.val[n]!) _ _ _ _ (by simp) ⟨lb, by simp [Mldsa.read], fun _ _ => rfl⟩ ?_ ?_
  · rintro i it it' r hi e ⟨h1, h2, h3⟩
    rw [W] at hi
    simp only [nonce.Samplers.draw_loop0_loop0_loop0_loop0.body, e, bind_tc_ok, lift, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut,
      uncurry_apply_pair]
    step as ⟨i0, e0⟩
    step as ⟨i1, e1⟩
    step as ⟨a, back, ea, eb⟩
    step as ⟨i2, e2⟩
    step as ⟨i3, e3⟩
    step as ⟨i4, e4⟩
    step as ⟨s, back1, es, ls, eb1⟩
    step with slice_get w i (by scalar_tac) as ⟨x, ex⟩
    step with get_spec x l hl as ⟨v, ev⟩
    step as ⟨s2, e5⟩
    have n1 : i1.val = 4 * t.val + l.val := by rw [e1, e0, this]
    have la : a.val.length = 136 := a.property
    refine ⟨_, rfl, by simpa [eb] using h1, ?_, fun n hn => ?_⟩
    · have vv : v.val = number (read (f l.val) (136 * t.val + 8 * i.val) 8) := by
        rw [ev, ex, hw l.val hl i.val (by scalar_tac)]; congr 2; omega
      have b8 : bytes s2.val = read (f l.val) (136 * t.val + 8 * i.val) 8 := by
        rw [e5, to_slice_val, u64_to_le, vv]
        have := le_number (read (f l.val) (136 * t.val + 8 * i.val) 8)
        rwa [show (read (f l.val) (136 * t.val + 8 * i.val) 8).length = 8 by simp [Mldsa.read]] at this
      have l2 : s2.val.length = 8 := by simp [e5]
      have add : read (f l.val) (136 * t.val) (8 * (i.val + 1)) = read (f l.val) (136 * t.val) (8 * i.val) ++ read (f l.val) (136 * t.val + 8 * i.val) 8 := by
        rw [Nat.mul_succ]; unfold Mldsa.read; rw [List.ofFn_add]; simp [Nat.add_assoc]
      rw [add, ← h2, ← b8, ← n1]
      simp only [eb, alloc.vec.Vec.set_val_eq]
      rw [getElem!_pos (List.set _ _ _) _ (by rw [List.length_set]; scalar_tac), List.getElem_set_self, eb1, getElem!_pos r.val.val _ (by scalar_tac), ← ea, e2]
      simp only [bytes, ← List.map_take, ← List.map_append]
      congr 1
      refine List.ext_getElem (by simp; omega) fun j j1 j2 => ?_
      have j3 : j < 8 * (i.val + 1) := by simp at j1; omega
      rw [List.getElem_take]
      by_cases c : j < 8 * i.val
      · rw [List.getElem_append_left (by simp; omega), List.getElem_take, List.getElem_setSlice!_prefix _ _ _ _ ⟨c, by omega⟩]
      · rw [List.getElem_append_right (by simp; omega), List.getElem_setSlice!_middle _ _ _ _ (by omega)]
        simp [show min (8 * i.val) 136 = 8 * i.val by omega]
    · simp only [eb, alloc.vec.Vec.set_val_eq]
      rw [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (by omega), ← List.getElem!_eq_getElem?_getD, h3 n hn]
  · rintro it it' r e ⟨h1, h2, h3⟩
    simp only [nonce.Samplers.draw_loop0_loop0_loop0_loop0.body, e, bind_tc_ok]
    rw [W, List.take_of_length_le (by simp [bytes])] at h2
    exact ⟨_, rfl, h1, h2, h3⟩

theorem blocks_fill (hx : Laws) (n : Usize) (hn : n.val = 80) (b : Blocks) (lb : b.val.length = 320) (x f) (h : Ahead x f 0) :
    nonce.Samplers.draw_loop0_loop0 ⟨0#usize, n⟩ b x ⦃ r => r.val.length = 320 ∧
      ∀ k < 320, bytes (r.val.val[k]!).val = read (f (k % 4)) (136 * (k / 4)) 136 ⦄ := by
  unfold nonce.Samplers.draw_loop0_loop0
  refine index_loop _ (fun t (s : Blocks × stream.Four) => s.1.val.length = 320 ∧ Ahead s.2 f t ∧
    ∀ k < 4 * t, bytes (s.1.val.val[k]!).val = read (f (k % 4)) (136 * (k / 4)) 136) _ _ _ _ (by simp) ⟨lb, h, by simp⟩ ?_ ?_
  · rintro t it it' ⟨r, y⟩ ht e ⟨h1, h2, h3⟩
    simp only [nonce.Samplers.draw_loop0_loop0.body, e, bind_tc_ok]
    step with block_spec hx h2 as ⟨w, y', g1, g2, g3⟩
    have inner : nonce.Samplers.draw_loop0_loop0_loop0 ⟨0#usize, stream.LANES⟩ r t w ⦃ r' => r'.val.length = 320 ∧
        ∀ k < 4 * t.val + 4, bytes (r'.val.val[k]!).val = read (f (k % 4)) (136 * (k / 4)) 136 ⦄ := by
      unfold nonce.Samplers.draw_loop0_loop0_loop0
      refine index_loop _ (fun l (s : Blocks) => s.val.length = 320 ∧
        ∀ k < 4 * t.val + l, bytes (s.val.val[k]!).val = read (f (k % 4)) (136 * (k / 4)) 136) _ _ _ _ (by simp) ⟨h1, h3⟩ ?_ ?_
      · rintro l it it' s hl e ⟨k1, k2⟩
        rw [LANES_val] at hl
        simp only [nonce.Samplers.draw_loop0_loop0_loop0.body, e, bind_tc_ok]
        step with block_fill t l (by omega) hl w g1 s k1 f g2 as ⟨s', m1, m2, m3⟩
        refine ⟨_, rfl, m1, fun k hk => ?_⟩
        by_cases c : k = 4 * t.val + l.val
        · rw [c, m2]; congr 2 <;> omega
        · rw [m3 k c]; exact k2 k (by omega)
      · rintro it it' s e k
        simp only [nonce.Samplers.draw_loop0_loop0_loop0.body, e, bind_tc_ok]
        exact ⟨_, rfl, LANES_val ▸ k⟩
    step with inner as ⟨r', m1, m2⟩
    exact ⟨_, rfl, m1, g3, m2⟩
  · rintro it it' ⟨r, y⟩ e ⟨h1, _, h3⟩
    simp only [nonce.Samplers.draw_loop0_loop0.body, e, bind_tc_ok]
    exact ⟨_, rfl, h1, fun k hk => h3 k (by omega)⟩

theorem widen_all (n : Usize) (hn : n.val = 11) (s : zeroize.Zeroizing (alloc.vec.Vec (Std.Array I32 256#usize))) (ls : s.val.length = 11)
    (o : zeroize.Zeroizing (alloc.vec.Vec Ints)) (lo : o.val.length = 11) :
    nonce.Samplers.draw_loop0_loop1 ⟨0#usize, n⟩ s o ⦃ r => r.val.length = 11 ∧ ∀ p < 2816, val r.val.val p = val s.val.val p ⦄ := by
  unfold nonce.Samplers.draw_loop0_loop1
  refine index_loop _ (fun j (r : zeroize.Zeroizing (alloc.vec.Vec Ints)) => r.val.length = 11 ∧ ∀ p < 256 * j, val r.val.val p = val s.val.val p)
    _ _ _ _ (by simp) ⟨lo, by simp⟩ ?_ ?_
  · rintro j it it' r hj e ⟨h1, h2⟩
    simp only [nonce.Samplers.draw_loop0_loop1.body, e, bind_tc_ok]
    have inner : nonce.Samplers.draw_loop0_loop1_loop0 ⟨0#usize, 256#usize⟩ s r j ⦃ r' => r'.val.length = 11 ∧
        ∀ p < 256 * j.val + 256, val r'.val.val p = val s.val.val p ⦄ := by
      unfold nonce.Samplers.draw_loop0_loop1_loop0
      refine index_loop _ (fun i (r : zeroize.Zeroizing (alloc.vec.Vec Ints)) => r.val.length = 11 ∧
        ∀ p < 256 * j.val + i, val r.val.val p = val s.val.val p) _ _ _ _ (by simp) ⟨h1, h2⟩ ?_ ?_
      · rintro i it it' r hi e ⟨k1, k2⟩
        have hi : i.val < 256 := hi
        simp only [nonce.Samplers.draw_loop0_loop1_loop0.body, e, bind_tc_ok, lift, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut,
          zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, uncurry_apply_pair, alloc.vec.Vec.index_slice_index]
        step with vec_get s.val j (by scalar_tac) as ⟨a, ea⟩
        step with get_spec a i hi as ⟨v, ev⟩
        step as ⟨x, back, ex, eb⟩
        step with upd_spec x i _ hi as ⟨x1, e1⟩
        refine ⟨_, rfl, by simpa [eb] using k1, fun p hp => ?_⟩
        have := val_set r.val.val j i (by scalar_tac) hi (IScalar.cast .I64 v) p
        rw [getElem!_pos r.val.val _ (by scalar_tac)] at this
        simp only [eb, e1, ex, alloc.vec.Vec.set_val_eq]
        rw [this]
        by_cases c : p = 256 * j.val + i.val
        · have b : -2 ^ 31 ≤ v.val ∧ v.val < 2 ^ 31 := by scalar_tac
          rw [c, Function.update_self, IScalar.cast_val_eq, val, show (256 * j.val + i.val) / 256 = j.val by omega,
            show (256 * j.val + i.val) % 256 = i.val by omega, ← ea, ← ev]
          exact b32 b.1 b.2
        · rw [Function.update_of_ne c]; exact k2 p (by omega)
      · rintro it it' r e k
        simp only [nonce.Samplers.draw_loop0_loop1_loop0.body, e, bind_tc_ok]
        exact ⟨_, rfl, k⟩
    step with inner as ⟨r', m1, m2⟩
    exact ⟨_, rfl, m1, m2⟩
  · rintro it it' r e ⟨h1, h2⟩
    simp only [nonce.Samplers.draw_loop0_loop1.body, e, bind_tc_ok]
    exact ⟨_, rfl, h1, fun p hp => h2 p (by omega)⟩
end Nc

end Refine.Pingo
