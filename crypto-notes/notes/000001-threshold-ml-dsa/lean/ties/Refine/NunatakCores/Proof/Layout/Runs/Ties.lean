import Refine.NunatakCores.Proof.Layout.Runs.Masks
import Refine.NunatakCores.Proof.Layout.Runs.Attempts
import Refine.SeedEngine.Proof.Fq.Residues
/-! # The ties of step 4 -/
noncomputable section
namespace Refine.NunatakCores.Proof.Lay
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust nunatak_cores Refine.SeedEngine Classical
open seed_engine.program (Plan Program Wire Public Place Family Form Factors Kind)
open Refine.SeedEngine.Batch (Ring listed)
open Refine.SeedEngine.Batch.Build (word word_val set_val word_eq set_eq word_of_val)
open nunatak_cores.profile (Profile Roles)
open nunatak_cores.layout (Origin Fresh Piece Masks Ties Slot Layout)
open Build
variable {p : Profile} {r : Roles} {o : items.Order} {s : ℕ} {c c' : circuit.Builder}

theorem weights_back (v : alloc.vec.Vec (Wire × U32)) {l : List (Wire × ℕ)} (h : weights v.val = l) :
    (Batch.Build.vec (l.map fun x => (x.1, word32 x.2))).slice = v.deref := by
  refine slice_eq' ?_
  rw [← h, weights, List.map_map]
  exact (List.map_congr_left fun x _ => by simp [set_of_val]).trans (List.map_id _) |>.symm
theorem sixteenth : seed_engine.fq.inverse 16#u32 = ok 7856641#u32 := by
  obtain ⟨y, e, h1, h2⟩ := spec_imp_exists (SeedEngine.Proof.inverseQ_spec 16#u32 (by decide))
  rw [e]; congr 1
  apply UScalar.eq_of_val_eq
  have a : Ring.inverse (res 16#u32) = ((7856641 : ℕ) : Fq) := by
    rw [Ring.inverse_eq_inv']
    exact (eq_inv_of_mul_eq_one_left (by decide +kernel)).symm
  have := congrArg ZMod.val (h2.trans a)
  rwa [res, ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt h1] at this
theorem pow_val {e : ℕ} (h : e < 32) : (word32 (2 ^ e)).val = 2 ^ e := set_val (Nat.pow_lt_pow_right (by norm_num) h)

theorem first_runs (hp : Row p) (ho : Short p o) {«from» : Slice (alloc.vec.Vec Origin)} (hf : lists «from».val = origins o) {l : Slot}
    (hl : Shape p o s l) {j : Usize} (hj : j.val < 32) {out}
    (e : (List.range 3).mapM (fun e => (do pure (← ofAttempts o l 0 (3 * j.val + e), 2 ^ e) : Build _)) c = ok (out, c')) :
    layout.ties_loop0_loop0 ⟨0#usize, 3#usize⟩ c «from» l.runs l.counts l.nonces l.blocks l.carried l.dithers l.masks l.ties l.j l.w j
      (alloc.vec.Vec.new _) ⦃ d v => d = c' ∧ weights v.val = out ⦄ := by
  unfold layout.ties_loop0_loop0
  refine sim_mapM stepsSize _ _ _ _ _ e (fun pre c s => ∃ v, s = (c, v) ∧ weights v.val = pre) (by simp) ⟨_, rfl, rfl⟩ ?_ ?_
  · rintro i it it' _ _ hk c y d hi n ⟨v, rfl, rfl⟩ e
    obtain ⟨w, d1, e1, e2⟩ := run_bind_ok e
    obtain ⟨rfl, rfl⟩ := pure_ok e2
    simp only [weights, List.length_map, List.length_range] at hk
    have hi' : i.val = v.val.length := by simpa [weights] using hi
    simp only [List.getElem_range, weights, List.length_map, ← hi'] at e1 ⊢
    simp only [layout.ties_loop0_loop0.body, n, bind_tc_ok, Std.uncurry_apply_pair, shl_one (show i.val < 32 by omega)]
    step as ⟨a, ha⟩
    step as ⟨b, hb⟩
    rw [← ha, ← hb] at e1
    step with of_attempts_runs hp ho hf (side := 0#usize) hl.counts ⟨placesIn_le hp .., placesIn_le hp ..⟩ (by simp) e1 as ⟨w', d', hw, hd⟩
    step as ⟨v', hv⟩
    simp [hv, hw, hd, pow_val (show i.val < 32 by omega)]
  · rintro it it' _ n ⟨v, rfl, rfl⟩
    simp [layout.ties_loop0_loop0.body, n]

theorem second_runs {v : alloc.vec.Vec Wire} {j : Usize} (hj : j.val < 32) {out}
    (e : (List.range 4).mapM (fun e => (do pure (← item v.val (4 * j.val + e), 2 ^ e) : Build _)) c = ok (out, c')) :
    layout.ties_loop0_loop1 ⟨0#usize, 4#usize⟩ v j (alloc.vec.Vec.new _) ⦃ u => c' = c ∧ weights u.val = out ⦄ := by
  unfold layout.ties_loop0_loop1
  refine sim_mapM stepsSize _ _ _ _ _ e (fun pre d s => d = c ∧ weights s.val = pre) (by simp) ⟨rfl, rfl⟩ ?_ ?_
  · rintro i it it' u _ hk _ y d hi n ⟨rfl, rfl⟩ e
    obtain ⟨w, d1, e1, e2⟩ := run_bind_ok e
    obtain ⟨rfl, rfl⟩ := pure_ok e2
    obtain ⟨e3, rfl⟩ := item_ok e1
    simp only [weights, List.length_map, List.length_range] at hk
    have hi' : i.val = u.val.length := by simpa [weights] using hi
    simp only [List.getElem_range, weights, List.length_map, ← hi'] at e3 ⊢
    simp only [layout.ties_loop0_loop1.body, n, bind_tc_ok, Std.uncurry_apply_pair, shl_one (show i.val < 32 by omega)]
    step as ⟨a, ha⟩
    step as ⟨b, hb⟩
    rw [← ha, ← hb] at e3
    simp only [vec_at e3, bind_tc_ok]
    step as ⟨v', hv⟩
    simp [hv, pow_val (show i.val < 32 by omega)]
  · rintro it it' _ n ⟨rfl, rfl⟩
    simp [layout.ties_loop0_loop1.body, n]

theorem scaled_loop (a : U32) (ha : a.val ≤ 16) {m v : alloc.vec.Vec (Wire × U32)} (hm : m.val.length ≤ 11 ∧ ∀ y ∈ weights m.val, y.2 < 2 ^ 12)
    (hv : v.val.length ≤ 4) (body) (hs : ∀ it it' i u, nextOf it = ok (some i, it') → body (it, u) = do
      let (w, _) ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice _) m i
      let (_, x) ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice _) m i
      let y ← a * x
      let u1 ← alloc.vec.Vec.push u (w, y)
      ok (cont (it', u1))) (hd : ∀ it it' u, nextOf it = ok (none, it') → body (it, u) = ok (done u)) :
    loop body (⟨0#usize, m.len⟩, v) ⦃ (u : alloc.vec.Vec (Wire × U32)) => weights u.val = weights v.val ++ (weights m.val).map fun y => (y.1, a.val * y.2) ⦄ := by
  refine index_loop _ (fun k (u : alloc.vec.Vec (Wire × U32)) => weights u.val = weights v.val ++
    ((weights m.val).map fun y => (y.1, a.val * y.2)).take k) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro i it it' u hi n hu
    have hi' : i.val < m.val.length := by scalar_tac
    have hl : u.val.length = v.val.length + i.val := by simpa [weights] using (congrArg List.length hu).trans (by simp [weights]; omega)
    have h1 := hm.2 _ (List.mem_map_of_mem (List.getElem_mem hi'))
    have := Nat.mul_le_mul ha h1.le
    rw [hs _ _ _ _ n, List.take_succ_eq_append_getElem (by simpa [weights] using hi'), ← List.append_assoc, ← hu]
    have e : m.val[i.val]? = some (m.val[i.val].1, m.val[i.val].2) := List.getElem?_eq_getElem hi'
    simp only [vec_at e, bind_tc_ok, Std.uncurry_apply_pair]
    step as ⟨y, hy⟩
    step as ⟨u', hu'⟩
    simp [weights, hu', hy]
  · intro it it' u n hu
    rw [hd _ _ _ n]
    exact .ret ⟨_, rfl, by rw [hu, List.take_of_length_le (by simp [weights])]⟩

theorem ties_runs (hp : Row p) (ho : Short p o) {«from» : Slice (alloc.vec.Vec Origin)}
    (hf : lists «from».val = origins o) {l : Slot} (hl : Shape p o s l) {m t} (hm : l.masks = some m) {round : Usize}
    (hround : round.val = sumRound p) (e : ties p o r s l m c = ok (t, c')) :
    layout.ties c r «from» l m round ⦃ y d => y = t ∧ d = c' ⦄ := by
  obtain ⟨w, c0, e0, e1⟩ := run_bind_ok e
  obtain ⟨h0, rfl⟩ := item_ok e0
  obtain ⟨k, c1, f1, e2⟩ := run_bind_ok e1
  obtain ⟨lanes, g1, rfl, rfl⟩ := look_ok f1
  obtain ⟨side, c2, f2, e3⟩ := run_bind_ok e2
  obtain ⟨q2, g2, rfl⟩ := call_ok f2
  obtain ⟨tie, c3, f3, e4⟩ := run_bind_ok e3
  obtain ⟨q3, g3, rfl⟩ := call_ok f3
  obtain ⟨factors, c4, f4, e5⟩ := run_bind_ok e4
  obtain ⟨q4, g4, rfl⟩ := call_ok f4
  obtain ⟨u, c5, f5, e6⟩ := run_bind_ok e5
  obtain ⟨rfl, rfl⟩ := pure_ok e6
  obtain ⟨out, f6⟩ := forM_mapM f5
  clear e e1 e2 e3 e4 e5 e6 f5 f4 f3 f2 f1 e0
  dsimp only at g2 g3 g4 f6
  rw [word_of_val, ← hround, word_of_val, show word32 0 = 0#u32 from set_of_val 0#u32] at g2
  obtain ⟨a, b, hab, ha, -⟩ := nats_two hl.counts
  have hlen : «from».val.length = attempts o := by rw [← (origins_small hp ho).1, ← hf]; simp [lists]
  have := Nat.mul_le_mul ho.1 (placesIn_le hp 0 s)
  have sized := (hl.masks.2 m hm).2
  unfold layout.ties
  step as ⟨signers, hs⟩
  simp only [vec_at (i := 0#usize) h0, bind_tc_ok, g1, g2, g3, Std.uncurry_apply_pair, two_at hab]
  have hov : «from».len.val * a.val ≤ Usize.max := by simp only [Slice.len_val, Slice.length, hlen, ha]; scalar_tac
  step as ⟨i2, h2⟩
  obtain rfl : i2 = word (NunatakCores.lanes p o 0 s) := word_eq (by rw [h2]; simp [hlen, ha, NunatakCores.lanes])
  simp only [g4, bind_tc_ok, Std.uncurry_apply_pair]
  have hsl : signers.val.length = (listed r.signers.val).length := by rw [← hs]; simp [nats]
  have l0 : layout.ties_loop0 ⟨0#usize, signers.len⟩ q4 c1.wide «from» l.runs l.counts l.nonces l.blocks l.carried l.dithers l.masks l.ties
      l.j l.w m signers tie factors ⦃ x y => c5 = ⟨x, y⟩ ⦄ := by
    unfold layout.ties_loop0
    refine sim_mapM stepsSize _ _ _ _ _ f6 (fun _ c s => s = (c.program, c.wide)) (by simp [hsl]) rfl ?_ ?_
    · rintro i it it' _ pre hk c y d hi n rfl e
      have hi' : i.val = pre.length := by simpa using hi
      have hk' : pre.length < (listed r.signers.val).length := by simpa using hk
      have h32 : i.val < 32 := by have := (List.length_filter_le (r.signers.val).testBit (List.range 32)); simp [listed] at hk' this; omega
      obtain ⟨j, hj, hj'⟩ := nats_at hs hk'
      rw [List.getElem_zipIdx, Nat.zero_add, ← hj', ← hi'] at e
      dsimp only at e
      rw [← hi'] at hj
      obtain ⟨u1, d1, f1, e1⟩ := run_bind_ok e
      obtain ⟨u2, d2, f2, e2⟩ := run_bind_ok e1
      obtain ⟨x, d3, f3, e3⟩ := run_bind_ok e2
      obtain ⟨_, d4, f4, f5⟩ := run_bind_ok e3
      obtain ⟨g5, rfl⟩ := item_ok f3
      obtain ⟨q5, g6, rfl⟩ := act_ok f4
      obtain ⟨q6, g7, rfl⟩ := act_ok f5
      obtain ⟨z1, z2⟩ := sized x (List.mem_of_getElem? g5)
      have a1 : u1.length = 3 := by simpa using mapM_length f1
      have a2 : u2.length = 4 := by simpa using mapM_length f2
      simp only [layout.ties_loop0.body, n, bind_tc_ok, Std.uncurry_apply_pair, vec_at hj, vec_at (show m.pieces.val[i.val]? = some (x.1, x.2) from g5),
        sixteenth]
      step with first_runs hp ho hf hl h32 f1 as ⟨d', v1, k1, k2⟩
      step with second_runs h32 f2 as ⟨v2, k3, k4⟩
      step with weighed_runs z1 as ⟨m1, k5⟩
      step with weighed_runs z2 as ⟨m2, k6⟩
      subst k1 k3
      have b1 := weighed_small z1
      have b2 := weighed_small z2
      rw [← k5] at b1
      rw [← k6] at b2
      have s1 : layout.ties_loop0_loop2 ⟨0#usize, m1.len⟩ v1 m1 ⦃ u => weights u.val = u1 ++ weighed x.1 8 ⦄ := by
        rw [weighed_scale, ← k5, ← k2]
        exact scaled_loop 8#u32 (by simp) ⟨by simpa [weights] using b1.1, b1.2⟩ (by rw [← k2] at a1; simp [weights] at a1; omega) _
          (fun it it' i u n => by simp only [layout.ties_loop0_loop2.body, n, bind_tc_ok, Std.uncurry_apply_pair])
          fun it it' u n => by simp only [layout.ties_loop0_loop2.body, n, bind_tc_ok, Std.uncurry_apply_pair]
      have s2 : layout.ties_loop0_loop3 ⟨0#usize, m2.len⟩ v2 m2 ⦃ u => weights u.val = u2 ++ weighed x.2 16 ⦄ := by
        rw [weighed_scale, ← k6, ← k4]
        exact scaled_loop 16#u32 (by simp) ⟨by simpa [weights] using b2.1, b2.2⟩ (by rw [← k4] at a2; simp [weights] at a2; omega) _
          (fun it it' i u n => by simp only [layout.ties_loop0_loop3.body, n, bind_tc_ok, Std.uncurry_apply_pair])
          fun it it' u n => by simp only [layout.ties_loop0_loop3.body, n, bind_tc_ok, Std.uncurry_apply_pair]
      step with s1 as ⟨w1, k7⟩
      step with s2 as ⟨w2, k8⟩
      dsimp only at g6 g7
      rw [word_of_val, weights_back w1 k7] at g6
      rw [word_of_val, weights_back w2 k8] at g7
      simp [g6, g7]
    · rintro it it' _ n rfl
      simp [layout.ties_loop0.body, n]
  step with l0 as ⟨x, y, h⟩
  exact h.symm

end Refine.NunatakCores.Proof.Lay
