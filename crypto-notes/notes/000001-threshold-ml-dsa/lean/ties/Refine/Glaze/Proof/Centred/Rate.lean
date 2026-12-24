import Refine.Glaze.Proof.Centred.Trial
/-! # Rate -/
noncomputable section
namespace Refine.Glaze.Centred
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze Classical ControlFlow Finset Steering Steer Steer.Tab
open Common (Bytes Fq q)
open Fips204 (R Rq highBits useHint)
open Mldsa (par read intProduct Gives Poly rq ri r2 Red)
open Ans (q_eq)
open Comb (vec_read format_set)

attribute [local irreducible] noise
/-- What a trial asks of its row. -/
structure RowIn (r : params.Row) : Prop where
  bits : r.cell_bits.val < 16
  signers : r.signers.val < 2 ^ 16
  devs : |r.dev1.val| < 2 ^ 20 ∧ |r.dev2.val| < 2 ^ 20 ∧ |r.dev0.val| < 2 ^ 20
/-- The table serves S under some t0. -/
def Holds (T : steer.Table) (S : Steering.Key) : Prop := ∃ t0, Serves T { S with t0 }

theorem trial_runs {T S} (h : Holds T S) (r : params.Row) (hr : RowIn r) (ef : S.P = par (setOf r.format)) (bd) (t : U16) :
    Runs (centred.trial T r bd t) (trial S r (bytes bd.val) t.val) fun x y =>
      x.1.1 = y.1 ∧ bytes x.1.2.val = y.2 ∧ Holds x.2 S := by
  obtain ⟨t', h⟩ := h
  have k8 : 6 ≤ S.P.k ∧ S.P.k ≤ 8 := h.1.k
  have big := usize_big
  unfold centred.trial trial
  simp only [format_set, lift, bind_tc_ok]
  refine Runs.step ?_; step as ⟨k, ek⟩
  rw [← ef] at ek
  refine Runs.step (spec_mono (row_name_spec r) fun a ea => ?_)
  refine Runs.step (spec_mono (draw_new_spec (named "glaze/rate" (by simp)) _ (by simp)) fun d hd => ?_)
  have ep : parts (Array.make 3#usize [bd.to_slice, a.to_slice, (core.num.U16.to_le_bytes t).to_slice]).to_slice.val =
      [bytes bd.val, rowName r, two t.val] := by simp [parts, ea, u16_to_le, two]
  rw [ep] at hd
  generalize stream cshake "glaze/rate" _ = f at hd ⊢
  simp only [Array.to_slice_mut, uncurry_apply_pair]
  refine Runs.step (spec_mono (fill_spec d _ hd) ?_)
  rintro ⟨d1, y⟩ ⟨l1, ey, g1⟩
  rw [uncurry_apply_pair]
  have l64 : (Array.repeat 64#usize 0#u8).to_slice.length = 64 := by simp
  rw [l64] at l1 ey g1
  have em : bytes ((Array.repeat 64#usize 0#u8).from_slice y).val = read f 0 64 := by rw [back_val _ _ l1, ey]
  generalize (Array.repeat 64#usize 0#u8).from_slice y = mu at em
  refine Runs.step ?_; step with rows_spec core.clone.CloneI64 (fun _ => rfl) 0#i64 k as ⟨z, lz, _⟩
  refine Runs.step (spec_mono (?_ : WP.spec _ fun s : draw.Draw × Vec (Std.Array U16 256#usize) => Gives s.1 f (64 + 512 * S.P.k) ∧
    Each (fun a x => ∀ j < 256, (x.val[j]!).val = number (read f (64 + 2 * (a * 256 + j)) 2) % 2 ^ r.cell_bits.val) S.P.k s.2.val) ?_)
  · unfold centred.trial_loop0
    refine index_loop _ (fun n (s : draw.Draw × Vec (Std.Array U16 256#usize)) => Gives s.1 f (64 + 512 * n) ∧
      Each (fun a x => ∀ j < 256, (x.val[j]!).val = number (read f (64 + 2 * (a * 256 + j)) 2) % 2 ^ r.cell_bits.val) n s.2.val)
      _ _ _ _ (by simp) ⟨g1, rfl, nofun⟩ ?_ ?_
    · rintro i it it' ⟨d, x⟩ hi e ⟨g, a⟩
      have lx := a.1
      have hb := hr.bits
      dsimp only at g a lx
      simp only [centred.trial_loop0.body, e, bind_tc_ok]
      step as ⟨p, ep⟩
      have pv : p.val = 2 ^ r.cell_bits.val := by
        rw [ep, Nat.one_shiftLeft, Nat.mod_eq_of_lt]
        simpa [U16.size, U16.numBits] using Nat.pow_lt_pow_right (by norm_num : 1 < 2) hb
      have := Nat.one_le_two_pow (n := r.cell_bits.val)
      step as ⟨m, em⟩
      step with two_bytes_spec d g m r.cell_bits.val (by omega) as ⟨b, d', b1, b2⟩
      step as ⟨x', ex⟩
      refine ⟨_, rfl, by rw [Nat.mul_succ, ← Nat.add_assoc]; exact b2, ex ▸ a.push fun j hj => ?_⟩
      rw [b1 j hj]; congr 3; omega
    · rintro it it' ⟨d, x⟩ e a
      simp only [centred.trial_loop0.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, ek ▸ a⟩
  rintro ⟨d2, x⟩ ⟨g2, hx⟩
  dsimp only at g2 hx
  rw [uncurry_apply_pair]
  have ex : cellsOf x.val = (List.range (S.P.k * 256)).map fun x => number (read f (64 + 2 * x) 2) % 2 ^ r.cell_bits.val := by
    refine List.ext_getElem (by rw [cells_length, hx.1]; simp) fun i h1 h2 => ?_
    have hi : i < S.P.k * 256 := by simpa using h2
    have := cells_get x.val (i / 256) (i % 256) (by rw [hx.1]; omega) (by omega)
    rw [hx.2 _ (by omega) _ (by omega), Nat.div_add_mod'] at this
    rw [← getElem!_pos _ i h1, this, List.getElem_map, List.getElem_range]
  refine Runs.step (spec_mono (?_ : WP.spec _ fun s : draw.Draw × Vec Ints => Gives s.1 f (64 + 1024 * S.P.k) ∧
    Upto i64 S.P.k (fun a j => (number (read f (64 + 2 * ((S.P.k + a) * 256 + j)) 2) % 8192 : ℕ) - 4095) S.P.k s.2.val) ?_)
  · unfold centred.trial_loop1
    refine index_loop _ (fun n (s : draw.Draw × Vec Ints) => Gives s.1 f (64 + 512 * S.P.k + 512 * n) ∧
      Upto i64 S.P.k (fun a j => (number (read f (64 + 2 * ((S.P.k + a) * 256 + j)) 2) % 8192 : ℕ) - 4095) n s.2.val)
      _ _ _ _ (by simp) ⟨g2, lz.trans ek, nofun⟩ ?_ ?_
    · rintro i it it' ⟨d, v⟩ hi e ⟨g, a⟩
      dsimp only at g a
      simp only [centred.trial_loop1.body, e, bind_tc_ok]
      step with two_bytes_spec d g 8191#u16 13 rfl as ⟨b, d', b1, b2⟩
      refine spec_bind (fill_row i64 _ i.val v _ (by rw [a.1, ← ek]; exact hi) ?_ ?_) fun u ⟨c1, c2, c3⟩ =>
        (spec_ok _).2 ⟨_, rfl, by rw [Nat.mul_succ, ← Nat.add_assoc]; exact b2, a.next c1 c2 c3⟩
      · intro j it it' u hu hj e
        simp only [centred.trial_loop1_loop0.body, e, bind_tc_ok, lift]
        step with Mldsa.read_spec b j hj as ⟨w, ew⟩
        step as ⟨a, back, ea, eb⟩
        step as ⟨a1, e1⟩
        refine ⟨_, _, rfl, by rw [eb, e1, ea, alloc.vec.Vec.set_val_eq], ?_⟩
        have wb : w.val < 2 ^ 16 := w.hBounds
        rw [i64, core.num.I64.wrapping_sub_val_eq, up64 _ (by omega), show 64 + 2 * ((S.P.k + i.val) * 256 + j.val) =
          64 + 512 * S.P.k + 512 * i.val + 2 * j.val by omega, show 8192 = 2 ^ 13 from rfl, ← b1 _ hj, ← ew]
        exact Int.bmod_eq_of_le (by simp; omega) (by simp; omega)
      · intro it it' u e; simp only [centred.trial_loop1_loop0.body, e, bind_tc_ok]; rfl
    · rintro it it' ⟨d, v⟩ e ⟨g, a⟩
      simp only [centred.trial_loop1.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, by rw [ek] at g; convert g using 1; omega, ek ▸ a⟩
  rintro ⟨d3, t0⟩ ⟨g3, ht⟩
  dsimp only at g3 ht
  have cl : alloc.vec.CloneVec.clone (core.clone.CloneArray 256#usize core.clone.CloneI64) t0 = ok t0 := by
    obtain ⟨w, e, h⟩ := spec_imp_exists (Slice.clone_spec (s := t0.slice) fun x _ => clone_array core.clone.CloneI64 (fun _ => rfl) x)
    simp [alloc.vec.CloneVec.clone, e, ← h]
  have et : t0.val.map ip = (List.range S.P.k).map fun a =>
      .ofFn fun j => (number (read f (64 + 2 * ((S.P.k + a) * 256 + j.val)) 2) % 8192 : ℕ) - 4095 := by
    refine List.ext_getElem (by simp [ht.1]) fun a h1 h2 => ?_
    have ha : a < S.P.k := by simpa using h2
    rw [List.getElem_map, List.getElem_map, List.getElem_range, ← getElem!_pos t0.val a (ht.1 ▸ ha)]
    exact ip_ext fun j hj => by rw [Vector.getElem_ofFn]; exact ht.2 a ha j hj
  have st : ∀ x ∈ t0.val, Small 40 (ip x) := fun x hx v hv => by
    obtain ⟨a, ha, rfl⟩ := List.getElem_of_mem hx
    obtain ⟨j, hj, rfl⟩ := Vector.getElem_of_mem hv
    rw [ip_get, ← getElem!_pos t0.val a ha, show ((t0.val[a]!).val[j]!).val = _ from ht.2 a (ht.1 ▸ ha) j hj, abs_lt]
    dsimp only
    omega
  have lt0 := ht.1
  have h1 := Serves.t0 h t0 ht.1.ge st
  simp only [uncurry_apply_pair, cl, steer.Table.set_t0, bind_tc_ok]
  rw [← et, ← ex, ← em]
  refine Runs.step (spec_mono (with_image_spec h1 mu x.deref r.signers hr.signers) ?_)
  rintro o ⟨o1, o2⟩
  rw [deref_val] at o1 o2
  have ok1 := picks_ok { S with t0 := t0.val.map ip } (by rw [show _ = par (setOf r.format) from ef]; exact tau_le _) (bytes mu.val) (cellsOf x.val) r.signers.val
  replace o1 : o.map (pickOf ·.1) = steer { S with t0 := t0.val.map ip } (bytes mu.val) (cellsOf x.val) r.signers.val := o1
  generalize steer { S with t0 := t0.val.map ip } (bytes mu.val) (cellsOf x.val) r.signers.val = sp at o1 ok1 ⊢
  replace o2 : ∀ y ∈ o, Has i64 y.2.val S.P.k (placed S (image S (cellsOf x.val) r.signers.val)).2.1 := o2
  have pr := (placed_range S (image S (cellsOf x.val) r.signers.val)).2.1
  generalize (placed S (image S (cellsOf x.val) r.signers.val)).2.1 = V at o2 pr ⊢
  clear ex et em hx ht
  subst o1
  obtain rfl | ⟨⟨pick, v⟩, rfl⟩ : o = none ∨ ∃ y, o = some y := o.eq_none_or_eq_some
  · exact Runs.ok ⟨rfl, by simp [Array.repeat_val, bytes]; rfl, _, h1⟩
  have ok2 : (pickOf pick).Ok S.P.k := (ok1 (pickOf pick) rfl).1
  clear ok1
  have p1 := ok2.1; have p2 := ok2.2.1; have p3 := ok2.2.2.1; have p4 := ok2.2.2.2.1; have p5 := ok2.2.2.2.2
  have hv : Has i64 v.val S.P.k V := o2 _ rfl
  have lw : pick.w1.val.length = S.P.k := by simpa [pickOf] using p3
  simp only [Option.map_some]
  refine Runs.bind (noise_runs d3 g3 r.dev1 hr.devs.1) ?_
  rintro ⟨y, d4⟩ ⟨Y, i⟩ - ⟨g4, hy⟩
  dsimp only at g4 hy ⊢
  refine Runs.step ?_; step with Comb.offset_spec r.format pick p1 p2 as ⟨u, lu, eu⟩
  obtain ⟨f1, f2, f3⟩ := Comb.format_sizes r.format
  refine Runs.step (spec_mono (?_ : WP.spec _ fun b : Bool =>
    b = true ↔ ∀ j < 256, |Y[j]! + (pickOf pick).shift 0 j| < S.P.gamma1 - S.P.beta) fun pass hp => ?_)
  · unfold centred.trial_loop2
    refine index_loop _ (fun n (b : Bool) => b = true ↔ ∀ j < n, |Y[j]! + (pickOf pick).shift 0 j| < S.P.gamma1 - S.P.beta)
      _ _ _ _ (by simp) (by simp) ?_ ?_
    · intro j it it' b hj e hb
      have hj : j.val < 256 := hj
      simp only [centred.trial_loop2.body, e, bind_tc_ok, params.Format.beta, format_set, fips.GAMMA1]
      step with Mldsa.read_spec y j hj as ⟨a, ea⟩
      step with vec_read u 0#usize (by rw [lu]; show 0 < _; omega) as ⟨row, er⟩
      step with Mldsa.read_spec row j hj as ⟨c, ec⟩
      have cv : c.val = (pickOf pick).shift 0 j.val := by rw [ec, er]; exact eu 0 (by omega) _ hj
      have cb : |c.val| < 2 ^ 40 := by
        rw [cv]; unfold Pick.shift
        split
        · rename_i w _ hw; rw [getElem!_pos w _ hj]; exact p5 w hw _ (Vector.getElem_mem hj)
        · rw [offset]; split_ifs <;> decide
      obtain ⟨y1, y2⟩ := hy _ hj
      rw [← ea] at y1
      rw [abs_lt] at cb y2
      step as ⟨s, es⟩
      step with abs_spec s (by omega) as ⟨m, em⟩
      step as ⟨pp, hp⟩
      have eb := hp.beta
      have eb' := up64 pp.beta (by omega)
      step as ⟨g, eg⟩
      have gv : g.val = 2 ^ 19 := by rw [eg]; simp [I64.size, I64.numBits]; decide
      step as ⟨w, ew⟩
      refine ⟨_, rfl, ?_⟩
      rw [Bool.and_eq_true, hb, decide_eq_true_eq, Nat.forall_lt_succ_right, IScalar.lt_equiv, em, es, y1, cv, ew, gv, eb', eb, ef, f1]
      push_cast; rfl
    · intro it it' b e hb
      simp only [centred.trial_loop2.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, hb⟩
  rw [List.range_eq_range' (n := S.P.k), show List.range' 0 S.P.k = List.range' (0#usize : Usize).val (k.val - (0#usize : Usize).val) by
    rw [ek]; rfl]
  let seen (E : List ℤ) (a j : ℕ) : Fq := (V a j - E[j]! + (intProduct (t0.val.map ip)[a]! (pickOf pick).c)[j]! : ℤ)
  let hint (E : List ℤ) (a j : ℕ) : Bool := highBits S.P (seen E a j) ≠ ((pickOf pick).w1[a]!)[j]!
  let R (n : ℕ) (b : Bool) (o : Usize) (es : List (List ℤ)) : Prop :=
    (b = true ↔ pass = true ∧ ∀ a < n, ∀ j < 256, useHint S.P (hint es[a]! a j) (seen es[a]! a j) = ((pickOf pick).w1[a]!)[j]!) ∧
    o.val = ∑ a ∈ range n, (List.range 256).countP (hint es[a]! a)
  refine Runs.bind (Q := fun x y => x.1 = pick ∧ R S.P.k x.2.1 x.2.2 y.1) ?_ ?_
  · unfold centred.trial_loop3
    refine Runs.index_loop _ _ (fun n (s : draw.Draw × Bool × Usize) (y : List (List ℤ) × ℕ) => Gives s.1 f y.2 ∧ y.1.length = n ∧
      s.2.2.val ≤ 256 * n ∧ R n s.2.1 s.2.2 y.1) _ _ _ _ _ (Nat.zero_le _) ⟨g4, rfl, le_rfl, by simp, rfl⟩ ?_ ?_
    · rintro a it it' ⟨d, b, o⟩ ⟨es, j⟩ - ha e ⟨g, le, ob, r1, r2⟩
      have ha : a.val < S.P.k := ek ▸ ha
      dsimp only at g le ob r1 r2 ⊢
      have la : a.val < t0.val.length := lt0 ▸ ha
      have body (dev : I64) (hd : |dev.val| < 2 ^ 20) (L : Ints → Ints → Poly → Result Poly) (hL : ∀ e ct s, L e ct s = centred.trial_loop3_loop0 ⟨0#usize, 256#usize⟩ v a e ct s) :
          Runs (do
            let (e, d1) ← centred.noise d dev
            let x ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Ints) t0 a
            let ct0 ← ring.mul_sparse pick.c x
            let seen1 ← L e ct0 (Array.repeat 256#usize 0#u32)
            let a1 ← mldsa.round.high_bits (setOf r.format) seen1
            let a2 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Poly) pick.w1 a
            let hint ← mldsa.round.differences a1 a2
            let a3 ← mldsa.round.use_hints (setOf r.format) hint seen1
            let a4 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Poly) pick.w1 a
            let c ← core.array.equality.PartialEqArray.eq core.cmp.PartialEqU32 a3 a4
            let i3 ← mldsa.round.weight hint
            let ones1 ← o + UScalar.cast .Usize i3
            ok (cont (it', d1, b && c, ones1) : ControlFlow (Span × draw.Draw × Bool × Usize) (steer.Pick × Bool × Usize)))
          ((noise dev.val f j).map fun x => (es ++ [x.1], x.2)) fun z y => ∃ s' : draw.Draw × Bool × Usize, z = cont (it', s') ∧
            Gives s'.1 f y.2 ∧ y.1.length = a.val + 1 ∧ s'.2.2.val ≤ 256 * (a.val + 1) ∧ R (a.val + 1) s'.2.1 s'.2.2 y.1 := by
        refine Runs.map (noise_runs d g dev hd) ?_
        rintro ⟨e, d1⟩ ⟨E, j'⟩ - ⟨g1, he⟩
        rw [uncurry_apply_pair]
        step as ⟨x, ex⟩
        step with mul_sparse_spec pick.c x p4 (st _ (ex ▸ List.getElem_mem _)) as ⟨ct, c1, c2⟩
        refine row_test r.format v a (V a.val) (hv.1 ▸ ha) (fun j hj => ⟨hv.2 _ ha j hj, pr _ _⟩) e ct E he c2 pick.w1 (lw ▸ ha) _
          (hL e ct) o (by omega) _ _ ?_
        have w : ri pick.w1.val[a.val]! = (pickOf pick).w1[a.val]! := by
          rw [pickOf, Rules.map_get ri (lw ▸ ha), getElem!_pos _ a.val (lw ▸ ha)]
        have p : ip ct = intProduct (t0.val.map ip)[a.val]! (pickOf pick).c := by rw [c1, Rules.map_get ip la, ex]; rfl
        rw [w, p, ← ef]
        intro _ _ c n hc hn
        replace hn : n.val = o.val + (List.range 256).countP (hint E a.val) := hn
        have old (a') (h : a' < a.val) : (es ++ [E])[a']! = es[a']! := by rw [snoc_get, if_neg (by omega)]
        have new : (es ++ [E])[a.val]! = E := by rw [snoc_get, if_pos le.symm]
        have : (List.range 256).countP (hint E a.val) ≤ 256 := List.countP_le_length.trans (by simp)
        refine (spec_ok _).2 ⟨_, rfl, g1, by simp [le], by show n.val ≤ _; omega, ?_, ?_⟩ <;> dsimp only
        · rw [Bool.and_eq_true, r1, hc, Nat.forall_lt_succ_right (n := a.val), new, and_assoc]
          exact and_congr_right fun _ => and_congr_left fun _ => forall₂_congr fun a' h => by rw [old a' h]
        · rw [sum_range_succ, new, hn, r2]
          exact congrArg₂ _ (sum_congr rfl fun a' h => by rw [old a' (mem_range.1 h)]) rfl
      simp only [centred.trial_loop3.body, e, bind_tc_ok, lift]
      rw [uncurry_apply_pair]
      dsimp only
      by_cases z : a = 0#usize
      · rw [if_pos z, if_pos (show a.val = 0 from congrArg UScalar.val z)]; exact body _ hr.devs.2.2 _ fun _ _ _ => rfl
      · rw [if_neg z, if_neg (show ¬ a.val = 0 from fun y => z (UScalar.eq_of_val_eq y))]; exact body _ hr.devs.2.1 _ fun _ _ _ => rfl
    · rintro it it' ⟨d, b, o⟩ ⟨es, j⟩ e ⟨-, -, -, g⟩
      simp only [centred.trial_loop3.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, rfl, ek ▸ g⟩
  rintro ⟨_, b, o⟩ ⟨es, j⟩ - ⟨rfl, r1, r2⟩
  dsimp only at r1 r2
  simp only [uncurry_apply_pair, params.Format.omega, format_set, bind_tc_ok]
  rw [hp] at r1
  split <;> rename_i c
  · refine Runs.some ?_
    step as ⟨pp, hp⟩
    refine ⟨decide_eq_decide.2 ?_, rfl, _, h1⟩
    rw [UScalar.le_equiv, r2, hp.omega, ← ef]
    exact ⟨fun z => ⟨(r1.1 c).1, (r1.1 c).2, z⟩, fun z => z.2.2⟩
  · refine Runs.ok ⟨Eq.symm ?_, rfl, _, h1⟩
    dsimp only
    rw [decide_eq_false_iff_not, ← and_assoc]
    exact fun z => c (r1.2 z.1)

attribute [local irreducible] trial
theorem skip (S : Steering.Key) (r : params.Row) (bd) (n : ℤ) (picks : Bytes) (l : List ℕ) (h : ∀ t ∈ l, n + (4096 - t : ℕ) < r.bar.val) : l.foldlM (fun (n, picks) t =>
    if n + (4096 - t : ℕ) < r.bar.val then some (n, picks)
    else (trial S r bd t).map fun y => (n + y.1.toInt, picks ++ y.2.take (S.P.lambda / 4))) (n, picks) = some (n, picks) := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.foldlM_cons]; dsimp only; rw [if_pos (h a (by simp))]; exact ih fun t ht => h t (by simp [ht])
theorem rate_runs (hw : Words64) {T S} (h : Holds T S) (r : params.Row) (hr : RowIn r) (ef : S.P = par (setOf r.format)) (bd) :
    Runs (centred.rate T r bd) (rate S r (bytes bd.val)) fun x y => (x.1.map fun v => (v.1.val, bytes v.2.val)) = y ∧ Holds x.2 S := by
  have big := hw.max
  have c : centred.TRIALS.val = 4096 := by simp [centred.TRIALS]
  unfold centred.rate rate trials
  simp only [format_set, bind_tc_ok, lift]
  refine Runs.step ?_; step as ⟨p, hp⟩
  have ph : p.hash.val = S.P.lambda / 4 ∧ p.hash.val ≤ 64 := by rw [hp.hash, ef]; exact ⟨rfl, by cases r.format <;> decide⟩
  refine Runs.step ?_; step as ⟨m, _⟩
  have key (n : ℕ) : ∀ (T : steer.Table) (k : I64) (v : Vec U8) (t : Usize), t.val + n = 4096 → Holds T S → 0 ≤ k.val → k.val ≤ t.val →
      v.val.length ≤ 64 * t.val → Runs (centred.rate_loop T r.format r.t r.n r.signers r.widths r.dev1 r.dev2 r.b r.level r.chain
        r.cell_bits r.per_block r.number r.dev0 r.bar bd p.hash k v t) ((List.range' t.val n).foldlM (fun (n, picks) t =>
          if n + (4096 - t : ℕ) < r.bar.val then some (n, picks) else (trial S r (bytes bd.val) t).map fun y =>
            (n + y.1.toInt, picks ++ y.2.take (S.P.lambda / 4))) (k.val, bytes v.val))
        fun x y => Holds x.1 S ∧ (x.2.1.val, bytes x.2.2.val) = y ∧ x.2.2.val.length ≤ 64 * 4096 := by
    induction n with
    | zero =>
      intro T k v t e h _ _ lv
      unfold centred.rate_loop
      rw [loop_turn]
      simp only [centred.rate_loop.body, if_neg (show ¬ t < centred.TRIALS by rw [UScalar.lt_equiv]; omega), bind_tc_ok]
      exact Runs.ok ⟨h, rfl, by dsimp only; omega⟩
    | succ n ih =>
      intro T k v t e h k0 k1 lv
      unfold centred.rate_loop at ih ⊢
      rw [loop_turn]
      simp only [centred.rate_loop.body, if_pos (show t < centred.TRIALS by rw [UScalar.lt_equiv]; omega), lift, bind_tc_ok, bind_assoc]
      refine Runs.step ?_; step as ⟨a, ea⟩
      have av := up64 a (by omega)
      refine Runs.step ?_; step as ⟨s, es⟩
      have sv : s.val = k.val + (4096 - t.val : ℕ) := by omega
      split <;> rename_i d
      swap
      · have d : s.val < r.bar.val := not_le.1 d
        rw [skip _ _ _ _ _ _ fun u hu => by have := (List.mem_range'_1.1 hu).1; omega, bind_tc_ok]
        exact Runs.ok ⟨h, rfl, by dsimp only; omega⟩
      have d : r.bar.val ≤ s.val := d
      rw [List.range'_succ, List.foldlM_cons]
      dsimp only
      rw [if_neg (by omega), ← Option.map_eq_map, bind_map_left, bind_assoc,
        show t.val = (UScalar.cast .U16 t).val by rw [UScalar.cast_val_eq]; simp only [UScalarTy.numBits]; omega]
      refine Runs.bind (trial_runs h r hr ef bd _) ?_
      rintro ⟨⟨pass, pk⟩, T'⟩ ⟨_, _⟩ - ⟨rfl, rfl, h'⟩
      have cv : (UScalar.cast .U16 t).val = t.val := by rw [UScalar.cast_val_eq]; simp only [UScalarTy.numBits]; omega
      have bv := IScalar.cast_fromBool_val_eq .I64 pass
      have bb : 0 ≤ pass.toInt ∧ pass.toInt ≤ 1 := by cases pass <;> decide
      simp only [uncurry_apply_pair, bind_assoc, cv]
      refine Runs.step ?_; step as ⟨k', ek⟩
      refine Runs.step ?_; step as ⟨x, ex, lx⟩
      refine Runs.step ?_; step as ⟨v', ev⟩
      refine Runs.step ?_; step as ⟨t', et⟩
      have := ih T' k' v' t' (by omega) h' (by omega) (by omega) (by rw [ev]; simp only [List.length_append, Slice.length] at *; omega)
      rw [et, ek, bv, ev, bytes_append, ex] at this
      simpa [centred.rate_loop.body, lift, ← ph.1, bytes_take, List.slice] using this
  rw [List.range_eq_range']
  refine Runs.map (key 4096 T 0#i64 _ 0#usize rfl h le_rfl le_rfl le_rfl) ?_
  rintro ⟨T', k, v⟩ _ - ⟨h', rfl, lv⟩
  simp only [uncurry_apply_pair]
  split <;> rename_i d
  · exact (spec_ok _).2 ⟨(if_pos d).symm, h'⟩
  refine spec_bind (labelled_fed (named "glaze/rate-picks" (by simp)) _ (by simp at lv ⊢; omega)) fun x hx => ?_
  step with fed_digest hx as ⟨a, ea⟩
  refine ⟨?_, h'⟩
  rw [if_neg (show ¬ k.val < r.bar.val from d), Option.map_some, ea]; simp [parts]

theorem counts : Counts := by
  intro S r bd y hy
  have key (m : ℕ) (hm : m ≤ 4096) : ∃ n picks, (List.range m).foldlM (fun (n, picks) t =>
      if n + (4096 - t : ℕ) < r.bar.val then some (n, picks) else (trial S r bd t).map fun y =>
        (n + y.1.toInt, picks ++ y.2.take (S.P.lambda / 4))) ((0 : ℤ), ([] : Bytes)) = some (n, picks) ∧
      ((n = (List.range m).countP (y · |>.1) ∧ picks = (List.range m).flatMap fun t => (y t).2.take (S.P.lambda / 4)) ∨
        n + (4096 - m : ℕ) < r.bar.val ∧ (List.range m).countP (y · |>.1) + ((4096 - m : ℕ) : ℤ) < r.bar.val) := by
    induction m with
    | zero => exact ⟨0, [], rfl, .inl ⟨rfl, rfl⟩⟩
    | succ m ih =>
      obtain ⟨n, picks, e, g⟩ := ih (by omega)
      have cnt : ((List.range (m + 1)).countP (y · |>.1) : ℤ) = (List.range m).countP (y · |>.1) + (y m).1.toInt := by
        rw [List.range_succ, List.countP_append, List.countP_singleton]; cases (y m).1 <;> simp
      have bb : (y m).1.toInt ≤ 1 := by cases (y m).1 <;> decide
      rw [cnt, List.range_succ, List.foldlM_append, e, List.flatMap_append]
      simp only [Option.bind_eq_bind, Option.bind_some, List.foldlM_cons, List.foldlM_nil, hy m hm]
      split
      · exact ⟨n, picks, rfl, .inr (by omega)⟩
      · obtain ⟨rfl, rfl⟩ := g.resolve_right (by omega)
        exact ⟨_, _, rfl, .inl ⟨rfl, by simp⟩⟩
  have := key 4096 le_rfl
  rw [rate, trials]
  generalize List.range 4096 = l at this ⊢
  obtain ⟨n, picks, e, g⟩ := this
  rw [e, Option.map_some]
  dsimp only
  rcases g with ⟨rfl, rfl⟩ | g
  · rfl
  · rw [if_pos (by omega), if_pos (by omega)]

end Refine.Glaze.Centred
