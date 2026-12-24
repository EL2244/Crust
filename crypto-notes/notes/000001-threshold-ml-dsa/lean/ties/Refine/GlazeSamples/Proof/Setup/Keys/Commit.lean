import Refine.GlazeSamples.Proof.Setup.Keys.Grown
import Refine.GlazeSamples.Proof.Setup.Keys.Put
import Refine.GlazeSamples.Proof.Setup.Keys.Values
/-! # Step 6 at a prover -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Refine.GlazeSamples.Keys.Own
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust glaze_lasting_samples Classical Finset
open Common (Bytes)
open Glaze (Runs strs text)
open GlazeJoined (cut)
open GlazeLasting (IsPrefix)
open GlazeLasting.Setup (Ask)
open GlazeLasting.Setup.Turns (back_val clone32 copied copy_ok filled slice_range vec_mut zd zm zn)
open GlazeLasting.Trees (Grown IsNames title)
open MoulinUnaided.Ring (big big_sub wrap_eq)
open moulin_mpc.ring.int192 (I192)
open _root_.Refine.GlazeSamples.Tags (All Holds all_replicate columns_eq room sec_deref sec_mut sec_new)
open _root_.Refine.GlazeSamples.Leaves.Own (add32 mul32 sub32)
open _root_.Refine.GlazeSamples.Tie (Residues)
open GlazeLasting (Alike DrawsIs IsZ need)
open GlazeLasting.Draws (stream)
open _root_.Refine.MoulinUnaided (secret_extend)

theorem held_append {α β : Type} {R : α → β → Prop} {l s : List α} {n m : ℕ} {f g : ℕ → β} (h : Holds R l n f) (hs : Holds R s m g) (e : ∀ i < m, g i = f (n + i)) :
    Holds R (l ++ s) (n + m) f := by
  refine ⟨by rw [List.length_append, h.1, hs.1], fun i hi => ?_⟩
  rw [List.getElem_append]; split
  · exact h.2 i _
  · have := hs.2 (i - l.length) (by simp at hi; omega)
    rwa [e _ (by rw [List.length_append, hs.1] at hi; omega), show n + (i - l.length) = i by have := h.1; omega] at this
theorem packs_length (g : ℕ → ℤ) : (packWide (listOf 4 g)).length = 88 := by rw [Tie.Weighing.wide_length]; rfl
variable [Ext] [T : GlazeLasting.Trees.Laws] {G : Grown} [R : GlazeLasting.Trees.Grows G] [F : Transfers.Laws G] [W : Wide.Laws] [L : Leaves.Laws]

/-- The messages of both lists of trees. -/
theorem trees_loop (sid) (st : Slice U8) (out : alloc.vec.Vec U8) (j h : Usize) (d : Std.Array Usize 2#usize)
    (hd : ∀ t : Usize, t.val < 2 → Array.index_usize d t ⦃ b => b.val = depth t.val ⦄) (roots : zeroize.Zeroizing (alloc.vec.Vec (Std.Array U8 32#usize)))
    (lr : roots.val.val.length = 40) (ls : st.val.length = 64 * 220) (lo : out.val.length < 2 ^ 20) :
    setup.keys.Own.commit_loop0 ⟨0#usize, 2#usize⟩ sid st out j h d 0#usize roots ⦃ r =>
      let grown t := G.grow (names (bytes sid.val) j.val h.val t) (depth t) (((strs roots.val.val).drop (20 * t)).take 20)
        ((cut 64 (20 * depth t) ((bytes st.val).drop (64 * 120 * t))).map (cut 32 2))
      bytes r.val = bytes out.val ++ (grown 0 ++ grown 1) ∧ r.val.length = out.val.length + 19200 ⦄ := by
  have := room
  have ls' : st.length = 64 * 220 := ls
  generalize hg : (fun t => G.grow (names (bytes sid.val) j.val h.val t) (depth t) (((strs roots.val.val).drop (20 * t)).take 20)
    ((cut 64 (20 * depth t) ((bytes st.val).drop (64 * 120 * t))).map (cut 32 2))) = g
  unfold setup.keys.Own.commit_loop0
  refine index_loop _ (fun k (x : alloc.vec.Vec U8 × Usize) => bytes x.1.val = bytes out.val ++ (List.range k).flatMap g ∧
    x.1.val.length + 1280 * (k / 2) = out.val.length + 10240 * k ∧ (k < 2 → x.2.val = 120 * k)) _ _ _ _ (by simp) ⟨(List.append_nil _).symm, by simp, fun _ => rfl⟩ ?_ ?_
  · rintro t it it' ⟨o, n⟩ ht e ⟨q1, q2, q3⟩
    have ht : t.val < 2 := ht
    have q3 := q3 ht
    have dl : depth t.val = 6 - t.val := by unfold depth; split <;> omega
    dsimp only at q1 q2 q3
    obtain ⟨b, eb, hb⟩ := spec_imp_exists (hd t ht)
    simp only [setup.keys.Own.commit_loop0.body, e, bind_tc_ok, uncurry_apply_pair, zd, columns_eq, eb]
    step as ⟨i, hi⟩; step as ⟨s, s1, s2⟩; step as ⟨m, hm⟩
    refine spec_bind (F.twins s m (by omega)) fun both hboth => ?_
    have lb : both.val.val.length = m.val := by simpa [cut] using congrArg List.length hboth
    step as ⟨n', hn'⟩
    refine spec_bind (uses_spec t ht) fun u hu => spec_bind (T.names sid j h u) fun nm hnm => ?_
    step as ⟨i6, h6⟩; step as ⟨i7, h7⟩; step as ⟨i8, h8⟩
    step with alloc.vec.Vec.index_Range_spec roots.val ⟨i6, i8⟩ (by scalar_tac) (by show i8.val ≤ roots.val.val.length; omega) as ⟨r, r1, r2⟩
    have r2 : r.val.length = 20 := by have : r.val.length = i8.val - i6.val := r2; omega
    refine spec_bind (R.grow nm _ b r _ hnm (by omega) (by omega) (by simp [Slice.length, r2]) (by simp only [Slice.length, deref_val]; rw [r2]; omega)) fun z ⟨z1, z2⟩ => ?_
    rw [Slice.length, r2] at z2
    have : o.val.length + z.val.deref.val.length ≤ Usize.max := by rw [deref_val]; omega
    step as ⟨o', ho⟩
    refine ⟨_, rfl, ?_, ?_, fun c => ?_⟩
    · rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, ← List.append_assoc, ← q1, ho, bytes_append, deref_val, z1, deref_val, hboth, hu, hb, ← hg, s1, bytes_drop,
        show i.val = 64 * 120 * t.val by omega, show m.val = 20 * depth t.val by omega, r1]
      refine congrArg (fun r => _ ++ G.grow _ _ r _) ?_
      rw [List.slice, show i8.val - i6.val = 20 by omega, show i6.val = 20 * t.val by omega, strs, strs, List.map_take, List.map_drop]
    · simp only [ho, List.length_append, deref_val]; omega
    · have : n'.val = n.val + both.val.val.length := hn'
      dsimp only; omega
  · rintro it it' ⟨o, n⟩ e ⟨q1, q2, -⟩
    simp only [setup.keys.Own.commit_loop0.body, e, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, by rw [q1, ← hg, show (2#usize).val = 2 from rfl, List.range_succ, List.range_one]; simp only [List.flatMap_append, List.flatMap_singleton], by have : (2#usize).val = 2 := rfl; dsimp only at q2; omega⟩
omit T R F L in
/-- Differences, tags and the test on the differences, tree by tree. -/
theorem columns_loop {o x} (ho : OwnIs o x) (fm t p sid) (out : alloc.vec.Vec U8) (j h : Usize) (roots : zeroize.Zeroizing (alloc.vec.Vec (Std.Array U8 32#usize)))
    (lr : roots.val.val.length = 40) (lo : out.val.length < 2 ^ 21) (f : ℕ → ℕ → Glaze.Flow)
    (hg : ∀ (y : Usize) (hy : y.val < 40), setup.keys.grown ⟨fm, t, p⟩ sid (Array.make 2#usize [j, h]) y roots.val.val[y.val] ⦃ r => ∃ a b, r.val = [a, b] ∧
      Summed a (vector y.val (f y.val) 1) (residue y.val (f y.val) 1) ∧ Summed b (vector y.val (f y.val) (· + least (y.val / 20))) (residue y.val (f y.val) (· + least (y.val / 20))) ⦄)
    (n : Usize) (hn : n.val = 40) (tr : alloc.vec.Vec I32) (ms : alloc.vec.Vec I192) (e1 : tr.val = []) (e2 : ms.val = []) :
    setup.keys.Own.commit_loop1 ⟨0#usize, n⟩ o fm t p sid out j h roots tr ms 0#u32 ⦃ r => let moved τ i := x.secret i - vector τ (f τ) 1 i
      r.1 = o ∧ r.2.1.val.length = out.val.length + 17560 * 40 ∧ ((∀ τ < 40, Fit 14 9984 (moved τ)) → bytes r.2.1.val = bytes out.val ++
        (List.range 40).flatMap fun τ => put (moved τ) ++ packWide (listOf 4 fun m => (x.masks m - residue τ (f τ) 1 m) % Q2)) ∧
      Holds (·.val = ·) (show alloc.vec.Vec I32 from r.2.2.1).val (9984 * 40) (fun i => vector (i / 9984) (f (i / 9984)) (· + least (i / 9984 / 20)) (i % 9984)) ∧
      Tags.Bigs (show alloc.vec.Vec I192 from r.2.2.2.1).val (4 * 40) (fun i => residue (i / 4) (f (i / 4)) (· + least (i / 4 / 20)) (i % 4)) ∧
      (r.2.2.2.2.val = 0 ↔ ∀ τ < 40, Fit 14 9984 (moved τ)) ⦄ := by
  have := room
  have db : params.DIFFERENCE_BITS.val = 14 := by simp [params.DIFFERENCE_BITS]
  unfold setup.keys.Own.commit_loop1
  refine index_loop _ (fun k (r : alloc.vec.Vec U8 × alloc.vec.Vec I32 × alloc.vec.Vec I192 × U32) => let moved τ i := x.secret i - vector τ (f τ) 1 i
      r.1.val.length = out.val.length + 17560 * k ∧ ((∀ τ < k, Fit 14 9984 (moved τ)) → bytes r.1.val = bytes out.val ++
        (List.range k).flatMap fun τ => put (moved τ) ++ packWide (listOf 4 fun m => (x.masks m - residue τ (f τ) 1 m) % Q2)) ∧
      Holds (·.val = ·) r.2.1.val (9984 * k) (fun i => vector (i / 9984) (f (i / 9984)) (· + least (i / 9984 / 20)) (i % 9984)) ∧
      Tags.Bigs r.2.2.1.val (4 * k) (fun i => residue (i / 4) (f (i / 4)) (· + least (i / 4 / 20)) (i % 4)) ∧
      (r.2.2.2.val = 0 ↔ ∀ τ < k, Fit 14 9984 (moved τ))) _ _ _ _ (by simp)
    ⟨rfl, fun _ => (List.append_nil _).symm, ⟨by simp [e1], by simp [e1]⟩, ⟨by simp [e2], by simp [e2]⟩, by simp⟩ ?_ ?_
  · rintro y it it' ⟨u, tr, ms, ov⟩ hy e ⟨q1, q2, q3, q4, q5⟩
    dsimp only at q1 q2 q3 q4 q5
    have l3 := q3.1; have l4 := q4.1
    simp only [setup.keys.Own.commit_loop1.body, e, bind_tc_ok, uncurry_apply_pair, zd, sec_deref, lift]
    step as ⟨root, hroot⟩
    refine spec_bind (hroot ▸ hg y (by omega)) ?_
    rintro sums ⟨a, b, es, ha, hb⟩
    have at0 : Array.index_usize sums 0#usize = ok a := by simp [Array.index_usize, es]
    have at1 : Array.index_usize sums 1#usize = ok b := by simp [Array.index_usize, es]
    have near (i) (hi : i < 9984) : |x.secret i - vector y.val (f y.val) 1 i| ≤ 2 ^ 30 := by
      have := abs_le.1 (vector_le y.val (f y.val) i (w := 1) (B := 1) fun _ _ => by simp); have := ho.1.2 i hi
      rw [abs_le]; omega
    simp only [at0, at1, bind_tc_ok]
    refine spec_bind (differences_spec _ _ (by rw [deref_val]; exact ho.1.1.1) (by rw [deref_val]; exact ha.1) fun i hi => (near i hi).trans_lt (by norm_num)) fun mv hm =>
      spec_bind (passing_spec _ _ (by omega) (by rw [deref_val]; exact hm) near) fun z hz =>
      spec_bind (put_spec _ u (by rw [deref_val]; exact hm) near (by omega)) fun u1 ⟨p1, p2⟩ =>
      spec_bind (less_spec _ _ (by rw [deref_val]; exact ho.2.1) (by rw [deref_val]; exact ⟨ha.2, fun _ _ => residue_lt ..⟩)) fun ls hl => ?_
    refine spec_bind (W.pack _ u1 (by rw [deref_val]; exact listed hl) (fun v m => ?_) (by rw [Slice.length, deref_val, hl.1]; simp only [alloc.vec.Vec.length]; omega))
      fun u2 w2 => spec_bind (secret_extend _ (fun _ => rfl) tr _ (by rw [deref_val, hb.1.1]; omega)) fun tr' et =>
      spec_bind (secret_extend _ (fun _ => rfl) ms _ (by rw [deref_val, hb.2.1]; omega)) fun ms' em => (spec_ok _).2 ⟨_, rfl, ?_, fun all => ?_, ?_, ?_, ?_⟩
    · obtain ⟨m, -, rfl⟩ := List.mem_map.1 m
      exact ⟨Int.emod_nonneg _ q2_pos.1.ne', (Int.emod_lt_of_pos _ q2_pos.1).trans q2_pos.2⟩
    · have := congrArg List.length w2
      rw [bytes_length, List.length_append, bytes_length, packs_length] at this
      dsimp only; omega
    · rw [w2, p2 (all _ (by omega)), q2 fun τ lt => all τ (by omega), List.range_succ, List.flatMap_append, List.flatMap_singleton]
      simp only [List.append_assoc]
    · rw [deref_val] at et
      exact et ▸ held_append (n := 9984 * y.val) q3 hb.1 fun i hi => by rw [show (9984 * y.val + i) / 9984 = y.val by omega, show (9984 * y.val + i) % 9984 = i by omega]
    · rw [deref_val] at em
      exact em ▸ held_append (n := 4 * y.val) q4 hb.2 fun i hi => by rw [show (4 * y.val + i) / 4 = y.val by omega, show (4 * y.val + i) % 4 = i by omega]
    · rw [UScalar.val_or, Nat.or_eq_zero_iff, q5, hz, db, Nat.forall_lt_succ_right]
  · rintro it it' ⟨u, tr, ms, ov⟩ e q
    simp only [setup.keys.Own.commit_loop1.body, e, bind_tc_ok, uncurry_apply_pair]
    rw [hn] at q
    exact (spec_ok _).2 ⟨_, rfl, rfl, q⟩
variable [S : GlazeLasting.Streams.Laws] [Tags.Laws modQ onQ IsZ] [I : Inner.Laws] [C : Inner.Columns]
theorem commit_spec {s a o x d key} (sid) (ends : Std.Array Usize 2#usize) (st : Slice U8) (out : alloc.vec.Vec U8) (hs : ShapeIs s a) (ho : OwnIs o x) (hd : DrawsIs d key)
    (h32 : ends.val[1]!.val < 32) (ls : st.length = 64 * 220) (lo : out.length < 2 ^ 20) : o.commit s sid d ends st out ⦃ r =>
      Alike (fun z y => PartIs z.1 y.1 ∧ text r.2 = text out ++ y.2.1 ∧ y.2.1.length = Shape.keys ∧ nats z.2.val = y.2.2 ∧ y.2.2.length = 20 * 294) r.1
        (commit G x (bytes sid.val) key ends.val[0]!.val ends.val[1]!.val (bytes st.val)) ⦄ := by
  have := room
  have lb : params.LONG_BITS.val = 24 := by simp [params.LONG_BITS]
  unfold setup.keys.Own.commit
  step as ⟨j, hj⟩; step as ⟨h, hh⟩
  rw [show ends.val[0]! = j by simp [hj], show ends.val[1]! = h by simp [hh]] at *
  refine spec_bind (hs.1 ▸ Shape.Own.long_spec) fun n hn => spec_bind (hs.1 ▸ depths_spec) fun dp hdp => ?_
  simp only [columns_eq, lanes_eq, zn, zm, zd, sec_new, sec_deref, lift, bind_tc_ok, uncurry_apply_pair, alloc.vec.Vec.deref_mut]
  step as ⟨i, hi⟩
  refine spec_bind (alloc.vec.from_elem_spec _ _ _ rfl) fun v ⟨_, lv⟩ => spec_bind (S.bytes h _ hd (said "root" (by simp))) fun b ⟨b1, b2⟩ => ?_
  have l0 : v.slice.length = 1280 := lv.trans hi
  rw [l0] at b1 b2
  have eb : (alloc.vec.Vec.deref ⟨b⟩).val = b.val := deref_val _
  step as ⟨m, hm⟩
  refine spec_bind (nodes_spec _ m (by rw [eb]; have : b.val.length = 1280 := b1; omega)) fun roots hr => ?_
  rw [show m.val = 40 by omega, eb, b2] at hr
  have lr : roots.val.val.length = 40 := by simpa [strs, cut] using congrArg List.length hr
  refine spec_bind (trees_loop (G := G) sid st out j h dp hdp roots lr ls lo) fun o1 ⟨g1, g2⟩ => ?_
  step as ⟨i2, h2⟩; step as ⟨i3, h3⟩; step as ⟨i4, h4⟩; step as ⟨i5, h5⟩; step as ⟨i6, h6⟩
  unfold commit
  rw [← hr]
  obtain ⟨f, hf⟩ : ∃ f : ℕ → ℕ → Glaze.Flow, ∀ τ, leaf (bytes sid.val) j.val h.val τ
    (G.leaves (names (bytes sid.val) j.val h.val (τ / 20)) (depth (τ / 20)) (τ % 20) (strs roots.val.val)[τ]!) 0 = f τ := ⟨_, fun _ => rfl⟩
  simp only [hf]
  refine spec_bind (columns_loop ho _ _ _ sid o1 j h roots lr (by have : out.val.length < 2 ^ 20 := lo; omega) f (fun y hy => ?_) i6 (by omega) _ _
    (with_capacity_val _) (with_capacity_val _)) ?_
  · rw [← hf, strs, getElem!_pos (List.map _ _) y.val (by simp; omega), List.getElem_map]
    exact grown_spec (s := ⟨s.form, s.threshold, s.parties⟩) hs.1 sid j h y hy _
  rintro ⟨o', o2, tr, ms, ov⟩ ⟨eo, q1, q2, q3, q4, q5⟩
  obtain rfl : o = o' := eo.symm
  dsimp only at q1 q2 q3 q4 q5 g1
  generalize ht : (fun i => vector (i / 9984) (f (i / 9984)) (· + least (i / 9984 / 20)) (i % 9984)) = t at q3 ⊢
  have small (i : ℕ) : |t i| ≤ 2 ^ 23 := by
    rw [← ht]
    refine (vector_le _ _ _ (B := 32) fun y hy => ?_).trans (by norm_num)
    revert hy; unfold depth least; split <;> intro hy <;> rw [abs_le] <;> omega
  simp only [uncurry_apply_pair]
  refine spec_bind (by_column_spec hs.1 _ (n := 9984) (f := t) (by rw [deref_val]; exact q3) fun i _ => (small i).trans (by norm_num)) fun lg hl => ?_
  have mid (i : ℕ) : |byColumn 9984 t i| ≤ 2 ^ 30 := by
    have := abs_le.1 (small i); have := abs_le.1 (small (20 * 9984 + i)); rw [byColumn, abs_le]; omega
  refine spec_bind (passing_spec _ _ (by omega) (by rw [deref_val]; exact hl) fun i _ => mid i) fun z hz => ?_
  rw [lb] at hz
  have pass : ov ||| z = 0#u32 ↔ (∀ τ < 40, Fit 14 9984 fun i => x.secret i - vector τ (f τ) 1 i) ∧ Fit 24 199680 (byColumn 9984 t) := by
    rw [UScalar.eq_equiv, UScalar.val_or, show (0#u32).val = 0 from rfl, Nat.or_eq_zero_iff, q5, hz]
  rw [GlazeLasting.check_eq, bind_tc_ok, need]
  by_cases fit : ov ||| z = 0#u32
  swap
  · rw [if_neg (by simpa using fit), if_neg (mt pass.2 fit)]
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, GlazeLasting.Setup.Turns.residual]
    exact (spec_ok _).2 rfl
  rw [if_pos (by simpa using fit), if_pos (pass.1 fit)]
  obtain ⟨f1, f2⟩ := pass.1 fit
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
  refine spec_bind (all_spec ho.2.2.2.2) fun p hp => ?_
  have tg := C.tags modQ onQ IsZ (alloc.vec.Vec.deref lg) (Array.make 1#usize [p]).to_slice (alloc.vec.Vec.deref o.rests) h ho.2.2.2.2 (by rw [hp]; exact within) (x := byColumn 9984 t)
    ⟨by rw [deref_val]; exact hl, by omega, fun i hi => by have := f2 i hi; rw [abs_le]; omega⟩ hd (said "dt" (by simp)) (by omega) (rs := x.rests)
  rw [hp, places_all] at tg
  refine spec_bind (tg (by rw [deref_val]; exact ho.2.2.2.1.1) ho.2.2.2.1.2) ?_
  rintro ⟨cs, tb⟩ ⟨c1, c2⟩
  refine (spec_ok _).2 ⟨⟨⟨⟨q3, fun i _ => small i⟩, ⟨q4, fun _ _ => residue_lt ..⟩, hl.1, c2⟩, hl, f2⟩, ?_, ?_, c1, ?_⟩
  · rw [text, text, q2 f1, g1]; simp only [List.append_assoc]
  · have a := congrArg List.length (q2 f1); have b := congrArg List.length g1
    simp only [List.length_append, bytes_length] at a b ⊢
    unfold Shape.keys; omega
  · rw [Tags.counters, GlazeJoined.Sign.flat_length _ 294 _ fun _ _ => by simp]; simp

end Refine.GlazeSamples.Keys.Own
