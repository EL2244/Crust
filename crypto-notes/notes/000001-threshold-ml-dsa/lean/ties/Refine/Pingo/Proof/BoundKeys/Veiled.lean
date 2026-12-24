import Refine.Pingo.Proof.BoundKeys.Short
/-! # Rounds 2 and 4 -/
noncomputable section
namespace Refine.Pingo
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open Glaze (Runs)
open ControlFlow
open Coin (Row)
open List (range ofFn)
namespace BoundKeys
open Kg
variable [Keys] {ρ : Row} {k : keygen.KeyGen} {s : Run ρ}
omit [Keys] in
theorem full_mut {N : Usize} (a : Std.Array U8 N) : core.array.Array.index_mut (core.ops.index.IndexMutSlice (core.slice.index.SliceIndexRangeFullSlice U8)) a () =
    ok (a.to_slice, a.from_slice) := by
  unfold core.array.Array.index_mut
  show (do let x ← ok (a.to_slice, fun s => s); ok (x.1, fun o => a.from_slice (x.2 o))) = _
  simp
theorem entries_runs (h : Fixed k s) (ho : bytes k.own.val = s.own) (hp : bytes k.part.val.val = s.part ∧ bytes k.sd.val.val = s.sd) (x : Slice U8) :
    Runs (keygen.KeyGen.entries k x) (s.open (bytes x.val)).run fun r y => Res (fun _ y => y.1.2 = s.sd ∧ ∃ v, r.2 = { k with listed := v } ∧
      y.1.1 = { s with listed := bytes v.val } ∧ v.val.length = 8000 * ρ.N) r.1 y := by
  have := h.n; have := h.i; have := s.k.i.2
  unfold keygen.KeyGen.entries Run.open
  simp only [entry_eq, bind_tc_ok, bind_assoc]
  refine Runs.step ?_; step with reader_new_spec x as ⟨r, _, hr⟩
  refine Runs.step ?_; step as ⟨n, hn⟩
  rw [run_bind]
  refine (take_at hr n _ (by omega)).bind (fun a r1 a' s1 _ ha h1 _ => ?_) fun e _ _ => by
    simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err]; exact Runs.ok rfl
  obtain ⟨rfl, la⟩ := ha
  rw [bytes_length] at la
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok, bind_assoc, Mem.copy_eq]
  refine Runs.step ?_; step as ⟨v, hv⟩
  refine Runs.step ?_; step with done_spec h1 as ⟨d, hd⟩
  rw [hd, run_bind, run_done, Option.bind_eq_bind, Option.bind_some]
  split
  swap
  · simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err]; exact Runs.ok rfl
  simp only [branch_ok, bind_tc_ok, bind_assoc]
  rw [run_bind, run_need, Option.bind_eq_bind, Option.bind_some]
  have lv : v.val.length = 8000 * ρ.N := by rw [hv]; exact la
  refine Runs.step ?_; step as ⟨b, hb⟩
  refine Runs.step ?_; step as ⟨c, hc⟩
  refine Runs.step ?_; step as ⟨t, ht, _⟩
  obtain ⟨e1, e2⟩ := entry_cut v.val s.k.i b.val (b.val + 64) (b.val + 8000) (by omega) rfl rfl
  have lo : s.own.length = 64 := by rw [← ho]; simp
  have iff : slice (bytes a.val) 8000 s.k.i = s.own ++ s.part ↔ (slice (bytes v.val) 8000 s.k.i).take 64 = s.own ∧ (slice (bytes v.val) 8000 s.k.i).drop 64 = s.part := by
    rw [hv]
    exact ⟨fun e => by rw [e]; exact ⟨List.take_left' lo, List.drop_left' lo⟩, fun e => by rw [← e.1, ← e.2, List.take_append_drop]⟩
  rw [Slice.Insts.CoreCmpPartialEqArray.eq, same_list, bind_tc_ok, ht, hc, e1, ho]
  simp only [decide_eq_true_eq]
  split
  swap
  · rename_i g
    rw [if_neg fun c => g (iff.1 c).1]; simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err]; exact Runs.ok rfl
  rename_i g
  simp only [bind_assoc, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, vec_full, bind_tc_ok]
  refine Runs.step ?_; step as ⟨c2, hc2⟩
  refine Runs.step ?_; step as ⟨c3, hc3⟩
  refine Runs.step ?_; step as ⟨u, hu, _⟩
  rw [slice_eq, bind_tc_ok]
  have iff2 : u.val = k.part.val.deref.val ↔ (slice (bytes v.val) 8000 s.k.i).drop 64 = s.part := by
    rw [← bytes_inj, deref_val, hp.1, hu, hc2, hc3, e2]
  by_cases g2 : u.val = k.part.val.deref.val
  swap
  · rw [if_neg (by simpa using g2), if_neg fun c => g2 (iff2.2 (iff.1 c).2)]; simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err]; exact Runs.ok rfl
  rw [if_pos (by simpa using g2), if_pos (iff.2 ⟨g, iff2.1 g2⟩)]
  exact Runs.ok ⟨rfl, v, rfl, by rw [hv], lv⟩
theorem open_runs (hw : Words64) (h : Fixed k s) (hs : bytes k.sid.val = s.k.sid) (ho : bytes k.own.val = s.own)
    (hp : bytes k.part.val.val = s.part ∧ bytes k.sd.val.val = s.sd) (gates) (hg : bytes gates.val.val = .replicate 32 0) (x : Slice U8) :
    Runs (keygen.bound.KeyGen.open ⟨k, gates⟩ x) («open» s (bytes x.val)).run fun r y => Res (fun o y => bytes o.val = y.1.2 ∧ ∃ v g, r.2 = ⟨{ k with listed := v }, g⟩ ∧
      y.1.1 = { s with listed := bytes v.val } ∧ v.val.length = 8000 * ρ.N ∧ bytes g.val.val = xorAll (s.others.map fun j => gate y.1.1 j s.k.i j)) r.1 y := by
  have := hw.max
  unfold keygen.bound.KeyGen.open «open»
  rw [run_bind]
  refine Runs.bind (entries_runs h ho hp x) ?_
  rintro ⟨_ | e, k'⟩ (e' | ⟨⟨s', sd⟩, m⟩) - q
  · exact q.elim
  swap
  · simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err]; exact Runs.ok q
  swap
  · exact q.elim
  obtain ⟨rfl, v, rfl, rfl, lv⟩ := q
  let s' : Run ρ := { s with listed := bytes v.val }
  have f : Fixed { k with listed := v } s' := ⟨h.setup, h.i, h.lasting, h.held, h.seeds⟩
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok, run_pure, keygen.KeyGen.lst, lift, bind_assoc, zeroize.Zeroizing.new,
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, Nm.full_index, full_mut]
  refine Runs.some (spec_bind (hash_spec "pingo/key-list" _ (by decide +kernel) (by decide) (by decide) _) fun y hy => ?_)
  step with digest64_spec hy as ⟨lst, el⟩
  have el : bytes lst.val = hashed "pingo/key-list" (s.k.sid ++ bytes v.val) 64 := by rw [el]; simp [hs]
  refine spec_bind f.others fun others ⟨o1, o2, o3, o4⟩ => ?_
  step as ⟨i1, _⟩
  step as ⟨i3, _⟩
  step as ⟨i4, _⟩
  step as ⟨out, eo⟩
  have lo : out.val.length = 64 := by simp [eo]
  have lp (t : zeroize.Zeroizing (alloc.vec.Vec U8)) (ht : t.val.val = []) : keygen.bound.KeyGen.open_loop ⟨0#usize, others.len⟩ k.s k.i k.round k.lasting k.run k.held k.dealers
      k.seeds k.sent k.own v k.sid k.salt k.rho k.part k.sd lst others t out ⦃ t o => bytes t.val.val = (s.others.flatMap fun j => gate s' j s.k.i j) ∧
      bytes o.val = bytes out.val ++ (s.others.flatMap fun j => gate s' s.k.i j j) ∧ 64 ≤ o.val.length ⦄ := by
    unfold keygen.bound.KeyGen.open_loop
    refine index_loop _ (fun n (y : zeroize.Zeroizing (alloc.vec.Vec U8) × alloc.vec.Vec U8) => y.1.val.val.length = 32 * n ∧ y.2.val.length = 64 + 32 * n ∧
      bytes y.1.val.val = ((s.others.take n).flatMap fun j => gate s' j s.k.i j) ∧
      bytes y.2.val = bytes out.val ++ (s.others.take n).flatMap fun j => gate s' s.k.i j j) _ _ _ _ (by simp) (by simp [ht, lo]) ?_ ?_
    · rintro n it it' ⟨t, o⟩ hn e ⟨p1, p2, p3, p4⟩
      dsimp only at p1 p2 p3 p4
      have hn : n.val < others.val.length := by simpa using hn
      simp only [keygen.bound.KeyGen.open_loop.body, e, bind_tc_ok, uncurry_apply_pair, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref,
        zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, Nm.full_index]
      step as ⟨j, hj⟩
      step with f.pair_root hs j (o4 j (hj ▸ List.getElem_mem _)) as ⟨r, hr⟩
      step as ⟨j1, hj1⟩
      obtain rfl : j = j1 := hj.trans hj1.symm
      step with gate_spec lst j k.i r.val as ⟨a, ha⟩
      refine spec_bind (extend_spec _ _ (by simp; omega)) fun t' ht' => ?_
      step as ⟨j2, hj2⟩
      obtain rfl : j = j2 := hj.trans hj2.symm
      step with gate_spec lst k.i j r.val as ⟨b, hb⟩
      have tk : s.others.take (n.val + 1) = s.others.take n.val ++ [j.val] := by
        rw [List.take_succ_eq_append_getElem (by change _ < s'.others.length; omega), hj, Kg.nats_get o1 _ hn, getElem!_pos _ n.val (by omega)]; rfl
      refine spec_bind (extend_spec _ _ (by simp; omega)) fun o' ho' => (spec_ok _).2 ⟨_, rfl, by simp [ht', p1]; omega, by simp [ho', p2]; omega, ?_, ?_⟩
      · show bytes t'.val = _
        rw [ht', bytes_append, p3, to_slice_val, ha, tk, el, hr, h.i]; simp [gate, s']
      · rw [ho', bytes_append, p4, to_slice_val, hb, tk, el, hr, h.i]; simp [gate, s']
    · rintro it it' ⟨t, o⟩ e ⟨-, p2, p3, p4⟩
      simp only [keygen.bound.KeyGen.open_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
      rw [List.take_of_length_le (by change s'.others.length ≤ _; simp; omega)] at p3 p4
      exact ⟨_, rfl, p3, p4, by dsimp only at p2 ⊢; omega⟩
  refine spec_bind (lp _ rfl) ?_
  rintro ⟨t, o⟩ ⟨p1, p2, p3⟩
  simp only [uncurry_apply_pair]
  step with sum_spec (s.others.map fun j => gate s' j s.k.i j) (fun b m => by obtain ⟨j, -, rfl⟩ := List.mem_map.1 m; exact hashed_length ..) t.val.deref
    (by rw [deref_val, p1, List.flatMap]) gates.val as ⟨g, eg⟩
  step with veil_spec 1#u8 lst k.i (Std.Array.empty U8).to_slice t.val.deref k.sd.val.to_slice (by simp) as ⟨u, u1, u2⟩
  simp only [alloc.vec.Vec.index_mut, bind_assoc]
  refine spec_bind (core.slice.index.SliceIndexRangeToUsizeSlice.index_mut.step_spec ⟨64#usize⟩ o.slice p3) ?_
  rintro ⟨p, back⟩ ⟨q2, q3, q1⟩
  replace q3 : p.length = 64 := q3
  simp only [pure_bind, uncurry_apply_pair]
  step as ⟨z, ez⟩
  · simp [q3]
  refine ⟨?_, v, _, rfl, rfl, lv, by rw [eg, hg]; rfl⟩
  have ez : z.val = u.val := by rw [ez, to_slice_val, back_val _ _ u1]
  show bytes (back z).val = _
  rw [q1, Four.setSlice_fit _ _ _ (by rw [ez, u1]; exact p3), ez, u1, List.take_zero, List.nil_append, bytes_append, u2, bytes_drop, show bytes o.slice.val = _ from p2,
    List.drop_left' (by simp [lo]), to_slice_val, hp.2, el, deref_val, p1, h.i]
  rfl
variable {C : Crypto} (hC : Obeys C) (hw : Words64)
include hC hw
theorem compare_runs (h : Fixed k s) (ho : bytes k.own.val = s.own) (hl : links k.sent.val = s.sent ∧ s.sent.length = s.others.length) (gates) (x : Slice U8) :
    Runs (keygen.bound.KeyGen.compare ⟨k, gates⟩ x) (compare C s (bytes x.val)).run fun r y => Res (fun o y => bytes o.val = y.1.2 ∧ Fixed r.2.run y.1.1 ∧
      ∃ v z a f, r.2 = ⟨{ k with listed := v, seeds := z, sid := a }, gates⟩ ∧ v.val.length = 64 * ρ.N ∧
        y.1.1 = { s with listed := bytes v.val, k := { s.k with seed := f, sid := bytes a.val } }) r.1 y := by
  have := hw.max
  unfold keygen.bound.KeyGen.compare compare Run.compare
  rw [run_bind, run_get, Option.bind_eq_bind, Option.bind_some]
  simp only [bind_assoc]
  refine Runs.step ?_; step with reader_new_spec x as ⟨r, _, hr⟩
  refine Runs.step (spec_mono h.others fun others ⟨o1, o2, o3, o4⟩ => ?_)
  rw [run_bind]
  have lt : Taking (fun _ k' l => (∃ v, k' = { k with listed := v } ∧ bytes v.val = l ∧ l.length = 64 * ρ.N) ∧ 64 * ρ.N ≤ x.val.length)
      (keygen.KeyGen.list k r) s.list (bytes x.val) := Runs.mono (list_takes h ho hr) (by
    rintro ⟨_ | e, k', r'⟩ (e' | y) hy q <;> try exact q
    obtain ⟨v, e, -⟩ := bind_ok hy
    exact ⟨⟨q.1, by simpa using (take_length (v := v.1) (s' := v.2) e).2.2.2⟩, q.2⟩)
  refine lt.bind (fun _ k' r' l m q hm => ?_) fun e _ _ => by
    simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err]; exact Runs.ok rfl
  obtain ⟨⟨v, rfl, rfl, lv⟩, lx⟩ := q
  rw [bytes_length] at lv
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok, lift, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, Nm.full_index]
  refine Runs.step (spec_mono (hash_spec "pingo/enrol-kem" _ (by decide +kernel) (by decide) (by decide) _) fun y hy => ?_)
  refine Runs.step ?_; step with secret_spec hy 64#usize as ⟨kem, hk⟩
  have h1 : Fixed { k with listed := v } s := ⟨h.setup, h.i, h.lasting, h.held, h.seeds⟩
  rw [run_bind]
  refine (unseal_all_takes hC hw h1 lv others.deref (by rwa [deref_val]) o3 (fun j c => (o4 j (by rwa [deref_val] at c)).1) kem.val
    (by rw [hk]; simp [h.lasting.1]) hm).bind (fun got k2 r2 ⟨f, g⟩ m2 q h2 => ?_) fun e _ _ => by
    simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err]; exact Runs.ok rfl
  obtain ⟨⟨z, rfl⟩, q2, rfl, q4⟩ := q
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok, run_bind, run_done, Option.bind_eq_bind, Option.bind_some]
  refine Runs.step ?_; step with done_spec h2 as ⟨d, hd⟩
  rw [hd]
  split
  swap
  · simp only [branch_err, bind_tc_ok, residual_err]; exact Runs.ok rfl
  simp only [branch_ok, bind_tc_ok, run_pure]
  refine Runs.some ?_
  step with view_spec k.s.did v.deref as ⟨a, ha⟩
  have ea : bytes a.val = hashed "pingo/key-view" (didOf s.desc ++ bytes v.val) 64 := by rw [ha]; simp [h.setup.1.did]
  let s' : Run ρ := { s with listed := bytes v.val, k := { s.k with seed := f, sid := bytes a.val } }
  have h3 : Fixed { k with listed := v, seeds := z, sid := a } s' := ⟨q2.setup, q2.i, q2.lasting, q2.held, q2.seeds⟩
  have l2 : k.sent.val.length = s.others.length := by rw [← hl.2, ← hl.1]; simp [links]
  step as ⟨i1, _⟩
  have l0 (t : zeroize.Zeroizing (alloc.vec.Vec U8)) (ht : t.val.val = []) : keygen.bound.KeyGen.compare_loop0 ⟨0#usize, others.len⟩ k.s.row k.s.ramp k.s.did k.s.keys
      k.s.seeds k.i k.round k.lasting k.run k.held k.dealers z k.sent k.own v a k.salt k.rho k.part k.sd k.i others t ⦃ o => o.val.val.length ≤ 800 ∧
      bytes o.val.val = (s.others.zip s.sent).flatMap fun y => s'.same y.1 s.k.i y.1 y.2 ⦄ := by
    unfold keygen.bound.KeyGen.compare_loop0
    refine index_loop _ (fun n (o : zeroize.Zeroizing (alloc.vec.Vec U8)) => o.val.val.length = 32 * n ∧
      bytes o.val.val = ((s.others.zip s.sent).take n).flatMap fun y => s'.same y.1 s.k.i y.1 y.2) _ _ _ _ (by simp) (by simp [ht]) ?_ ?_
    · rintro n it it' o hn e ⟨p1, p2⟩
      have hn : n.val < others.val.length := by simpa using hn
      simp only [keygen.bound.KeyGen.compare_loop0.body, e, bind_tc_ok, uncurry_apply_pair, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref,
        zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, Nm.full_index]
      step as ⟨j, hj⟩
      step as ⟨j', hj'⟩
      step as ⟨p, hp⟩
      obtain rfl : j = j' := hj.trans hj'.symm
      step with h3.same_of rfl j k.i j (o4 j (hj ▸ List.getElem_mem _)) p as ⟨u, hu⟩
      step with secret_spec hu 32#usize as ⟨t, ht⟩
      refine spec_bind (extend_spec _ _ (by simp; omega)) fun o' ho' => (spec_ok _).2 ⟨_, rfl, by simp [ho', p1]; omega, ?_⟩
      show bytes o'.val = _
      rw [ho', bytes_append, p2, to_slice_val, ht, List.take_add_one, List.getElem?_eq_getElem (by simp [hl.2]; omega), List.flatMap_append, h.i]
      simp [Run.same, links, hp, hj, ← o1, ← hl.1, nats]; rfl
    · rintro it it' o e ⟨p1, p⟩
      simp only [keygen.bound.KeyGen.compare_loop0.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
      exact ⟨_, rfl, by simp at p1; omega, by rwa [List.take_of_length_le (by simp; omega)] at p⟩
  simp only [zeroize.Zeroizing.new, bind_tc_ok, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, uncurry_apply_pair, full_mut]
  refine spec_bind (l0 _ rfl) fun t ⟨t1, t2⟩ => ?_
  step with h3.draw 64#usize 0#u8 0#usize as ⟨c, hc⟩
  refine spec_bind (Pₘ := fun y => y.val = x.val.drop (64 * ρ.N)) (by have : v.len.val ≤ x.len.val := (by simp; omega); step as ⟨y, ey, _⟩; simp [ey, lv]) fun y ey => ?_
  step with parcels_spec a k.i y as ⟨pa, epa⟩
  step with veil_spec 0#u8 a k.i pa.to_slice t.val.deref c.val.to_slice (by simp) as ⟨u, u1, u2⟩
  step as ⟨i5, _⟩
  refine spec_bind (extend_spec _ _ (by simp; omega)) fun out eo => ?_
  replace eo : out.val = (c.val.from_slice u).val := by simpa [alloc.vec.Vec.with_capacity] using eo
  have lc : (c.val.from_slice u).val.length = 64 := by simp
  have lp : keygen.bound.KeyGen.compare_loop1 ⟨0#usize, others.len⟩ k.s.row k.s.ramp k.s.did k.s.keys k.s.seeds k.i k.round k.lasting k.run k.held k.dealers z
      k.sent k.own v a k.salt k.rho k.part k.sd k.i others got out ⦃ o =>
      bytes o.val = bytes out.val ++ (s.others.zip (links got.val)).flatMap fun y => s'.same s.k.i y.1 y.1 y.2 ⦄ := by
    unfold keygen.bound.KeyGen.compare_loop1
    refine index_loop _ (fun n (o : alloc.vec.Vec U8) => o.val.length = 64 + 32 * n ∧
      bytes o.val = bytes out.val ++ ((s.others.zip (links got.val)).take n).flatMap fun y => s'.same s.k.i y.1 y.1 y.2) _ _ _ _ (by simp) (by simp [eo, lc]) ?_ ?_
    · rintro n it it' o hn e ⟨p1, p2⟩
      have hn : n.val < others.val.length := by simpa using hn
      simp only [keygen.bound.KeyGen.compare_loop1.body, e, bind_tc_ok, uncurry_apply_pair, lift]
      step as ⟨j, hj⟩
      step as ⟨j', hj'⟩
      step as ⟨p, hp⟩
      obtain rfl : j = j' := hj.trans hj'.symm
      step with h3.same_of rfl k.i j j (o4 j (hj ▸ List.getElem_mem _)) p as ⟨u, hu⟩
      step with digest32_spec hu as ⟨t, ht⟩
      refine spec_bind (extend_spec _ _ (by simp; omega)) fun o' ho' => (spec_ok _).2 ⟨_, rfl, by simp [ho', p1]; omega, ?_⟩
      rw [ho', bytes_append, p2, to_slice_val, ht, List.take_add_one, List.getElem?_eq_getElem (by simp [links]; omega), List.flatMap_append, h.i]
      simp [Run.same, links, hp, hj, ← o1, nats]; rfl
    · rintro it it' o e ⟨-, p⟩
      simp only [keygen.bound.KeyGen.compare_loop1.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
      exact ⟨_, rfl, by rwa [List.take_of_length_le (by simp; omega)] at p⟩
  step with lp as ⟨o, eo'⟩
  rw [← ea]
  refine ⟨?_, h3, v, z, a, f, rfl, lv, rfl⟩
  dsimp only
  have ld : (s'.draw 0 0 64).length = 64 := hashed_length ..
  erw [List.take_left' ld, List.drop_left' ld]
  rw [eo', eo, back_val _ _ u1, u2, to_slice_val, to_slice_val, hc, epa, ey, bytes_drop,
    deref_val, t2, h.i]
  rfl

end BoundKeys
end Refine.Pingo
