import Refine.Pingo.Proof.Names.Tree
/-! # Commitments and the pads of cells -/
noncomputable section
namespace Refine.Pingo
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
theorem Nm.number_snoc (x : Bytes) (b : Fin 256) : number (x ++ [b]) = number x + b.val * 2 ^ (8 * x.length) := by
  induction x with
  | nil => simp [number]
  | cons a x ih => rw [List.cons_append, number_cons, number_cons, ih, List.length_cons, Nat.mul_succ, pow_add]; ring
theorem Nm.read_part (f : Flow) (i n a k : ℕ) (h : a + k ≤ n) : ((read f i n).drop a).take k = read f (i + a) k :=
  List.ext_getElem (by simp [Mldsa.read]; omega) fun j _ _ => by simp [Mldsa.read, Nat.add_assoc]
/-- One more byte enters a word. -/
theorem Nm.or_byte (l : List U8) (a j : ℕ) (hj : j < 7) (h : a + j < l.length) (w s : U64) (hw : w.val = number (((bytes l).drop a).take j))
    (hs : s.val = (UScalar.cast .U64 l[a + j]).val <<< (8 * j) % U64.size) :
    (w ||| s).val = number (((bytes l).drop a).take (j + 1)) := by
  have len : (((bytes l).drop a).take j).length = j := by simp; omega
  have b8 : l[a + j].val < 2 ^ 8 := l[a + j].hBounds
  have p : 2 ^ (8 * j) ≤ 2 ^ 48 := Nat.pow_le_pow_right (by norm_num) (by omega)
  have lt := number_lt (((bytes l).drop a).take j)
  rw [len, show 256 ^ j = 2 ^ (8 * j) by rw [pow_mul]; norm_num] at lt
  have vs : s.val = l[a + j].val * 2 ^ (8 * j) := by
    rw [hs, show (UScalar.cast .U64 l[a + j]).val = l[a + j].val by simp, Nat.shiftLeft_eq, show U64.size = 2 ^ 64 by simp [U64.size, U64.numBits]]
    exact Nat.mod_eq_of_lt (by nlinarith)
  rw [Scalar.or_high (hw ▸ lt) vs, hw, List.take_succ_eq_append_getElem (by simp; omega), Nm.number_snoc, len]
  simp [bytes]
theorem Nm.next_i32 (r : core.ops.range.Range I32) (h : r.start.val < r.end.val) : ∃ s : I32, s.val = r.start.val + 1 ∧
    core.iter.range.IteratorRange.next core.iter.range.StepI32 r = ok (some r.start, ⟨s, r.end⟩) := by
  have h2 : r.start.val + (1#usize : Usize).val ≤ IScalar.max .I32 := by
    have := r.end.hBounds; simp only [IScalar.max, IScalarTy.numBits] at *; scalar_tac
  refine ⟨IScalar.ofIntCore (r.start.val + (1#usize : Usize).val) (by scalar_tac), by simp, ?_⟩
  simp only [core.iter.range.IteratorRange.next, core.iter.range.StepI32, core.iter.range.IScalarStep,
    core.cmp.PartialOrdI32, core.clone.CloneI32, liftFun2, liftFun1, bind_tc_ok, core.cmp.impls.PartialOrdI32.lt,
    core.clone.impls.CloneI32.clone, core.iter.range.IScalarStep.forward_checked, dif_pos h2]
  simp [h]
theorem Nm.end_i32 (r : core.ops.range.Range I32) (h : ¬ r.start.val < r.end.val) :
    core.iter.range.IteratorRange.next core.iter.range.StepI32 r = ok (none, r) := by
  simp only [core.iter.range.IteratorRange.next, core.iter.range.StepI32, core.iter.range.IScalarStep,
    core.cmp.PartialOrdI32, core.clone.CloneI32, liftFun2, liftFun1, bind_tc_ok, core.cmp.impls.PartialOrdI32.lt]
  simp [h]

theorem Nm.word_loop (hw : Words64) (v : alloc.vec.Vec U8) (i : Usize) (h : 5 * i.val + 5 ≤ v.length) :
    names.commit_loop0_loop0 ⟨0#usize, 5#usize⟩ v i 0#u64 ⦃ w => w.val = number (((bytes v.val).drop (5 * i.val)).take 5) ⦄ := by
  have nb : UScalarTy.U64.numBits = 64 := rfl
  unfold names.commit_loop0_loop0
  refine index_loop _ (fun j w => w.val = number (((bytes v.val).drop (5 * i.val)).take j)) _ _ _ _ (by simp) (by simp [number]) ?_ ?_
  · intro j it it' w hj e hw'
    have hj : j.val < 5 := hj
    simp only [names.commit_loop0_loop0.body, e, bind_tc_ok, lift]
    step as ⟨a, ha⟩
    step as ⟨b, hb⟩
    step as ⟨c, hc⟩
    step as ⟨d, hd⟩
    step as ⟨s, hs, _⟩
    refine ⟨_, rfl, Nm.or_byte v.val _ _ (by omega) (by scalar_tac) w s hw' ?_⟩
    rw [hs, hc, hd]; simp only [hb, ha]
  · intro it it' w e hw'
    simpa [names.commit_loop0_loop0.body, e] using hw'
theorem Nm.cells_loop (pad : alloc.vec.Vec U32) (w : U64) (h : pad.length + 4 ≤ Usize.max) :
    names.commit_loop0_loop1 ⟨0#i32, 4#i32⟩ pad w ⦃ r => nats r.val = nats pad.val ++ (List.range 4).map fun j => w.val / 2 ^ (10 * j) % 1024 ⦄ := by
  unfold names.commit_loop0_loop1
  refine loop.spec_decr_nat (fun s => (4 - s.1.start.val).toNat) (fun s => s.1.end = 4#i32 ∧ ∃ k : ℕ, k ≤ 4 ∧ s.1.start.val = (k : ℤ) ∧
    nats s.2.val = nats pad.val ++ (List.range k).map fun j => w.val / 2 ^ (10 * j) % 1024) _ _ _ ?_ ⟨rfl, 0, by omega, rfl, by simp⟩
  rintro ⟨it, v⟩ ⟨h1, k, hk, h2, h3⟩
  dsimp only at h1 h2 h3
  have lv : v.val.length = pad.val.length + k := by simpa using congrArg List.length h3
  by_cases c : k < 4
  · obtain ⟨s, hs, e⟩ := Nm.next_i32 it (by rw [h1, h2]; simpa using c)
    simp only [names.commit_loop0_loop1.body, e, bind_tc_ok, lift]
    step as ⟨a, ha⟩
    step as ⟨b, hb⟩
    step as ⟨u, hu⟩
    refine ⟨h1, ⟨k + 1, by omega, by rw [hs, h2]; simp, ?_⟩, by omega⟩
    rw [hu, nats_append, h3, List.range_succ, List.map_append, List.append_assoc]
    congr 2
    simp only [nats, List.map_cons, List.map_nil, List.cons.injEq, and_true]
    rw [Scalar.and_low (k := 10) (by simp), UScalar.cast_val_eq, hb, Nat.shiftRight_eq_div_pow,
      show a.val.toNat = 10 * k by rw [ha, h2]; omega]
    exact Nat.mod_mod_of_dvd _ (by decide)
  · have e := Nm.end_i32 it (by rw [h1, h2]; simpa using c)
    simpa [names.commit_loop0_loop1.body, e, show k = 4 by omega] using h3

theorem Nm.cells_val : names.CELLS ⦃ r => r.val = 1536 ⦄ := by unfold names.CELLS; step*
theorem Nm.cell_bytes_val : names.CELL_BYTES ⦃ r => r.val = 1920 ⦄ := by
  unfold names.CELL_BYTES
  step with Nm.cells_val as ⟨a, ha⟩
  step*

variable (hx : Laws)
include hx
theorem commit_spec (hw : Words64) (nm : Slice U8) (sd) (n : Usize) (hn : Short nm) (h : n.val < 2 ^ 32) :
    names.commit nm sd n ⦃ cm pad => bytes cm.val = commitment (bytes nm.val) (bytes sd.val) ∧
      nats pad.val = (List.range (n.val * 1536)).map (cellPad (bytes nm.val) (bytes sd.val)) ⦄ := by
  have m := hw.max
  unfold names.commit
  simp only [lift, bind_tc_ok]
  refine spec_bind (hx.xof _ _ (named "pingo/commit" (by simp)) _ (by simp; scalar_tac)) fun s hs => ?_
  simp only [parts, to_slice_val, Array.make, List.map_cons, List.map_nil, Array.from_val] at hs
  unfold commitment cellPad digest
  generalize stream cshake "pingo/commit" _ = f at hs ⊢
  step with Nm.cell_bytes_val as ⟨a, ha⟩
  step as ⟨b, hb⟩
  refine spec_bind (alloc.vec.from_elem_spec _ _ b rfl) fun v ⟨_, lv⟩ => ?_
  simp only [Array.to_slice_mut, alloc.vec.Vec.deref_mut]
  step with Mldsa.squeeze_spec s _ hs as ⟨s1, y, y1, y2, y3⟩
  have l64 : (Array.repeat 64#usize 0#u8).to_slice.val.length = 64 := by simp
  rw [l64] at y1 y2 y3
  step with Mldsa.squeeze_spec s1 _ y3 as ⟨s2, z, z1, z2, z3⟩
  have lz : v.slice.val.length = n.val * 1920 := by rw [← ha, ← hb]; exact lv
  rw [lz] at z1 z2
  step with Nm.cells_val as ⟨c, hc⟩
  step as ⟨d, hd⟩
  step as ⟨k, hk⟩
  have vk : k.val = n.val * 384 := by rw [hk]; simp [alloc.vec.Vec.val, z1]; omega
  refine spec_bind (Pₘ := fun pad => nats pad.val = (List.range (4 * k.val)).map fun x =>
    number (read f (64 + 5 * (x / 4)) 5) / 2 ^ (10 * (x % 4)) % 1024) ?_ fun pad hp => ?_
  · unfold names.commit_loop0
    refine index_loop _ (fun j (pad : alloc.vec.Vec U32) => nats pad.val = (List.range (4 * j)).map fun x =>
      number (read f (64 + 5 * (x / 4)) 5) / 2 ^ (10 * (x % 4)) % 1024) _ _ _ _ (by simp) (by simp [nats]) ?_ ?_
    · intro i it it' pad hi e hp
      have lp : pad.val.length = 4 * i.val := by simpa using congrArg List.length hp
      simp only [names.commit_loop0.body, e, bind_tc_ok]
      step with Nm.word_loop hw ⟨z⟩ i (by simp [alloc.vec.Vec.val, z1]; omega) as ⟨w, hw'⟩
      step with Nm.cells_loop pad w (by scalar_tac) as ⟨r, hr⟩
      rw [vec_mk_val, z2, Nm.read_part _ _ _ _ _ (by omega)] at hw'
      refine ⟨r, rfl, ?_⟩
      rw [hr, hp, hw', Nat.mul_succ, List.range_add, List.map_append, List.map_map]
      congr 1
      refine List.map_congr_left fun j hj => ?_
      have hj : j < 4 := by simpa using hj
      simp only [Function.comp, show (4 * i.val + j) / 4 = i.val by omega, show (4 * i.val + j) % 4 = j by omega]
    · intro it it' pad e hp
      simpa [names.commit_loop0.body, e] using hp
  · step with Nm.wipe_bytes ⟨z⟩
    refine ⟨?_, by rw [hp, vk, show 4 * (n.val * 384) = n.val * 1536 by omega]⟩
    rw [← y2]
    simp [Array.from_slice, y1]

end Refine.Pingo
