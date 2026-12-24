import FaestRefine.Proof.Prg
import FaestRefine.Proof.ConvertLevels
import Faest.Proof.VoleCols
/-! vole.rs: ConvertToVOLE -/
namespace FaestRefine
open Aeneas Aeneas.Std Aeneas.Std.WP Result Faest Faest.Ctx TfCore faest tf_core tf_core.bits
variable (E : Env)

/-- Bit `r` of the stream of leaf `j` of vector `i`. -/
def streamBit (seeds : List K) (iv : BitVec 128) (i j r : Nat) : Bool :=
  (Faest.aes 128 (seeds.getD (E.first i + j) 0).val (ivAdd iv (i + 2 ^ 31) (r / 128))).getLsbD (r % 128)

section blocks
variable {N : Usize}

/-- Bit `r` of a row of blocks. -/
def blockBit (a : Std.Array K N) (r : Nat) : Bool := (a.val[r / 128]!).val.getLsbD (r % 128)
/-- Bit `r` of row `b`. -/
abbrev rowBit (l : List (Std.Array K N)) (r b : Nat) : Bool := blockBit l[b]! r

theorem rowBit_set (l : List (Std.Array K N)) (i : Nat) (a) (hi : i < l.length) (r : Nat) :
    rowBit (l.set i a) r = fun b => if b = i then blockBit a r else rowBit l r b := by
  funext b
  by_cases h : b = i
  · simp [rowBit, h, hi]
  · simp [rowBit, h, List.getElem!_eq_getElem?_getD]

theorem add_blocks_spec (a b : Std.Array K N) : vole.add a b ⦃ c => ∀ r < 128 * N.val, blockBit c r = (blockBit a r ^^ blockBit b r) ⦄ := by
  refine spec_mono (fill_loop _ (fun i x => x = a.val[i]! + b.val[i]!) 0#usize N a (by simp) le_rfl ?_ ?_) fun c h r hr => ?_
  · intro i it it' x _ hi e _ h
    simp only [vole.add_loop.body, e, bind_tc_ok]
    step*
    have := h i (.inr le_rfl)
    simp_all
  · intro it it' x e; simp [vole.add_loop.body, e]
  · rw [blockBit, h.1 _ (by simp) (by omega)]; exact BitVec.getLsbD_xor

theorem carry_spec (h : Usize) (S C : Std.Array (Std.Array K N) 12#usize) (x : Std.Array K N) (f : Nat → Nat → Bool) (j : Nat)
    (hh : h.val < 12) (hd : 2 ^ h.val ∣ j + 1) (H : ∀ r < 128 * N.val, Levels (f r) j (rowBit S.val r) (rowBit C.val r))
    (hx : ∀ r < 128 * N.val, blockBit x r = f r j) :
    vole.convert_vector_loop0_loop0 ⟨0#usize, h⟩ S C x ⦃ (C' : Std.Array (Std.Array K N) 12#usize) (y : Std.Array K N) =>
      ∀ r < 128 * N.val, Carried (f r) j h.val (rowBit C'.val r) (blockBit y r) ⦄ := by
  refine index_loop _ (fun l (s : Std.Array (Std.Array K N) 12#usize × Std.Array K N) =>
    ∀ r < 128 * N.val, Carried (f r) j l (rowBit s.1.val r) (blockBit s.2 r)) _ _ _ _ (by simp) (fun r hr => hx r hr ▸ (H r hr).start) ?_ ?_
  · rintro i it it' ⟨C', y⟩ hi e G
    simp only [vole.convert_vector_loop0_loop0.body, e, bind_tc_ok]
    step as ⟨a, back, ha, hb⟩
    step with add_blocks_spec as ⟨a1, h1⟩
    step as ⟨a2, h2⟩
    step with add_blocks_spec as ⟨y1, h3⟩
    refine ⟨_, rfl, fun r hr => ?_⟩
    rw [← getElem!_pos] at ha h2
    rw [hb, Array.set_val_eq, rowBit_set _ _ _ (by scalar_tac), h1 r hr, h3 r hr, ha, h2]
    exact (G r hr).step (H r hr) (by omega) ((Nat.pow_dvd_pow 2 hi).trans hd)
  · rintro it it' ⟨C', y⟩ e G
    simpa [vole.convert_vector_loop0_loop0.body, e] using G

theorem convert_vector_spec (hN : N.val ≤ 16) (seeds : Slice K) (b : Bytes 16#usize) (iv : BitVec 128) (h : Enc b.val iv) (t : U32)
    (d : Nat) (hd : d ≤ 11) (hs : seeds.length = 2 ^ d) (f : Nat → Nat → Bool)
    (hf : ∀ r, ∀ j < 2 ^ d, f r j = (Faest.aes 128 (seeds.val.getD j 0).val (ivAdd iv t.val (r / 128))).getLsbD (r % 128)) :
    vole.convert_vector N seeds b t ⦃ (S : Std.Array (Std.Array K N) 12#usize) (C : Std.Array (Std.Array K N) 12#usize) =>
      ∀ r < 128 * N.val, rowBit S.val r d = parity (2 ^ d) (f r) ∧ ∀ c < d, rowBit C.val r c = col (f r) c (2 ^ d) ⦄ := by
  have hp : 2 ^ d ≤ 2 ^ 11 := Nat.pow_le_pow_right (by omega) hd
  simp only [vole.convert_vector, gf128.Gf128.ZERO, bind_tc_ok]
  refine index_loop _ (fun j (s : Std.Array (Std.Array K N) 12#usize × Std.Array (Std.Array K N) 12#usize) =>
    ∀ r < 128 * N.val, Levels (f r) j (rowBit s.1.val r) (rowBit s.2.val r)) _ _ _ _ (by simp) (fun r hr c hc => ?_) ?_ ?_
  · have : r / 128 < N.val := by omega
    simp [col, top, rowBit, blockBit, hc, this, -List.reduceReplicate]
  · rintro j it it' ⟨S, C⟩ hj e H
    simp only [vole.convert_vector_loop0.body, e, bind_tc_ok, core.num.Usize.trailing_zeros, Std.lift]
    step as ⟨g, hg⟩
    step with prg_spec (iv := iv) as ⟨x, hx⟩
    step as ⟨n, hn⟩
    have hn' : n.val ≤ 2 ^ 11 := by scalar_tac
    obtain ⟨h1, h2⟩ := lowest (x := n.val) (by omega) n.hBounds
    generalize hz : List.findIdx _ _ = z
    have hz' : z < 12 := (Nat.pow_lt_pow_iff_right (show 1 < 2 by omega)).1 (hz ▸ (Nat.le_of_dvd (by omega) h1).trans_lt (by omega))
    generalize hk : UScalar.cast _ _ = k
    have hk : k.val = z := by
      rw [← hk, UScalar.cast_val_eq, show UScalar.val _ = z % 2 ^ 32 from rfl, Nat.mod_eq_of_lt (show z < _ by omega)]
      exact Nat.mod_eq_of_lt (by scalar_tac)
    rw [UScalarTy.Usize_numBits_eq, hz, ← hk, hn] at h1 h2
    step with carry_spec (f := f) (j := j.val) as ⟨C', y, G⟩
    · intro r hr
      have : r / 128 < N.val := by omega
      simp [blockBit, hx, tab, this, hf r j.val (by scalar_tac), hg, show j.val < seeds.val.length from hj]
    step as ⟨S', hS⟩
    refine ⟨_, rfl, fun r hr => ?_⟩
    rw [hS, Array.set_val_eq, rowBit_set _ _ _ (by scalar_tac)]
    exact (G r hr).stop (H r hr) h1 h2
  · rintro it it' ⟨S, C⟩ e H
    simp only [vole.convert_vector_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, fun r hr => Levels.all (hs ▸ H r hr) (by omega)⟩

theorem vec_extend_spec {T : Type} (c : core.clone.Clone T) (v : alloc.vec.Vec T) (s : Slice T)
    (hc : ∀ x ∈ s.val, c.clone x = ok x) (h : v.val.length + s.val.length ≤ Usize.max) :
    alloc.vec.Vec.extend_from_slice c v s ⦃ r => r.val = v.val ++ s.val ⦄ := by
  obtain ⟨s', e, rfl⟩ := spec_imp_exists (Slice.clone_spec hc)
  unfold alloc.vec.Vec.extend_from_slice
  rw [dif_pos h]
  split <;> rename_i e' <;> simp [e] at e'
  simp [e']

theorem getD_flatMap {α : Type} [Inhabited α] (g : α → Bits) {n : Nat} (hg : ∀ a, (g a).length = n) (l : List α) {k r : Nat}
    (hk : k < l.length) (hr : r < n) : (l.flatMap g).getD (n * k + r) false = (g l[k]!).getD r false := by
  induction l generalizing k with
  | nil => cases hk
  | cons a l ih =>
    cases k with
    | zero => simp [List.getElem?_append_left, hg, hr]
    | succ k => simpa [List.getElem?_append_right, hg, Nat.mul_succ, Nat.add_right_comm _ n] using ih (Nat.lt_of_succ_lt_succ hk)

theorem matrix_spec (hN : N.val ≤ 16) (rows : Slice (Std.Array K N)) (hl : rows.length ≤ 128) :
    vole.matrix rows ⦃ M => Is M rows.length (128 * N.val) fun k r => rowBit rows.val r k ⦄ := by
  have size (v : List U8) (k : Nat) (hk : k ≤ rows.length) (h : bits v = (rows.val.take k).flatMap (bitsK ·.val)) :
      v.length = k * (16 * N.val) := by
    have := congrArg List.length h
    simp [List.length_flatMap, Nat.min_eq_left hk] at this
    grind
  have inner (v : alloc.vec.Vec U8) (k : Usize) (hk : k.val < rows.length) (hv : v.val.length ≤ 2 ^ 20) :
      vole.matrix_loop0_loop0 ⟨0#usize, N⟩ rows v k ⦃ w => bits w.val = bits v.val ++ bitsK (rows.val[k.val]).val ⦄ := by
    refine index_loop _ (fun i (w : alloc.vec.Vec U8) => bits w.val = bits v.val ++ bitsK ((rows.val[k.val]).val.take i)) _ _ _ _
      (by simp) (by simp [bitsK]) ?_ ?_
    · intro i it it' w hi e hw
      have := congrArg List.length hw
      simp only [vole.matrix_loop0_loop0.body, e, bind_tc_ok, Std.lift]
      step as ⟨a, ha⟩; step as ⟨g, hg⟩; step as ⟨x, hx⟩
      step with vec_extend_spec as ⟨u, hu⟩
      · simp at this; scalar_tac
      refine ⟨_, rfl, ?_⟩
      subst ha
      rw [List.take_succ_eq_append_getElem (by scalar_tac), ← hg, hu, bits_append, hw]
      simp [bitsK, hx]
    · intro it it' w e hw
      rw [List.take_of_length_le (by simp)] at hw
      simpa [vole.matrix_loop0_loop0.body, e] using hw
  have outer (n : Usize) : vole.matrix_loop0 ⟨0#usize, rows.len⟩ rows (.with_capacity _ n) ⦃ w =>
      bits w.val = (rows.val.take rows.length).flatMap (bitsK ·.val) ⦄ := by
    refine index_loop _ (fun k (w : alloc.vec.Vec U8) => bits w.val = (rows.val.take k).flatMap (bitsK ·.val)) _ _ _ _
      (by simp) (by simp [alloc.vec.Vec.with_capacity]) ?_ ?_
    · intro k it it' w hk e hw
      have : w.val.length ≤ 128 * (16 * 16) := size _ _ (by scalar_tac) hw ▸ Nat.mul_le_mul (by scalar_tac) (by omega)
      simp only [vole.matrix_loop0.body, e, bind_tc_ok]
      step with inner as ⟨u, hu⟩
      exact ⟨_, rfl, by rw [List.take_succ_eq_append_getElem (by scalar_tac), hu, hw, List.flatMap_append, List.flatMap_singleton]⟩
    · intro it it' w e hw
      simpa [vole.matrix_loop0.body, e] using hw
  simp only [vole.matrix]
  step as ⟨i, hi⟩
  step as ⟨_, _⟩
  · exact (Nat.mul_le_mul (show _ ≤ 256 by omega) hl).trans (by scalar_tac)
  step with outer as ⟨w, hw⟩
  step as ⟨n, hn⟩
  have e : (n.val + 7) / 8 = 16 * N.val := by omega
  refine spec_mono (matrix_from_bytes_spec _ _ _ (by simpa [e, alloc.vec.Vec.deref] using size _ _ le_rfl hw)) fun M hM =>
    hn ▸ hM.congr fun k hk r hr => ?_
  rw [e, show (w.deref).val = w.val by simp [alloc.vec.Vec.deref], hw, List.take_length, show 8 * (16 * N.val) = N.val * 128 by omega,
    getD_flatMap _ (by simp) _ hk (by omega), ← Nat.div_add_mod r 128, bitsK, getD_flatMap _ (by simp) _ (by simp; omega) (by omega),
    toBits_getD, Nat.div_add_mod]
  rfl

theorem convert_blocks_spec (hN : N.val = E.blocks) (seeds : Slice K) (hs : seeds.length = E.P.L) (b : Bytes 16#usize) (iv : BitVec 128)
    (h : Enc b.val iv) : vole.convert_blocks N E.p seeds b ⦃ (sums : BitMatrix) (columns : BitMatrix) =>
      Is sums E.tau (128 * E.blocks) (fun i r => parity (E.P.N i) fun j => streamBit E seeds.val iv i j r) ∧
      Is columns E.P.nD (128 * E.blocks) fun c r => col (streamBit E seeds.val iv (E.P.blk c) · r) (c - E.P.lo (E.P.blk c))
        (E.P.N (E.P.blk c)) ⦄ := by
  have hz := E.sizes
  have hb : N.val ≤ 16 := by rw [hN, Env.blocks]; split <;> omega
  have ht := E.p_tau
  have run (m n : Usize) : vole.convert_blocks_loop ⟨0#usize, E.p.tau⟩ E.p.id E.p.even_mansour E.p.ell E.p.tau E.p.w_grind E.p.t_open
      seeds b (.with_capacity _ m) (.with_capacity _ n) ⦃ (S : alloc.vec.Vec (Std.Array K N)) (C : alloc.vec.Vec (Std.Array K N)) =>
        S.val.length = E.tau ∧ C.val.length = E.P.lo E.tau ∧ ∀ r < 128 * N.val,
        (∀ i < E.tau, rowBit S.val r i = parity (E.P.N i) fun j => streamBit E seeds.val iv i j r) ∧
        ∀ i < E.tau, ∀ c < E.P.d i, rowBit C.val r (E.P.lo i + c) = col (streamBit E seeds.val iv i · r) c (E.P.N i) ⦄ := by
    refine index_loop _ (fun k (s : alloc.vec.Vec (Std.Array K N) × alloc.vec.Vec (Std.Array K N)) =>
        s.1.val.length = k ∧ s.2.val.length = E.P.lo k ∧ ∀ r < 128 * N.val,
        (∀ i < k, rowBit s.1.val r i = parity (E.P.N i) fun j => streamBit E seeds.val iv i j r) ∧
        ∀ i < k, ∀ c < E.P.d i, rowBit s.2.val r (E.P.lo i + c) = col (streamBit E seeds.val iv i · r) c (E.P.N i)) _ _ _ _
      (by simp) (by simp [alloc.vec.Vec.with_capacity, Params.lo_zero]) ?_ ?_
    · rintro i it it' ⟨S, C⟩ hi e ⟨h1, h2, h3⟩
      dsimp only at h1 h2 h3
      have f1 := E.first_succ i.val
      have f2 := E.first_tau ▸ E.first_mono (show i.val + 1 ≤ E.tau by omega)
      have f3 := E.P.d_le_d0 i.val
      have f4 := Params.lo_add_d_le E.ok (show i.val < E.tau by omega)
      simp only [vole.convert_blocks_loop.body, e, bind_tc_ok, tree.stream_tweak, Std.lift]
      step with leaf_index_spec E as ⟨x, hx⟩
      step as ⟨i', hi'⟩
      step with leaf_index_spec E as ⟨y, hy⟩
      rw [hi'] at hy
      step as ⟨s, s1, s2⟩
      step as ⟨u, hu, _⟩
      step as ⟨t, ht⟩
      have ht : t.val = i.val + 2 ^ 31 := by scalar_tac
      step with convert_vector_spec (iv := iv) (d := E.P.d i.val) (f := fun r j => streamBit E seeds.val iv i.val j r) as ⟨T, H, G⟩
      · rw [s2, hx, hy, f1]; simp [Params.N]
      · intro r j hj
        simp [streamBit, ht, s1, List.slice, hx, hy, f1, Params.N, hj]
      step with depth_spec E as ⟨d, hd⟩
      step as ⟨a, ha⟩
      step as ⟨S', hS⟩
      step as ⟨c, c1, c2⟩
      step with vec_extend_spec as ⟨C', hC⟩
      · exact fun a _ => by
          obtain ⟨_, e, rfl⟩ := spec_imp_exists (core.array.CloneArray.clone_spec gf128.Gf128.Insts.CoreCloneClone a fun _ _ => rfl)
          exact e
      have c2 : c.val.length = E.P.d i.val := by scalar_tac
      rw [← getElem!_pos, hd] at ha
      refine ⟨_, rfl, by simp [hS, h1], by simp [hC, h2, c2, Params.lo_succ E.ok], fun r hr => ⟨fun k hk => ?_, fun k hk j hj => ?_⟩⟩ <;>
        obtain hk | rfl := Nat.lt_succ_iff_lt_or_eq.1 hk
      · rw [← (h3 r hr).1 k hk]; simp [rowBit, hS, h1, hk, List.getElem?_append_left]
      · refine .trans ?_ (G r hr).1; simp [rowBit, hS, ← h1, ha]
      · have := Params.lo_add_le E.ok hk
        rw [← (h3 r hr).2 k hk j hj]; simp [rowBit, hC, List.getElem?_append_left (show E.P.lo k + j < C.val.length by omega)]
      · refine .trans ?_ ((G r hr).2 j hj)
        simp only [rowBit, hC, ← h2, c1, hd, List.slice, List.getElem!_eq_getElem?_getD, List.getElem?_append_right (Nat.le_add_right ..),
          Nat.add_sub_cancel_left, List.drop_zero, Nat.sub_zero, List.getElem?_take_of_lt hj, Array.val_to_slice]
    · rintro it it' ⟨S, C⟩ e H
      simp only [vole.convert_blocks_loop.body, e, bind_tc_ok, ← ht]
      exact (spec_ok _).2 ⟨_, rfl, H⟩
  simp only [vole.convert_blocks]
  step with stream_bits_spec as ⟨l, hl⟩
  step; step
  step with n_delta_spec
  step with run as ⟨S, C, h1, h2, h3⟩
  have h2 := h2.trans (Params.lo_tau E.ok)
  have e (v : alloc.vec.Vec (Std.Array K N)) : v.deref.val = v.val := by simp [alloc.vec.Vec.deref]
  step with matrix_spec as ⟨M, hM⟩
  step with matrix_spec as ⟨M', hM'⟩
  rw [Slice.length, e, hN] at hM hM'
  rw [hN] at h3
  refine ⟨h1 ▸ hM.congr fun i hi r hr => (h3 r hr).1 i (h1 ▸ hi), h2 ▸ hM'.congr fun c hc r hr => ?_⟩
  rw [← (h3 r hr).2 _ (Params.blk_lt E.ok (h2 ▸ hc)) _ (Params.sub_lo_blk_lt E.ok c), Nat.add_sub_cancel' (Params.lo_blk_le E.ok c)]

end blocks

theorem convert_spec (seeds : Slice K) (hs : seeds.length = E.P.L) (b : Bytes 16#usize) (iv : BitVec 128) (h : Enc b.val iv) :
    vole.convert E.p seeds b ⦃ (sums : BitMatrix) (columns : BitMatrix) =>
      Is sums E.tau (128 * E.blocks) (fun i r => parity (E.P.N i) fun j => streamBit E seeds.val iv i j r) ∧
      Is columns E.P.nD (128 * E.blocks) fun c r => parity (E.P.N (E.P.blk c)) fun j =>
        j.testBit (c - E.P.lo (E.P.blk c)) && streamBit E seeds.val iv (E.P.blk c) j r ⦄ := by
  rw [vole.convert, E.p_em]
  split <;> exact convert_blocks_spec E (by simp [Env.blocks, *]) seeds hs b iv h

end FaestRefine
