import Refine.PingoHelped.Proof.Dealt.Hashes
/-! # Commitments, pads and opened sums at cells of 10 or 11 bits -/
noncomputable section
namespace Refine.PingoHelped.Dealt
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical glaze_helped Refine.Pingo
open pingo (Abort)
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open Glaze (Runs)
open dealt

theorem number_append (x y : Bytes) : number (x ++ y) = number x + 2 ^ (8 * x.length) * number y := by
  induction x with
  | nil => simp [number]
  | cons a x ih => rw [List.cons_append, number_cons, number_cons, ih, List.length_cons, Nat.mul_succ, pow_add]; ring
/-- A field that lies in the first j bytes. -/
theorem field_take (b : Bytes) (j a c : ℕ) (hj : j ≤ b.length) (h : a + c ≤ 8 * j) :
    number (b.take j) / 2 ^ a % 2 ^ c = number b / 2 ^ a % 2 ^ c := by
  conv_rhs => rw [← List.take_append_drop j b, number_append, List.length_take, min_eq_left hj]
  obtain ⟨d, e⟩ := Nat.exists_eq_add_of_le h
  rw [e, show 2 ^ (a + c + d) * number (b.drop j) = 2 ^ a * (2 ^ c * (2 ^ d * number (b.drop j))) by ring,
    Nat.add_mul_div_left _ _ (by positivity), Nat.add_mul_mod_self_left]

theorem cell_pads_loop (hw : Words64) (c : U32) (hc : 8 ≤ c.val ∧ c.val ≤ 16) (v : alloc.vec.Vec U8) (pad : alloc.vec.Vec U32) (h0 : pad.val = [])
    (hv : v.length < 2 ^ 40) : dealt.names.commit_loop ⟨0#usize, v.len⟩ c v pad 0#u32 0#u32 ⦃ r =>
      nats r.val = (List.range (8 * v.length / c.val)).map fun x => number (bytes v.val) / 2 ^ (c.val * x) % 2 ^ c.val ⦄ := by
  have m := hw.max
  have nb : UScalarTy.U32.numBits = 32 := rfl
  have sz : U32.size = 2 ^ 32 := by simp [U32.size, U32.numBits]
  unfold dealt.names.commit_loop
  refine index_loop _ (fun j (s : alloc.vec.Vec U32 × U32 × U32) => c.val * s.1.length + s.2.2.val = 8 * j ∧ s.2.2.val < c.val ∧
    s.2.1.val = number ((bytes v.val).take j) / 2 ^ (c.val * s.1.length) ∧
    nats s.1.val = (List.range s.1.length).map fun x => number (bytes v.val) / 2 ^ (c.val * x) % 2 ^ c.val) _ _ _ _ (by simp)
    ⟨by simp [h0], by simp; omega, by simp [number], by simp [h0, nats]⟩ ?_ ?_
  · rintro i it it' ⟨q, held, count⟩ hi e ⟨h1, h2, h3, h4⟩
    dsimp only at h1 h2 h3 h4
    have hi : i.val < v.val.length := by simpa using hi
    have lq : q.val.length ≤ i.val := by
      have : 8 * q.val.length ≤ c.val * q.val.length := Nat.mul_le_mul_right _ hc.1
      simp only [alloc.vec.Vec.length] at h1; omega
    simp only [dealt.names.commit_loop.body, e, bind_tc_ok, lift]
    step as ⟨a, ha⟩
    step as ⟨s, hs, _⟩
    have b8 : a.val < 2 ^ 8 := a.hBounds
    have p1 : 2 ^ count.val ≤ 2 ^ 15 := Nat.pow_le_pow_right (by norm_num) (by omega)
    have vs : s.val = a.val * 2 ^ count.val := by
      rw [hs, show (UScalar.cast .U32 a).val = a.val by simp, Nat.shiftLeft_eq, sz]
      exact Nat.mod_eq_of_lt (by nlinarith)
    have lt := number_lt ((bytes v.val).take i.val)
    rw [List.length_take, min_eq_left (by simpa using hi.le), show 256 ^ i.val = 2 ^ (c.val * q.length) * 2 ^ count.val by
      rw [← pow_add, h1, pow_mul]; norm_num] at lt
    have hl : held.val < 2 ^ count.val := by rw [h3]; exact Nat.div_lt_of_lt_mul lt
    have vh : (held ||| s).val = number ((bytes v.val).take (i.val + 1)) / 2 ^ (c.val * q.length) := by
      rw [Scalar.or_high hl vs, List.take_succ_eq_append_getElem (by simpa using hi), Nm.number_snoc, List.length_take,
        min_eq_left (by simpa using hi.le), ← h1, pow_add, h3, Nat.mul_left_comm, Nat.add_mul_div_left _ _ (by positivity)]
      simp [bytes, ha]
    step as ⟨k, hk⟩
    split
    · rename_i ge
      have ge : c.val ≤ k.val := ge
      step as ⟨o, ho, _⟩
      have p2 : 2 ^ c.val ≤ 2 ^ 16 := Nat.pow_le_pow_right (by norm_num) hc.2
      have vo : o.val = 2 ^ c.val := by rw [ho, Nat.shiftLeft_eq, sz]; simp; omega
      have : 0 < 2 ^ c.val := by positivity
      step as ⟨u, hu⟩
      step as ⟨q', hq⟩
      step as ⟨h', hh⟩
      step as ⟨k', hk'⟩
      have lq' : q'.length = q.length + 1 := by simp [hq]
      refine ⟨_, rfl, by rw [lq', Nat.mul_succ]; dsimp only; omega, by dsimp only; omega, ?_, ?_⟩
      · dsimp only
        rw [hh, vh, lq', Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, ← pow_add, Nat.mul_succ]
      · dsimp only
        rw [lq', List.range_succ, List.map_append, ← h4, hq, nats_append]
        congr 1
        simp only [nats, List.map_cons, List.map_nil, List.cons.injEq, and_true]
        rw [Scalar.and_low (k := c.val) (by rw [hu, vo]), vh, field_take _ _ _ _ (by simpa using hi) (by omega)]
    · rename_i ge
      have ge : ¬ c.val ≤ k.val := ge
      exact (spec_ok _).2 ⟨_, rfl, by dsimp only; omega, by dsimp only; omega, vh, h4⟩
  · rintro it it' ⟨q, held, count⟩ e ⟨h1, h2, -, h4⟩
    dsimp only at h1 h2 h4
    simp only [dealt.names.commit_loop.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [h4, show 8 * v.length / c.val = q.length from ?_]
    rw [show v.length = v.len.val by simp, ← h1, Nat.mul_add_div (by omega), Nat.div_eq_of_lt h2]; rfl

variable {g : key.Group} {ℓ : pingo.engine.Layout} {G : Group}
theorem IsGroup.facts (h : IsGroup g G) : g.d.row.t = 25#usize ∧ g.d.row.n = 25#usize ∧ g.d.row.f = 12#usize ∧
    (G.cell = 10 ∧ G.row.Bt = 280166 ∨ G.cell = 11 ∧ G.row.Bt = 260197) ∧ G.row.v0 ≤ G.row.v1 ∧ G.row.v1 < 2 ^ 13 := by
  obtain ⟨r, -, -, -, l, hl, e1, e2⟩ := h.row
  have : ∀ l ∈ dealtLines, l.base.T = 25 ∧ l.base.N = 25 ∧ l.base.f = 12 ∧
    (l.cell = 10 ∧ l.base.Bt = 280166 ∨ l.cell = 11 ∧ l.base.Bt = 260197) ∧ l.base.v0 ≤ l.base.v1 ∧ l.base.v1 < 2 ^ 13 := by decide +kernel
  obtain ⟨a, b, c, d⟩ := this l hl
  rw [e1] at a b c d; rw [e2] at d
  exact ⟨UScalar.eq_of_val_eq (r.T.trans a), UScalar.eq_of_val_eq (r.N.trans b), UScalar.eq_of_val_eq (r.f.trans c), d⟩
theorem IsGroup.cell (h : IsGroup g G) : g.plan.row.cell.val = G.cell ∧ (G.cell = 10 ∨ G.cell = 11) :=
  ⟨h.row.2.2.1, h.facts.2.2.2.1.imp And.left And.left⟩

variable (hw : Words64) (hg : IsGroup g G) (hl : IsLayout ℓ G)
include hw hg hl
theorem cells_len_is : dealt.names.cells_len g ℓ ⦃ r => r.val = G.cellsLength ⦄ := by
  have m := hw.max
  obtain ⟨c1, c2⟩ := hg.cell
  obtain ⟨l1, l2, l3, l4, -⟩ := hl
  unfold dealt.names.cells_len rows.Plan.impl.row
  step with Nm.cells_val as ⟨a, ha⟩
  step as ⟨b, hb⟩
  rw [ha, l2] at hb
  simp only [lift, bind_tc_ok]
  have vc : (UScalar.cast .Usize g.plan.row.cell).val = G.cell := by rw [← c1]; simp
  have : b.val * G.cell ≤ 2 ^ 16 * 1536 * 11 := Nat.mul_le_mul (by omega) (by omega)
  step as ⟨d, hd⟩
  step as ⟨e, he⟩
  rw [vc] at hd
  unfold Group.cellsLength
  rcases c2 with c | c <;> rw [c] at hd ⊢ <;> omega
theorem commit_is (nm : Slice U8) (sd) (hn : Short nm) : dealt.names.commit g ℓ nm sd ⦃ cm pad => bytes cm.val = commitment (bytes nm.val) (bytes sd.val) ∧
    nats pad.val = (List.range (1536 * G.size)).map (G.pad (bytes nm.val) (bytes sd.val)) ⦄ := by
  have m := hw.max
  obtain ⟨c1, c2⟩ := hg.cell
  have hl' := hl
  obtain ⟨l1, l2, l3, l4, -⟩ := hl'
  unfold dealt.names.commit rows.Plan.impl.row
  simp only [lift, bind_tc_ok]
  refine spec_bind ((laws hw).xof _ _ (named "pingo/commit" (by simp)) _ (by simp; scalar_tac)) fun s hs => ?_
  simp only [parts, to_slice_val, Array.make, List.map_cons, List.map_nil, Array.from_val] at hs
  unfold commitment Group.pad digest
  generalize stream cshake "pingo/commit" _ = f at hs ⊢
  step with cells_len_is hw hg hl as ⟨b, hb⟩
  refine spec_bind (alloc.vec.from_elem_spec _ _ b rfl) fun v ⟨_, lv⟩ => ?_
  simp only [Array.to_slice_mut, alloc.vec.Vec.deref_mut]
  step with Mldsa.squeeze_spec s _ hs as ⟨s1, y, y1, y2, y3⟩
  have l64 : (Array.repeat 64#usize 0#u8).to_slice.val.length = 64 := by simp
  rw [l64] at y1 y2 y3
  step with Mldsa.squeeze_spec s1 _ y3 as ⟨s2, z, z1, z2, z3⟩
  have lz : v.slice.val.length = G.cellsLength := by rw [← hb]; exact lv
  rw [lz] at z1 z2
  step with Nm.cells_val as ⟨c, hc⟩
  step as ⟨d, hd⟩
  have lz' : (⟨z⟩ : alloc.vec.Vec U8).length = G.cellsLength := z1
  have bd : G.cellsLength < 2 ^ 40 := by unfold Group.cellsLength; rcases c2 with c | c <;> rw [c] <;> omega
  step with cell_pads_loop hw g.plan.row.cell (by omega) ⟨z⟩ (alloc.vec.Vec.with_capacity U32 d) rfl (by omega) as ⟨pad, hp⟩
  step with wipe_u8 ⟨z⟩
  refine ⟨by rw [← y2]; simp [Array.from_slice, y1], ?_⟩
  rw [hp, lz', vec_mk_val, z2, c1, show 8 * G.cellsLength / G.cell = 1536 * G.size from ?_]
  unfold Group.cellsLength; rcases c2 with c | c <;> rw [c] <;> omega

omit hw hl in
theorem less_is (cells : Slice U32) (pad : alloc.vec.Vec U32) (h : cells.length ≤ pad.length) :
    dealt.names.unpad_loop ⟨0#usize, cells.len⟩ g cells pad ⦃ r => r.length = cells.length ∧ ∀ x < cells.length,
      ((r.val[x]!).val : ℤ) = ((cells.val[x]!).val - (pad.val[x]!).val) % 2 ^ G.cell ⦄ := by
  obtain ⟨c1, c2⟩ := hg.cell
  have nb : UScalarTy.U32.numBits = 32 := rfl
  have sz : U32.size = 2 ^ 32 := by simp [U32.size, U32.numBits]
  unfold dealt.names.unpad_loop
  refine index_loop _ (fun j (r : Slice U32) => r.length = cells.length ∧ (∀ x, j ≤ x → r.val[x]! = cells.val[x]!) ∧
    ∀ x < j, ((r.val[x]!).val : ℤ) = ((cells.val[x]!).val - (pad.val[x]!).val) % 2 ^ G.cell) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro i it it' r hi e ⟨r1, r2, r3⟩
    have hi : i.val < cells.val.length := by simpa using hi
    simp only [dealt.names.unpad_loop.body, rows.Plan.impl.row, e, bind_tc_ok, lift]
    step as ⟨a, ha⟩
    step as ⟨b, hb⟩
    have : g.plan.row.cell.val < 32 := by omega
    step as ⟨o, ho, _⟩
    have vo : o.val = 2 ^ G.cell := by rw [ho, Nat.shiftLeft_eq, sz, c1]; rcases c2 with c | c <;> rw [c] <;> rfl
    have : 0 < 2 ^ G.cell := by positivity
    step as ⟨u, hu⟩
    step as ⟨w, hw⟩
    refine ⟨_, rfl, by simp [hw, r1], fun x hx => ?_, fun x hx => ?_⟩
    · rw [hw, Slice.set_val_eq, Nm.bang_set _ _ _ _ (by scalar_tac), if_neg (by omega)]; exact r2 x (by omega)
    · rw [hw, Slice.set_val_eq, Nm.bang_set _ _ _ _ (by scalar_tac)]
      split_ifs with c
      · subst c
        rw [Scalar.and_low (k := G.cell) (by rw [hu, vo]), ← r2 _ le_rfl, ← Nm.bang_eq _ _ (by scalar_tac), ← Nm.bang_eq _ _ (by scalar_tac),
          ← ha, ← hb, core.num.U32.wrapping_sub_val_eq, Scalar.size_eq]
        have b32 : b.val < 2 ^ 32 := b.hBounds
        show ((((a.val + (2 ^ 32 - b.val)) % 2 ^ 32 % 2 ^ G.cell : ℕ)) : ℤ) = _
        rcases c2 with c | c <;> rw [c] <;> omega
      · exact r3 x (by omega)
  · intro it it' r e ⟨r1, _, r3⟩
    simp only [dealt.names.unpad_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨r, rfl, r1, by simpa using r3⟩
theorem unpad_is (nm : Slice U8) (sd) (cm : Slice U8) (cells : Slice U32) (hn : Short nm) (h : cells.length = 1536 * G.size) :
    dealt.names.unpad g ℓ nm sd cm cells ⦃ b r => (b = true ↔ commitment (bytes nm.val) (bytes sd.val) = bytes cm.val) ∧ r.length = cells.length ∧
      ∀ x < cells.length, ((r.val[x]!).val : ℤ) = ((cells.val[x]!).val - G.pad (bytes nm.val) (bytes sd.val) x) % 2 ^ G.cell ⦄ := by
  unfold dealt.names.unpad
  step with commit_is hw hg hl nm sd hn as ⟨c, pad, g1, g2⟩
  have lp : pad.val.length = 1536 * G.size := by simpa using congrArg List.length g2
  step with less_is hg cells pad (by scalar_tac) as ⟨r, r1, r2⟩
  rw [Nm.full_index, bind_tc_ok]
  have : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFullSlice U8) cm () = ok cm := rfl
  rw [this, bind_tc_ok, slice_eq, bind_tc_ok]
  refine (spec_ok _).2 ⟨by rw [← g1, bytes_inj]; simp, r1, fun x hx => ?_⟩
  have := congrArg (·[x]!) g2
  simp only [nats] at this
  rw [getElem!_pos _ _ (by simpa [lp, ← h] using hx), getElem!_pos _ _ (by simpa [← h] using hx), List.getElem_map, List.getElem_map,
    List.getElem_range, Nm.bang_eq] at this
  rw [r2 x hx, this]
omit hw hg hl in
theorem rows_is (cells : alloc.vec.Vec U32) (out : alloc.vec.Vec (Std.Array U16 256#usize)) (h : cells.length = out.length * 256)
    (hc : ∀ x < cells.length, (cells.val[x]!).val < 2 ^ 16) : dealt.names.open_loop1 ⟨0#usize, cells.len⟩ cells out ⦃ r =>
      r.val.flatMap (nats ·.val) = (List.range cells.length).map fun x => (cells.val[x]!).val ⦄ := by
  unfold dealt.names.open_loop1
  refine index_loop _ (fun j (r : alloc.vec.Vec (Std.Array U16 256#usize)) => r.length = out.length ∧
    ∀ x < j, ((r.val[x / 256]!).val[x % 256]!).val = (cells.val[x]!).val) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro i it it' r hi e ⟨r1, r2⟩
    have hi : i.val < cells.val.length := by simpa using hi
    simp only [dealt.names.open_loop1.body, e, bind_tc_ok, lift]
    step as ⟨a, ha⟩
    step as ⟨b, hb⟩
    step as ⟨u, put, hu, hp⟩
    step as ⟨c, hc'⟩
    step as ⟨v, hv⟩
    refine ⟨_, rfl, by simp [hp, r1], fun x hx => ?_⟩
    rw [hp, alloc.vec.Vec.set_val_eq, Nm.bang_set _ _ _ _ (by scalar_tac)]
    split_ifs with c1
    · rw [hv, Mldsa.set_get _ _ _ _ (by scalar_tac)]
      split_ifs with c2
      · have : x = i.val := by omega
        have := hc i.val hi
        rw [← Nm.bang_eq _ _ hi, ← ha] at this
        subst_vars
        rw [UScalar.cast_val_eq, ← Nm.bang_eq _ _ hi]
        exact Nat.mod_eq_of_lt this
      · rw [hu, Nm.bang_eq, ← c1]; exact r2 x (by omega)
    · exact r2 x (by omega)
  · intro it it' r e ⟨r1, r2⟩
    simp only [dealt.names.open_loop1.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨r, rfl, ?_⟩
    have l : r.val.length * 256 = cells.length := by rw [h, ← r1]
    rw [← l]
    exact Nm.flat_rows _ _ (by simpa [l] using r2)

theorem open_is (pid b) (cms padded : Slice U8) (sds : Slice (Std.Array U8 48#usize)) (hc : 64 * sds.length ≤ cms.length) :
    dealt.names.open g ℓ pid b cms padded sds ⦃ r => Res (fun a y => a.val.flatMap (nats ·.val) = y) r
      (G.opened (bytes pid.val) b.val (bytes cms.val) (bytes padded.val) (sds.val.map (bytes ·.val))) ⦄ := by
  have m := hw.max
  obtain ⟨c1, c2⟩ := hg.cell
  have hl' := hl
  obtain ⟨l1, l2, l3, l4, -⟩ := hl'
  unfold dealt.names.open Group.opened Group.cellWidths rows.Plan.impl.row
  simp only [bind_tc_ok]
  step with Nm.cells_val as ⟨j, hj⟩
  step as ⟨k, hk⟩
  have vk : k.val = 1536 * G.size := by rw [hk, hj, l2]; omega
  rw [← vk]
  refine spec_bind ((packs hw g.plan.row.cell (by omega) (by omega)).2 padded k (by scalar_tac)) fun r hr => ?_
  rw [c1] at hr
  rcases eg : getBits (List.replicate k.val G.cell) (bytes padded.val) with _ | y <;> rw [eg] at hr <;>
    rcases r with v | err <;> simp only [Res, formed, Option.elim] at hr
  · subst hr
    simp only [branch_err, bind_tc_ok, residual_err]
    exact (spec_ok _).2 rfl
  have ey : y.length = k.val ∧ ∀ x < k.val, y[x]! < 2 ^ G.cell := by
    obtain ⟨a1, a2, -⟩ := (oneForm _ _).1 y |>.1 eg
    rw [List.length_replicate] at a1 a2
    exact ⟨a1, fun x hx => by simpa [hx] using a2 x hx⟩
  have lv : v.length = k.val := by rw [← ey.1, ← hr]; simp
  have vy : ∀ x < k.val, (v.val[x]!).val = y[x]! := fun x hx' => by
    rw [← hr, getElem!_pos v.val _ (by scalar_tac), getElem!_pos _ _ (by simp; scalar_tac)]; simp [nats]
  simp only [branch_ok, bind_tc_ok, formed, Option.elim, List.length_map]
  set nm := fun a : ℕ => input (bytes pid.val) [b.val, a]
  set sd := fun a : ℕ => (sds.val.map (bytes ·.val))[a]!
  refine spec_bind (Pₘ := fun (c : alloc.vec.Vec U32 × Bool) => (c.2 = true ↔ ∀ a' < sds.length, commitment (nm a') (sd a') = ((bytes cms.val).drop (64 * a')).take 64) ∧
    c.1.length = k.val ∧ ∀ x < k.val, ((c.1.val[x]!).val : ℤ) = ((y[x]! : ℕ) - ∑ a' ∈ Finset.range sds.length, (G.pad (nm a') (sd a') x : ℤ)) % 2 ^ G.cell) ?_ ?_
  · unfold dealt.names.open_loop0
    refine index_loop _ (fun a (c : alloc.vec.Vec U32 × Bool) => (c.2 = true ↔ ∀ a' < a, commitment (nm a') (sd a') = ((bytes cms.val).drop (64 * a')).take 64) ∧
      c.1.length = k.val ∧ ∀ x < k.val, ((c.1.val[x]!).val : ℤ) = ((y[x]! : ℕ) - ∑ a' ∈ Finset.range a, (G.pad (nm a') (sd a') x : ℤ)) % 2 ^ G.cell) _ _ _ _
      (by simp) ⟨by simp, lv, fun x hx' => ?_⟩ ?_ ?_
    · have := ey.2 x hx'
      rw [vy x hx', show (0#usize).val = 0 from rfl, Finset.sum_range_zero, sub_zero, Int.emod_eq_of_lt (by positivity) (by exact_mod_cast this)]
    · rintro a it it' ⟨c, fine⟩ ha e ⟨d1, d2, d3⟩
      have ha : a.val < sds.val.length := by simpa using ha
      simp only [dealt.names.open_loop0.body, e, bind_tc_ok, lift]
      refine spec_bind (input_spec hw pid _ (by simp)) fun u hu => ?_
      have eu : bytes u.val = nm a.val := by rw [hu]; simp [nm, nats]
      have lu : u.val.length = 68 := by simpa [nm, input, two] using congrArg List.length eu
      step as ⟨s, hs'⟩
      have es : bytes s.val = sd a.val := by
        rw [hs']; simp only [sd]; rw [getElem!_pos _ _ (by simp; scalar_tac)]; simp
      step as ⟨i1, h1⟩
      step as ⟨i2, h2⟩
      step as ⟨i3, h3⟩
      step as ⟨w, hw1, hw2⟩
      simp only [alloc.vec.Vec.deref_mut, uncurry_apply_pair]
      refine spec_bind (unpad_is hw hg hl (alloc.vec.Vec.deref u) s w c.slice (by simp [Short, lu]) (vk ▸ d2)) ?_
      rintro ⟨b1, r⟩ ⟨r0, r1, r2⟩
      rw [deref_val, eu, es] at r0 r2
      have ew : bytes w.val = ((bytes cms.val).drop (64 * a.val)).take 64 := by
        rw [← bytes_drop, ← bytes_take, hw1, h1, h3, h2]; simp [List.slice]
      refine (spec_ok _).2 ⟨_, rfl, ?_, r1.trans d2, fun x hx' => ?_⟩
      · simp only [Bool.and_eq_true, Nat.forall_lt_succ_right] at d1 ⊢
        rw [d1, r0, ew]
      · have := r2 x (lt_of_lt_of_eq hx' d2.symm)
        refine this.trans ?_
        rw [show (c.slice.val[x]!).val = (c.val[x]!).val from rfl, d3 x hx', Finset.sum_range_succ, Int.emod_sub_emod, sub_sub]
    · rintro it it' ⟨c, fine⟩ e hc'
      simp only [dealt.names.open_loop0.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, by simpa using hc'⟩
  · rintro ⟨c, fine⟩ ⟨d1, d2, d3⟩
    dsimp only at d1 d2 d3
    simp only [uncurry_apply_pair, Bind.bind, Except.bind]
    cases fine
    · rw [if_neg (by simp), if_neg (fun z => by simpa using d1.2 z)]
      exact (spec_ok _).2 rfl
    · rw [if_pos rfl, if_pos (d1.1 rfl)]
      show (_ >>= _) ⦃ _ ⦄
      step as ⟨o, ho⟩
      refine spec_bind (alloc.vec.from_elem_spec _ _ o ?_) fun out ⟨_, lo⟩ => ?_
      · obtain ⟨a', e, rfl⟩ := spec_imp_exists (core.array.CloneArray.clone_spec core.clone.CloneU16 (Array.repeat 256#usize 0#u16) fun _ _ => rfl)
        exact e
      have lt : ∀ x < k.val, (c.val[x]!).val < 2 ^ 16 := fun x hx' => by
        have := d3 x hx'
        rcases c2 with c | c <;> rw [c] at this <;> omega
      refine spec_bind (rows_is c out (by scalar_tac) (fun x hx' => lt x (d2 ▸ hx'))) fun r hr' => (spec_ok _).2 ?_
      show _ = _
      rw [hr', d2]
      refine List.ext_getElem (by simp [ey.1]) fun x h1 h2 => ?_
      have hx' : x < k.val := by simpa using h1
      simp only [List.getElem_map, List.getElem_range, List.getElem_mapIdx]
      have := d3 x hx'
      rw [← Nm.bang_eq y x (ey.1 ▸ hx')] at this
      exact (Int.toNat_natCast _).symm.trans (congrArg Int.toNat this)

end Refine.PingoHelped.Dealt
