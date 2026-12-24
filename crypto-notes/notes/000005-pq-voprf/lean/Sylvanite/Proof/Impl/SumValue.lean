import Sylvanite.Spec.Code.SumDefs
import Sylvanite.Proof.Impl.ApiCommon
/-! The first four entries of the check value add up to the sum of the words. -/
open Aeneas Aeneas.Std sylvanite_core Result

set_option linter.unusedSimpArgs false

namespace Sylvanite.Impl.Sum
open Api Words

def total (c : Check) : W := c.val[0]!.bv + c.val[1]!.bv + c.val[2]!.bv + c.val[3]!.bv

private def σ {α} [Words α] (x : α) : W := (words x).sum

private theorem prod {α β} [Words α] [Words β] (a : α) (b : β) : σ (a, b) = σ a + σ b := List.sum_append
private theorem vec {α} [Words α] (x : alloc.vec.Vec α) : σ x = σ x.val := rfl
private theorem arr {α n} [Words α] (x : Array α n) : σ x = σ x.val := rfl
private theorem u64 (x : U64) : σ x = x.bv := List.sum_singleton
private theorem c8 (x : U8) : U64.bv (UScalar.cast .U64 x) = σ x := List.sum_singleton.symm
private theorem c32 (x : U32) : U64.bv (UScalar.cast .U64 x) = σ x := List.sum_singleton.symm
private theorem cz (x : Usize) : U64.bv (UScalar.cast .U64 x) = σ x := List.sum_singleton.symm
private theorem cb (x : Bool) : U64.bv (UScalar.cast_fromBool .U64 x) = σ x := by cases x <;> rfl
private theorem h64 (x : I64) : U64.bv (IScalar.hcast .U64 x) = σ x :=
  (BitVec.signExtend_eq x.bv).trans List.sum_singleton.symm
private theorem h32 (x : I32) : σ (IScalar.hcast .U32 x) = σ x :=
  congrArg (fun b : BitVec 32 => [b.setWidth 64].sum) (BitVec.signExtend_eq x.bv)
private theorem zero (a : W) : a + U64.bv 0#u64 = a := BitVec.add_zero a
private theorem fp_v {L} (x : fp.Fp L) : σ x = σ x.v.val := rfl
private theorem of_params_Ladder (x : params.Ladder) : σ x = σ (x.len, x.steps) := rfl
private theorem of_params_ClientNizk (x : params.ClientNizk) : σ x = σ (x.log_d, x.k, x.rows, x.mu, x.ell,
    x.eta, x.grind) := rfl
private theorem of_params_Group (x : params.Group) : σ x = σ (x.first, x.count, x.f2, x.fb, x.spectral, x.nb,
    x.bd) := rfl
private theorem of_params_Suite (x : params.Suite) : σ x = σ (x.id, x.mode, x.deg, x.n, x.d, x.s, x.m, x.tau,
    x.cts, x.slots, x.n_main, x.reps, x.fold, x.q, x.qb, x.prim, x.e, x.beta, x.pd, x.t, x.du, x.dv, x.weight,
    x.j1, x.j2, x.t1_sq, x.t2_sq, x.zb1, x.zb2, x.b_sq, x.w_sq, x.lc_sq, x.fh_sq, x.lad_r, x.lad_w, x.lad_y1,
    x.lad_y2, x.lad_beta, x.kappa_beta, x.client, x.pk) := rfl
private theorem of_zq_Tw (x : zq.Tw) : σ x = σ (x.a, x.b) := rfl
private theorem of_zq_Zq (x : zq.Zq) : σ x = σ (x.q, x.bits, x.small, x.c, x.qi, x.mu, x.t24, x.t32, x.t58,
    x.t64) := rfl
private theorem of_ntt_Ntt (x : ntt.Ntt) : σ x = σ (x.logn, x.f, x.i, x.ninv) := rfl
private theorem of_ring_Ring (x : ring.Ring) : σ x = σ (x.zq, x.ntt, x.n) := rfl
private theorem of_fp_FpCtx {L} (x : fp.FpCtx L) : σ x = σ (x.p, x.ninv, x.one, x.c64, x.r, x.pm2, x.nwords,
    x.nbytes) := rfl
private theorem of_slot_Slots {L} (x : slot.Slots L) : σ x = σ (x.t, x.lo, x.hi, x.off, x.tq, x.ninv) := rfl
private theorem of_nizk_decs_Decs (x : nizk_decs.Decs) : σ x = σ (x.suite, x.sys, x.psi, x.logn, x.lc, x.d1,
    x.nopen, x.nr, x.eta, x.ell, x.grind) := rfl
private theorem of_ext_Ext (x : ext.Ext) : σ x = σ (x.e, x.tb) := rfl
private theorem of_nizk_proj_Seg (x : nizk_proj.Seg) : σ x = σ (x.off, x.len, x.weight) := rfl
private theorem of_nizk_proj_Proj (x : nizk_proj.Proj) : σ x = σ (x.rows, x.cols, x.zb, x.zsq, x.segs) := rfl
private theorem of_nizk_stmt_Shape (x : nizk_stmt.Shape) : σ x = σ (x.deg, x.copies, x.n, x.m, x.nb, x.nx) :=
    rfl
private theorem of_nizk_a_ParamsA (x : nizk_a.ParamsA) : σ x = σ (x.decs, x.k, x.m, x.mu, x.e, x.beta, x.ext,
    x.nw, x.ne, x.p1, x.p2, x.shape) := rfl
private theorem of_params_ctx_Ctx (x : params_ctx.Ctx) : σ x = σ (x.s, x.rg, x.fc, x.sl, x.th, x.tinv, x.pa, x.g) :=
    rfl
private theorem of_server_EvalKey (x : server.EvalKey) : σ x = σ (x.kid, x.k) := rfl
private theorem of_api_Server (x : api.Server) : σ x = σ (x.cx, x.key.key.kid, x.key.key.mx, x.key.st, x.key.ek,
    x.second, x.sk, x.check) := rfl
private theorem of_api_Evaluator (x : api.Evaluator) : σ x = σ (x.cx, x.ek) := rfl

private theorem eight (s : Check) : ∃ a b c d e f g h, s.val = [a, b, c, d, e, f, g, h] := by
  match s.val, (show s.val.length = 8 from s.property) with
  | [a, b, c, d, e, f, g, h], _ => exact ⟨_, _, _, _, _, _, _, _, rfl⟩

@[local step] private theorem four_spec (s w x y z) :
    sum.four s w x y z ⦃ r => total r = total s + w.bv + x.bv + y.bv + z.bv ⦄ := by
  obtain ⟨a, b, c, d, e, f, g, h, hs⟩ := eight s
  unfold sum.four
  simp only [lift, bind_tc_ok]
  step*
  simp [total, *]
  abel

@[local step] private theorem one_spec (s x) : sum.one s x ⦃ r => total r = total s + x.bv ⦄ := by
  obtain ⟨a, b, c, d, e, f, g, h, hs⟩ := eight s
  unfold sum.one
  simp only [lift, bind_tc_ok]
  step*
  simp [total, *]
  abel

@[local step] private theorem sizes_spec (s w x y z) :
    sum.sizes s w x y z ⦃ r => total r = total s + σ w + σ x + σ y + σ z ⦄ := by
  unfold sum.sizes
  simp only [lift, bind_tc_ok]
  step*
  simp only [*, cz]

private theorem zeroz (a : W) : a + σ 0#usize = a := by simp [σ, words]
private theorem zerow (a : W) : a + σ 0#u128 = a := by simp [σ, words]

@[local step] private theorem wide_spec (s x y) : sum.wide s x y ⦃ r => total r = total s + σ x + σ y ⦄ := by
  unfold sum.wide
  simp only [lift, bind_tc_ok]
  step*
  simp [*, σ, words, UScalar.cast_bv_eq]
  abel

/-- What the entries from `i` on add. -/
private def rest {α} [Words α] (x : Slice α) (i : Usize) : W := ((x.val.drop i.val).flatMap words).sum

private theorem rest_one {α} [Words α] (x : Slice α) (i j : Usize) (hj : j.val = i.val + 1) (h : i.val < x.val.length) :
    rest x i = σ x.val[i.val] + rest x j := by
  rw [rest, rest, hj, List.drop_eq_getElem_cons h, List.flatMap_cons, List.sum_append, σ]

private theorem rest_four {α} [Words α] (x : Slice α) (i j : Usize) (y : Slice α) (hj : j.val = i.val + 4)
    (l : y.val.length = 4) (hy : y.val = x.val.slice i.val j.val) :
    rest x i = σ y.val[0] + σ y.val[1] + σ y.val[2] + σ y.val[3] + rest x j := by
  have : x.val.drop i.val = y.val ++ x.val.drop j.val := by
    rw [hy, hj, List.slice, ← List.drop_drop, Nat.add_sub_cancel_left, List.take_append_drop]
  rw [rest, rest, this]
  obtain ⟨a, b, c, d, e⟩ := List.length_eq_four.1 l
  simp [σ, e, add_assoc]

private theorem start {α} [Words α] (x : Slice α) {s t r : Check}
    (ht : total t = total s + U64.bv (UScalar.cast .U64 x.len)) (hr : total r = total t + rest x 0#usize) :
    total r = total s + σ x.val := by
  have : U64.bv (UScalar.cast .U64 x.len) = BitVec.ofNat 64 x.val.length := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat]; exact BitVec.toNat_setWidth ..
  rw [hr, ht, this, add_assoc]; rfl

/-- A loop that adds one entry in each round. -/
private theorem each {α} [Words α] (x : Slice α) (body : Check → Usize → Result (ControlFlow (Check × Usize) Check))
    (go : ∀ s (i : Usize) (h : i < x.len), body s i ⦃ r => ∃ t j, r = .cont (t, j) ∧ j.val = i.val + 1 ∧
      total t = total s + σ (x.val[i.val]'(by scalar_tac)) ⦄)
    (stop : ∀ s i, ¬ i < x.len → body s i = ok (.done s)) (s : Check) (i : Usize) (hi : i.val ≤ x.length) :
    loop (fun (p : Check × Usize) => body p.1 p.2) (s, i) ⦃ r => total r = total s + rest x i ⦄ := by
  apply loop.spec_decr_nat (fun p => x.length - p.2.val)
    (fun p => p.2.val ≤ x.length ∧ total p.1 + rest x p.2 = total s + rest x i)
  · rintro ⟨u, k⟩ ⟨h1, h2⟩
    dsimp only at *
    by_cases h : k < x.len
    · refine WP.spec_mono (go u k h) ?_
      rintro _ ⟨t, j, rfl, hj, ht⟩
      dsimp only
      refine ⟨⟨by scalar_tac, ?_⟩, by scalar_tac⟩
      rw [← h2, rest_one x k j hj (by scalar_tac), ht, add_assoc]
    · rw [stop u k h, WP.spec_ok]
      rw [← h2, rest, List.drop_of_length_le (by scalar_tac)]; simp
  · exact ⟨hi, rfl⟩

attribute [local irreducible] σ total

@[local step] private theorem words_spec (s) (x : Slice U64) : sum.words s x ⦃ r => total r = total s + σ x.val ⦄ := by
  unfold sum.words sum.words_loop0 sum.words_loop1
  simp only [lift, bind_tc_ok]
  step as ⟨t, ht⟩
  have : loop (fun (p : Check × Usize) => sum.words_loop0.body x p.1 p.2) (t, 0#usize) ⦃ p =>
      p.2.val ≤ x.length ∧ total p.1 + rest x p.2 = total t + rest x 0#usize ⦄ := by
    apply loop.spec_decr_nat (fun p => x.length - p.2.val)
      (fun p => p.2.val ≤ x.length ∧ total p.1 + rest x p.2 = total t + rest x 0#usize)
    · rintro ⟨u, i⟩ ⟨h1, h2⟩
      simp only [sum.words_loop0.body, lift, bind_tc_ok] at *
      step as ⟨d, hd⟩
      split
      · step as ⟨j, hj⟩
        step as ⟨y, hy, ly⟩
        step*
        refine ⟨by scalar_tac, ?_, by scalar_tac⟩
        rw [← h2, rest_four x i j y hj (by scalar_tac) hy]
        simp only [*, u64, c32]; abel
      · simp [h1, h2]
    · simp
  step with this as ⟨u, i, h1, h2⟩
  refine WP.spec_mono (each x _ (fun s i h => ?_) (fun s i h => ?_) u i h1) fun r hr => start x ht (hr.trans h2)
  · simp only [sum.words_loop1.body, if_pos h, lift, bind_tc_ok]
    step*
    refine ⟨_, _, rfl, ‹_›, ?_⟩
    simp only [*, u64, c32]
  · simp only [sum.words_loop1.body, if_neg h]

@[local step] private theorem words32_spec (s) (x : Slice U32) : sum.words32 s x ⦃ r => total r = total s + σ x.val ⦄ := by
  unfold sum.words32 sum.words32_loop0 sum.words32_loop1
  simp only [lift, bind_tc_ok]
  step as ⟨t, ht⟩
  have : loop (fun (p : Check × Usize) => sum.words32_loop0.body x p.1 p.2) (t, 0#usize) ⦃ p =>
      p.2.val ≤ x.length ∧ total p.1 + rest x p.2 = total t + rest x 0#usize ⦄ := by
    apply loop.spec_decr_nat (fun p => x.length - p.2.val)
      (fun p => p.2.val ≤ x.length ∧ total p.1 + rest x p.2 = total t + rest x 0#usize)
    · rintro ⟨u, i⟩ ⟨h1, h2⟩
      simp only [sum.words32_loop0.body, lift, bind_tc_ok] at *
      step as ⟨d, hd⟩
      split
      · step as ⟨j, hj⟩
        step as ⟨y, hy, ly⟩
        step*
        refine ⟨by scalar_tac, ?_, by scalar_tac⟩
        rw [← h2, rest_four x i j y hj (by scalar_tac) hy]
        simp only [*, u64, c32]; abel
      · simp [h1, h2]
    · simp
  step with this as ⟨u, i, h1, h2⟩
  refine WP.spec_mono (each x _ (fun s i h => ?_) (fun s i h => ?_) u i h1) fun r hr => start x ht (hr.trans h2)
  · simp only [sum.words32_loop1.body, if_pos h, lift, bind_tc_ok]
    step*
    refine ⟨_, _, rfl, ‹_›, ?_⟩
    simp only [*, u64, c32]
  · simp only [sum.words32_loop1.body, if_neg h]

@[local step] private theorem bytes_spec (s) (x : Slice U8) : sum.bytes s x ⦃ r => total r = total s + σ x.val ⦄ := by
  unfold sum.bytes sum.bytes_loop
  simp only [lift, bind_tc_ok]
  step as ⟨t, ht⟩
  refine WP.spec_mono (each x _ (fun s i h => ?_) (fun s i h => ?_) t 0#usize (by simp)) fun r hr => start x ht hr
  · simp only [sum.bytes_loop.body, if_pos h, lift, bind_tc_ok]
    step*
    refine ⟨_, _, rfl, ‹_›, ?_⟩
    simp only [*, prod, u64, c8, c32, cz, h64, h32, zero, Array.val_to_slice, deref_val, vec, arr]; try abel
  · simp only [sum.bytes_loop.body, if_neg h]

@[local step] private theorem signed_spec (s) (x : Slice I64) : sum.signed s x ⦃ r => total r = total s + σ x.val ⦄ := by
  unfold sum.signed sum.signed_loop
  simp only [lift, bind_tc_ok]
  step as ⟨t, ht⟩
  refine WP.spec_mono (each x _ (fun s i h => ?_) (fun s i h => ?_) t 0#usize (by simp)) fun r hr => start x ht hr
  · simp only [sum.signed_loop.body, if_pos h, lift, bind_tc_ok]
    step*
    refine ⟨_, _, rfl, ‹_›, ?_⟩
    simp only [*, prod, u64, c8, c32, cz, h64, h32, zero, Array.val_to_slice, deref_val, vec, arr]; try abel
  · simp only [sum.signed_loop.body, if_neg h]

@[local step] private theorem signed32_spec (s) (x : Slice I32) : sum.signed32 s x ⦃ r => total r = total s + σ x.val ⦄ := by
  unfold sum.signed32 sum.signed32_loop
  simp only [lift, bind_tc_ok]
  step as ⟨t, ht⟩
  refine WP.spec_mono (each x _ (fun s i h => ?_) (fun s i h => ?_) t 0#usize (by simp)) fun r hr => start x ht hr
  · simp only [sum.signed32_loop.body, if_pos h, lift, bind_tc_ok]
    step*
    refine ⟨_, _, rfl, ‹_›, ?_⟩
    simp only [*, prod, u64, c8, c32, cz, h64, h32, zero, Array.val_to_slice, deref_val, vec, arr]; try abel
  · simp only [sum.signed32_loop.body, if_neg h]

@[local step] private theorem pairs_spec (s) (x : Slice (I64 × I64)) : sum.pairs s x ⦃ r => total r = total s + σ x.val ⦄ := by
  unfold sum.pairs sum.pairs_loop
  simp only [lift, bind_tc_ok]
  step as ⟨t, ht⟩
  refine WP.spec_mono (each x _ (fun s i h => ?_) (fun s i h => ?_) t 0#usize (by simp)) fun r hr => start x ht hr
  · simp only [sum.pairs_loop.body, if_pos h, lift, bind_tc_ok]
    step as ⟨p, hp⟩
    rw [← hp]; clear hp
    obtain ⟨a, b⟩ := p
    simp only [uncurry]
    step*
    refine ⟨_, _, rfl, ‹_›, ?_⟩
    simp only [*, prod, u64, c8, c32, cz, h64, h32, zero, Array.val_to_slice, deref_val, vec, arr]; try abel
  · simp only [sum.pairs_loop.body, if_neg h]

@[local step] private theorem tws_spec (s) (x : Slice zq.Tw) : sum.tws s x ⦃ r => total r = total s + σ x.val ⦄ := by
  unfold sum.tws sum.tws_loop
  simp only [lift, bind_tc_ok]
  step as ⟨t, ht⟩
  refine WP.spec_mono (each x _ (fun s i h => ?_) (fun s i h => ?_) t 0#usize (by simp)) fun r hr => start x ht hr
  · simp only [sum.tws_loop.body, if_pos h, lift, bind_tc_ok]
    step*
    refine ⟨_, _, rfl, ‹_›, ?_⟩
    simp only [*, of_zq_Tw, prod, u64, c8, c32, cz, h64, h32, zero, Array.val_to_slice, deref_val, vec, arr]; try abel
  · simp only [sum.tws_loop.body, if_neg h]

@[local step] private theorem segs_spec (s) (x : Slice nizk_proj.Seg) : sum.segs s x ⦃ r => total r = total s + σ x.val ⦄ := by
  unfold sum.segs sum.segs_loop
  simp only [lift, bind_tc_ok]
  step as ⟨t, ht⟩
  refine WP.spec_mono (each x _ (fun s i h => ?_) (fun s i h => ?_) t 0#usize (by simp)) fun r hr => start x ht hr
  · simp only [sum.segs_loop.body, if_pos h, lift, bind_tc_ok]
    step*
    refine ⟨_, _, rfl, ‹_›, ?_⟩
    simp only [*, of_nizk_proj_Seg, prod, u64, c8, c32, cz, h64, h32, zero, Array.val_to_slice, deref_val, vec, arr]; try abel
  · simp only [sum.segs_loop.body, if_neg h]

@[local step] private theorem elements_spec {L} (s) (x : Slice (fp.Fp L)) : sum.elements s x ⦃ r => total r = total s + σ x.val ⦄ := by
  unfold sum.elements sum.elements_loop
  simp only [lift, bind_tc_ok]
  step as ⟨t, ht⟩
  refine WP.spec_mono (each x _ (fun s i h => ?_) (fun s i h => ?_) t 0#usize (by simp)) fun r hr => start x ht hr
  · simp only [sum.elements_loop.body, if_pos h, lift, bind_tc_ok]
    step*
    refine ⟨_, _, rfl, ‹_›, ?_⟩
    simp only [*, fp_v, prod, u64, c8, c32, cz, h64, h32, zero, Array.val_to_slice, deref_val, vec, arr]; try abel
  · simp only [sum.elements_loop.body, if_neg h]

@[local step] private theorem rows_spec (s) (x : Slice (alloc.vec.Vec U64)) : sum.rows s x ⦃ r => total r = total s + σ x.val ⦄ := by
  unfold sum.rows sum.rows_loop
  simp only [lift, bind_tc_ok]
  step as ⟨t, ht⟩
  refine WP.spec_mono (each x _ (fun s i h => ?_) (fun s i h => ?_) t 0#usize (by simp)) fun r hr => start x ht hr
  · simp only [sum.rows_loop.body, if_pos h, lift, bind_tc_ok]
    step*
    refine ⟨_, _, rfl, ‹_›, ?_⟩
    simp only [*, prod, u64, c8, c32, cz, h64, h32, zero, Array.val_to_slice, deref_val, vec, arr]; try abel
  · simp only [sum.rows_loop.body, if_neg h]

@[local step] private theorem matrix_spec (s) (x : Slice (alloc.vec.Vec (alloc.vec.Vec U64))) : sum.matrix s x ⦃ r => total r = total s + σ x.val ⦄ := by
  unfold sum.matrix sum.matrix_loop
  simp only [lift, bind_tc_ok]
  step as ⟨t, ht⟩
  refine WP.spec_mono (each x _ (fun s i h => ?_) (fun s i h => ?_) t 0#usize (by simp)) fun r hr => start x ht hr
  · simp only [sum.matrix_loop.body, if_pos h, lift, bind_tc_ok]
    step*
    refine ⟨_, _, rfl, ‹_›, ?_⟩
    simp only [*, prod, u64, c8, c32, cz, h64, h32, zero, Array.val_to_slice, deref_val, vec, arr]; try abel
  · simp only [sum.matrix_loop.body, if_neg h]

@[local step] private theorem ladder_spec (s) (x : params.Ladder) : sum.ladder s x ⦃ r => total r = total s + σ x ⦄ := by
  unfold sum.ladder
  simp only [lift, bind_tc_ok]
  step*
  rw [of_params_Ladder]; simp only [*, prod, u64, c8, c32, cz, cb, zero, Array.val_to_slice, deref_val, vec, arr]; abel

@[local step] private theorem client_nizk_spec (s) (x : params.ClientNizk) : sum.client_nizk s x ⦃ r => total r = total s + σ x ⦄ := by
  unfold sum.client_nizk
  simp only [lift, bind_tc_ok]
  step*
  rw [of_params_ClientNizk]; simp only [*, prod, u64, c8, c32, cz, cb, zero, Array.val_to_slice, deref_val, vec, arr]; abel

@[local step] private theorem group_spec (s) (x : params.Group) : sum.group s x ⦃ r => total r = total s + σ x ⦄ := by
  unfold sum.group
  simp only [lift, bind_tc_ok]
  step*
  rw [of_params_Group]; simp only [*, prod, u64, c8, c32, cz, cb, zero, Array.val_to_slice, deref_val, vec, arr]; abel

private theorem of_pk (x : params.PkNizk) : σ x = σ (x.log_d, x.k, x.rows, x.ell, x.eta, x.rho, x.grind, x.jg, x.tg2,
    x.zbg, x.lad_g) + (σ x.groups.val[0] + σ x.groups.val[1] + σ x.groups.val[2]) := by
  obtain ⟨a, b, c, e⟩ := List.length_eq_three.1 (show x.groups.val.length = 3 from x.groups.property)
  show σ _ = _
  rw [σ]
  show (words (_, _) ++ _).sum = _
  simp only [σ, e, List.sum_append]
  simp [add_assoc]

@[local step] private theorem pk_nizk_spec (s) (x : params.PkNizk) : sum.pk_nizk s x ⦃ r => total r = total s + σ x ⦄ := by
  unfold sum.pk_nizk
  simp only [lift, bind_tc_ok]
  step*
  rw [of_pk]; simp only [*, prod, c32, zerow]; abel

@[local step] private theorem suite_spec (s) (x : params.Suite) : sum.suite s x ⦃ r => total r = total s + σ x ⦄ := by
  unfold sum.suite
  simp only [lift, bind_tc_ok]
  step*
  rw [of_params_Suite]; simp only [*, zeroz, zerow, prod, u64, c8, c32, cz, cb, zero, Array.val_to_slice, deref_val, vec, arr]; abel

@[local step] private theorem zq_spec (s) (x : zq.Zq) : sum.zq s x ⦃ r => total r = total s + σ x ⦄ := by
  unfold sum.zq
  simp only [lift, bind_tc_ok]
  step*
  rw [of_zq_Zq]; simp only [*, of_zq_Tw, prod, u64, c8, c32, cz, cb, zero, Array.val_to_slice, deref_val, vec, arr]; abel

@[local step] private theorem ring_spec (s) (x : ring.Ring) : sum.ring s x ⦃ r => total r = total s + σ x ⦄ := by
  unfold sum.ring
  simp only [lift, bind_tc_ok]
  step*
  rw [of_ring_Ring]; simp only [*, of_ntt_Ntt, of_zq_Tw, prod, u64, c8, c32, cz, cb, zero, Array.val_to_slice, deref_val, vec, arr]; abel

@[local step] private theorem field_spec {L} (s) (x : fp.FpCtx L) : sum.field s x ⦃ r => total r = total s + σ x ⦄ := by
  unfold sum.field
  simp only [lift, bind_tc_ok]
  step*
  rw [of_fp_FpCtx]; simp only [*, fp_v, prod, u64, c8, c32, cz, cb, zero, Array.val_to_slice, deref_val, vec, arr]; abel

@[local step] private theorem slots_spec {L} (s) (x : slot.Slots L) : sum.slots s x ⦃ r => total r = total s + σ x ⦄ := by
  unfold sum.slots
  simp only [lift, bind_tc_ok]
  step*
  rw [of_slot_Slots]; simp only [*, fp_v, zerow, prod, u64, c8, c32, cz, cb, zero, Array.val_to_slice, deref_val, vec, arr]; abel

@[local step] private theorem decs_spec (s) (x : nizk_decs.Decs) : sum.decs s x ⦃ r => total r = total s + σ x ⦄ := by
  unfold sum.decs
  simp only [lift, bind_tc_ok]
  step*
  rw [of_nizk_decs_Decs]; simp only [*, prod, u64, c8, c32, cz, cb, zero, Array.val_to_slice, deref_val, vec, arr]; abel

@[local step] private theorem proj_spec (s) (x : nizk_proj.Proj) : sum.proj s x ⦃ r => total r = total s + σ x ⦄ := by
  unfold sum.proj
  simp only [lift, bind_tc_ok]
  step*
  rw [of_nizk_proj_Proj]; simp only [*, zerow, prod, u64, c8, c32, cz, cb, zero, Array.val_to_slice, deref_val, vec, arr]; abel

@[local step] private theorem shape_spec (s) (x : nizk_stmt.Shape) : sum.shape s x ⦃ r => total r = total s + σ x ⦄ := by
  unfold sum.shape
  step*
  rw [of_nizk_stmt_Shape]; simp only [*, zeroz, prod, u64, c8, c32, cz, cb, zero, Array.val_to_slice, deref_val, vec, arr]; abel

@[local step] private theorem params_a_spec (s) (x : nizk_a.ParamsA) : sum.params_a s x ⦃ r => total r = total s + σ x ⦄ := by
  unfold sum.params_a
  simp only [lift, bind_tc_ok]
  step*
  rw [of_nizk_a_ParamsA]; simp only [*, zeroz, of_ext_Ext, of_zq_Tw, prod, u64, c8, c32, cz, cb, zero, Array.val_to_slice, deref_val, vec, arr]; abel

@[local step] private theorem context_spec (s) (x : params_ctx.Ctx) : sum.context s x ⦃ r => total r = total s + σ x ⦄ := by
  unfold sum.context
  simp only [lift, bind_tc_ok]
  step*
  rw [of_params_ctx_Ctx]; simp only [*, prod, u64, c8, c32, cz, cb, zero, Array.val_to_slice, deref_val, vec, arr]; abel

@[local step] private theorem eval_key_spec (s) (x : server.EvalKey) : sum.eval_key s x ⦃ r => total r = total s + σ x ⦄ := by
  unfold sum.eval_key
  simp only [lift, bind_tc_ok]
  step*
  rw [of_server_EvalKey]; simp only [*, prod, u64, c8, c32, cz, cb, zero, Array.val_to_slice, deref_val, vec, arr]; abel

private theorem empty (a : W) : total (Array.repeat 8#usize 0#u64) + a = a := by
  rw [total]; exact BitVec.zero_add a

@[local step] private theorem server_spec (x : api.Server) : sum.server x ⦃ r => total r = σ x ⦄ := by
  unfold sum.server
  simp only [lift, bind_tc_ok]
  step*
  rw [of_api_Server]; simp only [*, empty, prod, u64, c8, c32, cz, cb, zero, Array.val_to_slice, deref_val, vec, arr]; abel

theorem server_value (x : api.Server) : ∃ c, sum.server x = .ok c ∧ total c = (words x).sum := by
  have h := WP.spec_imp_exists (server_spec x)
  rwa [σ] at h

@[local step] private theorem evaluator_spec (x : api.Evaluator) : sum.evaluator x ⦃ r => total r = σ x ⦄ := by
  unfold sum.evaluator
  simp only [lift, bind_tc_ok]
  step*
  rw [of_api_Evaluator]; simp only [*, empty, prod, u64, c8, c32, cz, cb, zero, Array.val_to_slice, deref_val, vec, arr]

theorem evaluator_value (x : api.Evaluator) : ∃ c, sum.evaluator x = .ok c ∧ total c = (words x).sum := by
  have h := WP.spec_imp_exists (evaluator_spec x)
  rwa [σ] at h

theorem same_eq (a b : Check) : sum.same a b = .ok (decide (a = b)) := by
  obtain ⟨x, e, hx⟩ := WP.spec_imp_exists (gather_words_spec a.to_slice b.to_slice (by simp [Slice.length]))
  have : a.to_slice = b.to_slice ↔ a = b := by
    rw [Slice.eq_iff, Array.val_to_slice, Array.val_to_slice]
    exact ⟨Aeneas.Std.Array.ext _ _, fun h => h ▸ rfl⟩
  simp [sum.same, lift, e, sylvanite_ct.public_bool, hx, this]

end Sylvanite.Impl.Sum
