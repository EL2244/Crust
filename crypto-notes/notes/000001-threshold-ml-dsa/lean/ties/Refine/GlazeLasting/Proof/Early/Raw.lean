import Refine.GlazeLasting.Proof.Early.Scores
/-! # The head, the wipe and the hedged bytes, on the values of the code -/
noncomputable section
namespace Refine.GlazeLasting.Sign
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_lasting Classical
open Common (Bytes)
open Fips204 (R)
open Mldsa (Gives read intProduct par)
open Glaze (F Four Flow Runs Words64 Holds Canon Small Vec cshake fp fourOf ip text strs stream digest two eight setOf latentOf fixedOf ranges Named)
open glaze_proof.field (Fp)
open glaze_joined (keys.Group keys.Key)
open GlazeJoined (Setting Key Drawn Bound Scored Tested setting keyOf keyWith Digest Bytes32 Words context cut zeros packF hedge fixing turning shifts padCommit cellPad)
open GlazeJoined.Sign (rb kd gd zd zn zm branch_ok branch_err HEAD_val vec_at vec_at' vec_mut vec_mut' vec_to vec_full vec_range_mut array_to array_to_mut slice_range
  slice_from at_map zero_u8 zero_i128 array_zero each_ok u32_cast named per_eq l_eq)
attribute [local irreducible] Glaze.Runs
set_option linter.unusedSectionVars false
open GlazeJoined.Sign (fp_default)

variable [Ext]
theorem wipe_raw (w : Usize.max = 2 ^ 64 - 1) (p : sign.Pool) (b : Usize) (h : b.val < p.run.listed.seeds.val.length ∧ b.val < p.run.listed.mu.val.length ∧
    b.val < p.run.listed.caps.val.length ∧ (b.val + 1) * p.run.request.layout.per_block.val ≤ p.run.listed.e.val.length) :
    sign.steps.Pool.wipe p b ⦃ r => ∃ e mu seeds caps y z, r = { p with run := { p.run with listed := { p.run.listed with e, mu, seeds, caps } } } ∧
      e.val = p.run.listed.e.val.setSlice! (b.val * p.run.request.layout.per_block.val) (.replicate p.run.request.layout.per_block.val 0#u64) ∧
      mu.val = p.run.listed.mu.val.set b.val y ∧ y.val = .replicate 4 0#u64 ∧ seeds.val = p.run.listed.seeds.val.set b.val z ∧
      z.val = .replicate 32 0#u8 ∧ caps.val = p.run.listed.caps.val.set b.val (alloc.vec.Vec.new U8) ⦄ := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have := p.run.listed.e.len_ineq
  have := p.run.listed.seeds.len_ineq
  unfold sign.steps.Pool.wipe
  refine spec_bind (vec_mut _ b h1) ?_
  rintro ⟨x, back⟩ ⟨-, hs⟩
  refine spec_bind (array_zero _ 0#u8 (fun _ => rfl) x) fun z ez => spec_bind (vec_mut _ b h2) ?_
  rintro ⟨x', back'⟩ ⟨-, hm⟩
  refine spec_bind (array_zero _ 0#u64 fp_default x') fun y ey => ?_
  dsimp only
  rw [if_pos (by scalar_tac)]
  refine spec_bind (Pₘ := fun r => r.1.val = p.run.listed.mu.val.set b.val y ∧ r.2.1.val = p.run.listed.seeds.val.set b.val z ∧
    r.2.2.val = p.run.listed.caps.val.set b.val (alloc.vec.Vec.new U8)) ?_ ?_
  · refine spec_bind (vec_mut _ b h3) ?_
    rintro ⟨c, back''⟩ ⟨-, hc⟩
    simp only [uncurry_apply_pair, core.mem.take, alloc.vec.Vec.Insts.CoreDefaultDefault.default, bind_tc_ok, zero_u8]
    exact (spec_ok _).2 ⟨hm _, hs _, hc _⟩
  rintro ⟨v, v1, v2⟩ ⟨e1, e2, e3⟩
  have m : (b.val + 1) * p.run.request.layout.per_block.val = b.val * p.run.request.layout.per_block.val + p.run.request.layout.per_block.val := by ring
  simp only [uncurry_apply_pair]
  step as ⟨i1, a1⟩
  have : i1.val * p.run.request.layout.per_block.val ≤ Usize.max := by rw [a1]; scalar_tac
  step as ⟨i2, a2⟩
  rw [if_pos (by rw [a1] at a2; scalar_tac)]
  step as ⟨i4, a4⟩
  step as ⟨i5, a5⟩
  have : i5.val * p.run.request.layout.per_block.val ≤ Usize.max := by rw [a5]; scalar_tac
  step as ⟨i6, a6⟩
  rw [a5] at a6
  refine spec_bind (vec_range_mut _ i4 i6 (by omega)) ?_
  rintro ⟨s, back3⟩ ⟨ls, hb⟩
  simp only [uncurry_apply_pair, Slice.Insts.ZeroizeZeroize.zeroize, each_ok _ _ fp_default, bind_tc_ok]
  refine (spec_ok _).2 ⟨_, _, _, _, y, z, rfl, ?_, e1, ey, e2, ez, e3⟩
  rw [hb, Slice.from_val, ls, a4, show i6.val - b.val * p.run.request.layout.per_block.val = p.run.request.layout.per_block.val by omega]

theorem hedged_raw (w : Usize.max = 2 ^ 64 - 1) (K : keys.Key) ν (h : K.id.val < K.pairs.length) (step : U8) (c msg fresh : Slice U8)
    (hl : c.length = 70 ∧ msg.length < 2 ^ 32 ∧ fresh.length < 2 ^ 32) : sign.hedged K step c msg fresh ⦃ z =>
      text z.val = (hedge cshake (keyWith K ν) step.val (bytes c.val ++ bytes msg.val) (bytes fresh.val)).take 32 ∧ z.val.length = 32 ⦄ := by
  unfold sign.hedged
  simp only [to_vec_eq, bind_tc_ok, zn, zd]
  refine spec_bind (extend_spec ⟨c⟩ msg (by simp only [vec_mk_val]; scalar_tac)) fun r er => ?_
  step with GlazeJoined.hedge_spec K ν h step r.deref fresh (by simp [er]; scalar_tac) as ⟨a, ea⟩
  refine spec_bind (array_to a 32#usize (by simp)) fun s es => (spec_ok _).2 ?_
  refine ⟨?_, by simp [es]⟩
  simp only [deref_val, er, vec_mk_val, bytes_append] at ea
  simp only [text, vec_mk_val, es, bytes_take]
  rw [ea]; rfl

theorem block_raw (p : sign.Pool) (msg : Slice U8) : sign.steps.Pool.block p msg ⦃ r =>
    let b := number (((bytes msg.val).drop 8).take 4)
    if 12 ≤ msg.val.length then if (bytes msg.val).take 8 = (bytes p.run.channel.sid.val).take 8 ∧ b < p.state.val.length then ∃ x : Usize, r = .Ok x ∧ x.val = b
      else r = .Err .State else r = .Err .Form ⦄ := by
  have := HEAD_val
  unfold sign.steps.Pool.block
  simp only [check_eq, bind_tc_ok]
  by_cases hl : 12 ≤ msg.val.length
  swap
  · rw [if_neg (by scalar_tac)]
    simp only [branch_err, residual, bind_tc_ok, spec_ok, if_neg hl]
  rw [if_pos (by scalar_tac)]
  simp only [branch_ok, bind_tc_ok, if_pos hl]
  step as ⟨a, ea⟩
  step as ⟨b, eb⟩
  step as ⟨c, ec⟩
  step as ⟨d, ed⟩
  simp only [lift, bind_tc_ok]
  have eb : (UScalar.cast .Usize (core.num.U32.from_le_bytes (Array.make 4#usize [a, b, c, d]))).val = number (((bytes msg.val).drop 8).take 4) := by
    rw [show (UScalar.cast .Usize (core.num.U32.from_le_bytes (Array.make 4#usize [a, b, c, d]))).val =
      (core.num.U32.from_le_bytes (Array.make 4#usize [a, b, c, d])).val by scalar_tac, u32_from_le, ← bytes_drop, ← bytes_take]
    congr 2
    refine List.ext_getElem (by simp; omega) fun i h1 h2 => ?_
    have : i < 4 := by simpa using h1
    interval_cases i <;> simp [ea, eb, ec, ed]
  generalize UScalar.cast .Usize _ = bb at eb
  step as ⟨s, es⟩
  simp only [pool.Run.sid, bind_tc_ok]
  step as ⟨s1, es1⟩
  rw [slice_eq s s1, bind_tc_ok, ← eb]
  have key : (bytes msg.val).take 8 = (bytes p.run.channel.sid.val).take 8 ↔ s.val = s1.val := by
    rw [es, es1, ← bytes_inj]; simp [List.slice, bytes_take]
  by_cases e : s.val = s1.val
  · by_cases f : bb.val < p.state.val.length
    · simp [e, key, f]
    · simp [e, key, f]
  · simp [e, key]

end Refine.GlazeLasting.Sign
