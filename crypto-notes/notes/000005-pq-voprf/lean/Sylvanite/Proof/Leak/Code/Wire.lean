import Meta.Num
import Sylvanite.TCB.Traces.Decl
import Meta.Decl
import Meta.Instrument
import Sylvanite.Spec.Leak.Protocol
import Sylvanite.Proof.Math.Nizk.Defs
import Sylvanite.Proof.Math.PkCert.Key
import Sylvanite.Proof.Math.Oracle.Split
import Sylvanite.Proof.Impl.WireBytes
/-! The verdicts of the parsers. -/
open Aeneas Aeneas.Std sylvanite_core

namespace Sylvanite.LeakCode
open Leak hiding Word
open Impl Words Leak.Of.sylvanite_core

theorem bit_of {p : Prop} {b : Bool} (h : b = true ↔ p) : [[b.toNat]] = bit p := by
  cases b <;> simp_all [bit]

variable {cx : params_ctx.Ctx} {P : Params} {C : Consts P}

theorem header_ok_dec (h : Ctx.WF cx C) (b : Slice U8) :
    wire.header_ok.dec cx b ⦃ d =>
      d = if b.length < 2 then [] else bit ((bytesV b.val).take 2 = C.header) ⦄ := by
  by_cases hb : b.length < 2
  · unfold wire.header_ok.dec
    rw [if_pos hb]; dsimp only; rw [if_pos (by scalar_tac), WP.spec_ok]
  have s : Same (fun r => [[r.toNat]]) (sylvanite_core.wire.header_ok cx b) (wire.header_ok.dec cx b) := by
    unfold sylvanite_core.wire.header_ok wire.header_ok.dec
    dsimp only
    rw [if_neg (by scalar_tac), if_neg (by scalar_tac)]
    refine .bind fun _ => .bind fun _ => .bind fun _ => .bind fun _ => .bind fun _ => fun r e => ?_
    rw [← Result.ok_injective e]
  refine WP.spec_mono (s.spec (header_ok_spec h b)) ?_
  rintro _ ⟨r, hr, rfl⟩
  rw [if_neg hb, bit_of hr]

theorem digest_eq_dec (a b : Array U64 num(digestWords)#usize) :
    wire.digest_eq.dec a b ⦃ d => d = bit (digestV a ≠ digestV b) ⦄ := by
  unfold wire.digest_eq.dec
  step with differ_spec as ⟨y, h1, h2⟩
  refine Eq.trans ?_ (bit_of (b := decide (y ≠ 0#u64)) (by rw [decide_eq_true_eq, ne_eq, h2]))
  by_cases h0 : y = 0#u64
  · simp [h0]
  · have : y.val = 1 := by scalar_tac
    simp [h0, this]

theorem from_bytes_dec {L p} {c : sylvanite_core.fp.FpCtx L} (hc : FpCtx.WF c p) (s : Slice U8) :
    fp.FpCtx.from_bytes.dec c s ⦃ d =>
      d = if s.val.length = c.nbytes.val then bit (p ≤ bytesVal s.val) else [] ⦄ := by
  unfold fp.FpCtx.from_bytes.dec
  dsimp only
  split
  · have : s.val.length ≠ c.nbytes.val := by scalar_tac
    simp [this]
  · have hl : s.val.length = c.nbytes.val := by scalar_tac
    have hb : bytesVal s.val < 2 ^ (29 * L.val) := by
      refine (bytesVal_lt _).trans_le ?_
      rw [hl, show 256 = 2 ^ 8 by norm_num, ← pow_mul]
      exact Nat.pow_le_pow_right (by omega) hc.nbytes_hi
    step with from_bytes_raw_spec s hb as ⟨v, v1, v2⟩
    step with sub_borrow_spec v c.p v1 hc.mont.norm as ⟨d, k, h1, h2, h3⟩
    rw [hc.mont.eq, v2] at h2
    rw [if_pos hl]
    refine bit_of ?_
    rw [decide_eq_true_iff, UScalar.eq_equiv]
    split at h2 <;> simp [h2] <;> omega

theorem get_fps_dec (h : Ctx.WF cx C) (b : Slice U8) (n : Usize) (hl : num(fpBytes) * n.val ≤ b.length) :
    wire.get_fps.dec cx b n ⦃ d => d = elements P n.val (bytesV b.val) ⦄ := by
  unfold wire.get_fps.dec wire.get_fps_loop.dec
  let big i := P.p ≤ Nat.ofDigits 256 ((((bytesV b.val).drop (num(fpBytes) * i)).take num(fpBytes)).map BitVec.toNat)
  refine WP.spec_mono (Dec.loop_spec (fun p : _ × Bool × Usize => n.val - p.2.2.val)
    (fun p => p.2.2.val ≤ n.val ∧ p.1.val.length ≤ p.2.2.val)
    (fun p => upTo (fun i => bit (big i)) big (List.range' p.2.2.val (n.val - p.2.2.val))) _ _ _ ?_
    ⟨by simp, by simp⟩) fun d hd => by rw [hd, elements, List.range_eq_range']; rfl
  rintro ⟨out, ok, i⟩ ⟨h1, h2⟩
  dsimp only at h1 h2 ⊢
  unfold wire.get_fps_loop.body.dec sylvanite_core.wire.get_fps_loop.body params.FP_BYTES
  split
  · have hi : i.val < n.val := by scalar_tac
    have hb := b.property
    obtain ⟨i1, a1, e1⟩ := WP.spec_imp_exists (Usize.mul_spec (x := i) (y := num(fpBytes)#usize) (by scalar_tac))
    obtain ⟨i2, a2, e2⟩ := WP.spec_imp_exists (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
    obtain ⟨i3, a3, e3⟩ := WP.spec_imp_exists (Usize.mul_spec (x := i2) (y := num(fpBytes)#usize) (by scalar_tac))
    simp only [a1, a2, a3, bind_tc_ok]
    have hs : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) b ⟨i1, i3⟩ ⦃ s =>
        s.val = b.val.slice i1.val i3.val ⦄ := by step*
    obtain ⟨s, a4, hs⟩ := WP.spec_imp_exists hs
    simp only [a4, bind_tc_ok]
    have es : bytesV s.val = ((bytesV b.val).drop (num(fpBytes) * i.val)).take num(fpBytes) := by
      rw [hs, bytesV, bytesV, List.slice, e3, e2, e1, List.map_take, List.map_drop]
      congr 1 <;> [(simp; omega); (congr 1; simp; omega)]
    have ls : s.val.length = num(fpBytes) := by
      have := congrArg List.length es
      simp only [length_bytesV, List.length_take, List.length_drop] at this
      scalar_tac
    have eb : big i.val ↔ P.p ≤ bytesVal s.val := by
      show P.p ≤ Nat.ofDigits 256 (List.map _ _) ↔ _
      rw [← es, bytesV, bytesVal, List.map_map]; rfl
    refine WP.spec_mono (from_bytes_dec h.fc s) fun d hd => ?_
    rw [if_pos (by rw [h.nbytes, ls])] at hd
    have er : List.range' i.val (n.val - i.val) = i.val :: List.range' (i.val + 1) (n.val - (i.val + 1)) := by
      rw [show n.val - i.val = n.val - (i.val + 1) + 1 by omega, List.range'_succ]
    rw [er, upTo, hd, eb]
    step with from_bytes_spec h.fc as ⟨o, ho⟩
    split_ifs at ho with c
    · obtain ⟨a, rfl, ha⟩ := ho
      step as ⟨out1, ho1⟩
      have e2 : i2.val = i.val + 1 := e2
      refine ⟨by omega, by simp [ho1]; omega, by omega, ?_⟩
      rw [if_neg (by omega), e2]
    · subst ho
      have : P.p ≤ bytesVal s.val := by
        by_contra n; exact c ⟨by rw [h.nbytes, ls], by omega⟩
      simp only [WP.spec_ok]
      exact ⟨le_rfl, by omega, by omega, by simp [this, upTo]⟩
  · have : i.val = n.val := by scalar_tac
    simp [this, upTo]

end Sylvanite.LeakCode
