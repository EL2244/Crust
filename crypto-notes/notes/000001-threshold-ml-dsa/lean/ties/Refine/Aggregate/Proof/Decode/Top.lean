import Refine.Aggregate.Proof.Decode.Pat
import Refine.Aggregate.Proof.Decode.Sets
import Refine.Aggregate.Proof.Decode.Walk
open Refine.Aggregate.Packed aggregate_verify.table.decode

namespace Refine.Aggregate.Load.Dec
open Aeneas Aeneas.Std Result Aeneas.Std.WP Refine.Aggregate.Packed.Dec aggregate_verify

theorem sorted_keys {N : Usize} (v : alloc.vec.Vec (Array U64 N)) : table.terms.sort_keys v ⦃ r =>
    r.val.map (fun a => a.val.map (·.val)) = (sortKeys (arr (fun a => a.val.map (·.val)) v.val)).toList ⦄ := by
  exact spec_mono (Rows.sort_spec v) fun r h => congrArg _root_.Array.toList h.1

theorem vec_deref {α : Type} (v : alloc.vec.Vec α) : v.deref.val = v.val := by simp [alloc.vec.Vec.deref]

theorem plain_byte (b : Slice U8) (s : coder.Plain) (ch k : Usize) (h : s.b = b ∧ s.i.val ≤ b.val.length) :
    coder.Plain.Insts.Aggregate_verifyTableDecodeCoderSrc.byte s ch k ⦃ r s' => IfOk r fun x =>
      (s'.b = b ∧ s'.i.val ≤ b.val.length) ∧ ((nats b.val).getD s.i.val 0, s.i.val + 1) = (x.val, s'.i.val) ⦄ := by
  obtain ⟨rfl, -⟩ := h
  unfold coder.Plain.Insts.Aggregate_verifyTableDecodeCoderSrc.byte
  by_cases hp : s.i.val < s.b.val.length
  · have hl := s.b.property
    simp [core.slice.Slice.get, core.slice.index.Usize.get, hp, core.result.Result.Insts.CoreOpsTry.branch]
    step as ⟨i, hi⟩
    simp [hi, nats, hp]
  · simp [core.slice.Slice.get, core.slice.index.Usize.get, hp, core.result.Result.Insts.CoreOpsTry.branch]

theorem refused {α ε : Type} {c : Prop} [Decidable c] {e : ε} {m : Result (core.result.Result α ε)} {P : α → Prop}
    (h : ¬ c → m ⦃ r => IfOk r P ⦄) : (if c then ok (.Err e) else m) ⦃ r => IfOk r P ⦄ := by
  split
  · simp
  · exact h ‹_›

theorem coded_spec (b : Slice U8) : table.decode.coded b false ⦃ r => IfOk r fun c =>
    Good c ∧ c.n.val ≤ 2 ^ 24 ∧ cd c = Dec.coded (nats b.val) ⦄ := by
  unfold table.decode.coded
  dsimp only
  refine refused fun _ => ?_
  iterate 4 (step; refine refused fun _ => ?_)
  step with v_loop_spec coder.Plain.Insts.Aggregate_verifyTableDecodeCoderSrc
    (fun s => s.b = b ∧ s.i.val ≤ b.val.length) (fun s => s.i.val) (fun i _ _ => ((nats b.val).getD i 0, i + 1))
    (plain_byte b) 0#usize ⟨⟨b, 4#usize⟩⟩ ⟨rfl, by scalar_tac⟩ as ⟨r, pl, hr⟩
  refine tried hr fun n ⟨_, g, e⟩ => ?_
  dsimp only
  step as ⟨body, hb⟩
  step as ⟨i5, h5⟩
  have h5 : i5.val = 2 ^ 24 := by rw [h5]; exact bit_word 24 (by omega)
  refine refused fun _ => ?_
  refine refused fun _ => ?_
  step as ⟨i8, h8⟩
  have h8 : i8.val = body.val.length := by simp [h8]
  step
  step
  refine refused fun _ => ?_
  step as ⟨i12, h12⟩
  have h12 : i12.val = body.val.length := by simp [h12]
  step
  step
  refine refused fun _ => ?_
  step
  refine refused fun _ => ?_
  have hc : coder.CHANNELS.val = 34 := by simp [coder.CHANNELS]
  have hl : 5 ≤ body.val.length := by scalar_tac
  have hn : n.val ≤ 2 ^ 24 := by scalar_tac
  have sh : ∀ (x : U8) (k : ℕ), k ≤ 24 → x.val <<< k % U32.size = x.val * 2 ^ k := fun x k hk => by
    have : x.val * 2 ^ k ≤ 255 * 2 ^ 24 := Nat.mul_le_mul (by scalar_tac) (Nat.pow_le_pow_right (by omega) hk)
    rw [Nat.shiftLeft_eq]; exact Nat.mod_eq_of_lt (by simp [U32.size, U32.numBits]; omega)
  step as ⟨b1, p1⟩
  step as ⟨c1, q1⟩
  step as ⟨d1, s1⟩
  step as ⟨b2, p2⟩
  step as ⟨c2, q2⟩
  step as ⟨d2, s2⟩
  step as ⟨o2, t2⟩
  step as ⟨b3, p3⟩
  step as ⟨c3, q3⟩
  step as ⟨d3, s3⟩
  step as ⟨o3, t3⟩
  step as ⟨b4, p4⟩
  step as ⟨c4, q4⟩
  step as ⟨o4, t4⟩
  step as ⟨i30, h30⟩
  step as ⟨i31, h31⟩
  have h31 : i31.val = 26112 := by omega
  step as ⟨pr, hpr⟩
  step as ⟨m, hm⟩
  have hm : m.val = n.val := by rw [hm]; exact cast_usize _ (by omega)
  have hx : (nats b.val).extract pl.s.i.val (nats b.val).size = nats body.val := by
    simp [nats, hb, List.map_drop]
  have hcode : o4.val = b1.val * 2 ^ 24 ||| b2.val * 2 ^ 16 ||| b3.val * 2 ^ 8 ||| b4.val := by
    rw [← sh b1 24 (by omega), ← sh b2 16 (by omega), ← sh b3 8 (by omega)]
    have u : ∀ x : U8, (UScalar.cast .U32 x).val = x.val := fun x => by simp
    rw [t4, UScalar.val_or, t3, UScalar.val_or, t2, UScalar.val_or, s1, s2, s3, q1, q2, q3, q4, u, u, u, u]
  refine ⟨⟨by rw [hpr, List.length_replicate, h31], fun p hp => ?_, Nat.zero_le _, rfl⟩, hm ▸ hn, ?_⟩
  · rw [hpr] at hp
    rw [List.eq_of_mem_replicate hp]; decide
  have hq : nats pr.val = _root_.Array.replicate 26112 1024 := by
    rw [hpr, nats, List.map_replicate, List.toArray_replicate, h31]; rfl
  simp only [Dec.coded]
  erw [e]
  have g1 : (nats body.val).getD 1 0 = b1.val := by rw [p1]; exact nats_getD _ 1 (by omega)
  have g2 : (nats body.val).getD 2 0 = b2.val := by rw [p2]; exact nats_getD _ 2 (by omega)
  have g3 : (nats body.val).getD 3 0 = b3.val := by rw [p3]; exact nats_getD _ 3 (by omega)
  have g4 : (nats body.val).getD 4 0 = b4.val := by rw [p4]; exact nats_getD _ 4 (by omega)
  have hr : core.num.U32.MAX.val = 2 ^ 32 - 1 := by simp [U32.rMax]
  simp only [hx, g1, g2, g3, g4, ← hcode, cd, hq, hr]
  congr 1

theorem decode_from_spec (rd : Rd) (nb mt me : Usize) (h : Good rd.s) (hn : nb.val ≤ 2 ^ 24) (he : me.val ≤ 2 ^ 22) :
    decode_from 4#usize CS rd nb mt me ⦃ r => IfOk r fun x => Good x.2.s ∧ Chk.printed x.1 = decodeFrom (cd rd.s) ∧
      (Chk.printed x.1).formed = true ∧ x.1.terms.val.length ≤ 2 ^ 22 ∧ x.1.templates.val.length ≤ 2 ^ 22 ⦄ := by
  unfold decode_from
  step as ⟨i, hi⟩
  have hi : i.val = nb.val := by simp [hi]
  step
  step as ⟨i2, h2⟩
  have h2 : i2.val = 2 ^ 16 := by rw [h2]; exact bit_word 16 (by omega)
  step
  step as ⟨r, rd1, hr⟩
  refine tried hr fun mu ⟨g1, e1⟩ => ?_
  dsimp only
  step as ⟨r, rd2, hr⟩
  refine tried hr fun m ⟨g2, e2⟩ => ?_
  dsimp only
  step as ⟨r, rd3, hr⟩
  refine tried hr fun lty ⟨g3, e3⟩ => ?_
  dsimp only
  iterate 3 (split; · simp only [spec_ok, ifOk_err])
  step as ⟨r, rd4, hr⟩
  refine tried hr fun nt ⟨g4, e4⟩ => ?_
  dsimp only
  step with shl_usize
  split
  · simp only [spec_ok, ifOk_err]
  step as ⟨r, rd5, hr⟩
  refine tried hr fun types ⟨g5, e5⟩ => ?_
  dsimp only
  step as ⟨r, rd6, hr⟩
  refine tried hr fun kv ⟨g6, e6⟩ => ?_
  dsimp only
  step as ⟨r, rd7, hr⟩
  refine tried hr fun coefs ⟨g7, e7⟩ => ?_
  dsimp only
  step as ⟨r, rd8, bu1, hr⟩
  refine tried hr fun pats ⟨g8, e8⟩ => ?_
  dsimp only
  step as ⟨i5, h5⟩
  have h5 : i5.val = me.val := by simp [h5]
  step as ⟨r, rd9, bu2, hr⟩
  refine tried hr fun trows ⟨g9, e9, b9⟩ => ?_
  dsimp only
  step as ⟨i6, h6⟩
  have h6 : i6.val = me.val := by simp [h6]
  have b9' : ∀ t ∈ trows.deref.val, t.1.val ≤ 6 := fun t ht => (b9 t (vec_deref trows ▸ ht)).1
  step as ⟨r, bu3, hr⟩
  refine tried hr fun tpls e10 => ?_
  dsimp only
  step as ⟨r, rd10, hr⟩
  refine tried hr fun sets ⟨g11, e11⟩ => ?_
  dsimp only
  step as ⟨r, rd11, hr⟩
  refine tried hr fun keys ⟨g12, e12, _⟩ => ?_
  dsimp only
  step with sorted_keys as ⟨so, hso⟩
  step as ⟨ts, hts⟩
  step with Form.check_form_spec as ⟨r, hr⟩
  refine tried hr fun _ hf => ?_
  simp only [spec_ok, ifOk_ok]
  refine ⟨g12, ?_, hf⟩
  have e5' : counted 0 readType (cd rd3.s) = (arr dim types.val, cd rd5.s) := by rw [counted, e4]; exact e5
  rw [vec_deref] at e7 e8 hts
  rw [vec_deref, vec_deref] at e10 e12
  have e7 : counted 3 (readCoef (nats kv.val)) (cd rd6.s) = (arr lim coefs.val, cd rd7.s) := e7
  have e8 : counted 3 (readPattern (arr lim coefs.val)) (cd rd7.s) = (arr patR pats.val, cd rd8.s) := e8
  have e12 : (readTerms trows.val.length (arr (fun s => nats s.val) sets.val) (arr lim coefs.val) (cd rd10.s)).1 =
      arr (fun a => a.val.map (·.val)) keys.val := e12
  have e10 : tpls.val.map tplR = (arr rowsR trows.val).toList.map (built (arr patR pats.val)) := e10
  have hts : ts.val.map termR = (so.val.map fun a => a.val.map (·.val)).map termOf := by rw [List.map_map]; exact hts
  simp only [decodeFrom, e1, e2, e3, e5', e6, e7, e8, e9, e11, arr_size, e12, ← hso, ← e10, ← hts]
  rfl

theorem decode2_spec (b : Slice U8) : decode 4#usize b ⦃ r => IfOk r fun t =>
    Chk.printed t = dec (b.val.map fun x => UInt8.ofNat x.val) ∧ (Chk.printed t).formed = true ∧
      t.terms.val.length ≤ 2 ^ 22 ∧ t.templates.val.length ≤ 2 ^ 22 ⦄ := by
  unfold decode
  step with coded_spec as ⟨r, hr⟩
  refine tried hr fun c ⟨g, hn, e⟩ => ?_
  dsimp only
  unfold MAX_TERMS MAX_ENTRIES
  step with shl_22 as ⟨i, hi⟩
  step with shl_22 as ⟨j, hj⟩
  step with decode_from_spec as ⟨r, hr⟩
  refine tried hr fun ⟨t, rd⟩ ⟨g1, e1, rest⟩ => ?_
  dsimp only at *
  step
  split
  · simp only [spec_ok, ifOk_err]
  simp only [spec_ok, ifOk_ok]
  refine ⟨?_, rest⟩
  rw [e1, e, dec, List.map_map, nats]
  congr 3
  exact List.map_congr_left fun x _ => (Nat.mod_eq_of_lt x.hBounds).symm

end Refine.Aggregate.Load.Dec
