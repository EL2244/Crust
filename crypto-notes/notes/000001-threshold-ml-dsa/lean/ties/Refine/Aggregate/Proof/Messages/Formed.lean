import Refine.Aggregate.Proof.AbsMsgs
import Refine.Aggregate.Proof.Messages.Loop
import Refine.Aggregate.Proof.Messages.MathSteps
import Rust.AggregateVerify.Funs.MessageForms
open Aggregate.Iop.MessageClaim aggregate_verify.api.message aggregate_verify.padding

namespace Refine.Aggregate.Messages
open Aeneas Aeneas.Std Result Aggregate.Iop Refine.Aggregate.Codes aggregate_verify

theorem bvs_set (l : List U64) (i : ℕ) (x : U64) : bvs (l.set i x) = (bvs l).set i (U64.bv x) := by
  simp [bvs, List.map_set]
theorem bvs_getD (l : List U64) (i : ℕ) (h : i < l.length) : (bvs l).getD i 0 = U64.bv l[i] := by
  simp [bvs, List.getD_eq_getElem?_getD, h]

@[step] theorem pad_spec (w : Array U64 27#usize) (len : Usize) (h : len.val ≤ 207) :
    padding.pad w len ⦃ r => bvs r.val = padM (bvs w.val) len.val ⦄ := by
  unfold padding.pad
  have hw : w.val.length = 27 := by simp
  step as ⟨i, hi⟩
  step as ⟨i1, hi1⟩
  step as ⟨i2, _, hi2⟩
  step as ⟨i3, hi3⟩
  step as ⟨i4, hi4⟩
  step as ⟨i5, _, hi5⟩
  step as ⟨x, back, _, hb⟩
  replace hi2 : U64.bv i2 = 0x1f#64 <<< i1.val := hi2
  replace hi5 : U64.bv i5 = U64.bv i4 ^^^ U64.bv i2 := hi5
  have h1 : bvs (back i5).val = (bvs w.val).set (len.val / 8)
      ((bvs w.val).getD (len.val / 8) 0 ^^^ 0x1f#64 <<< (8 * (len.val % 8))) := by
    rw [hb, Array.set_val_eq, bvs_set, hi5, hi2, hi4, hi1, hi, ← hi3, bvs_getD _ _ (by omega)]
  have hl : (back i5).val.length = 27 := by simp
  unfold padM
  rw [← h1]
  split
  · step as ⟨i6, _, hi6⟩
    step as ⟨i7, hi7⟩
    step as ⟨i8, _, hi8⟩
    step as ⟨r, hr⟩
    replace hi6 : U64.bv i6 = 0x80#64 <<< 56 := hi6
    replace hi8 : U64.bv i8 = U64.bv i7 ^^^ U64.bv i6 := hi8
    rw [if_pos (by scalar_tac), hr, Array.set_val_eq, bvs_set, hi8, hi7, hi6, bvs_getD _ _ (by omega)]
    rfl
  · step as ⟨i6, hi6⟩
    step as ⟨i7, _, hi7⟩
    step as ⟨i8, _, hi8⟩
    step as ⟨w2, hw2⟩
    step as ⟨r, hr⟩
    replace hi7 : U64.bv i7 = 0x80#64 <<< 56 := hi7
    replace hi8 : U64.bv i8 = U64.bv i6 ^^^ U64.bv i7 := hi8
    rw [if_neg (by scalar_tac), hr, hw2, Array.set_val_eq, Array.set_val_eq, bvs_set, bvs_set, hi8, hi7, hi6,
      bvs_getD _ _ (by omega)]
    rfl

theorem setSlice_zeros {α : Type} (pre s : List α) (k : ℕ) (z : α) (h : s.length ≤ k) :
    (pre ++ List.replicate k z).setSlice! pre.length s = (pre ++ s) ++ List.replicate (k - s.length) z := by
  simp [List.setSlice!, Nat.min_eq_left h, List.drop_append]

@[step] theorem padded_spec (len : Usize) (body : Slice U64) (h : len.val ≤ 207) (hb : body.length ≤ 26) :
    padded len body ⦃ r => ∀ i < 27, (bvs r.val).getD i 0 = (bvs body.val).getD i 0 ^^^ padW len.val i ⦄ := by
  unfold padded
  step as ⟨s, back, _, hs, hback⟩
  step as ⟨s1, hs1⟩
  step as ⟨r, hr⟩
  have hv : (back s1).val = body.val ++ List.replicate (27 - body.val.length) 0#u64 := by
    rw [hback, hs1, Array.repeat_val]
    exact setSlice_zeros [] body.val 27 _ (by scalar_tac)
  have hg : ∀ j, (bvs (back s1).val).getD j 0 = (bvs body.val).getD j 0 := by
    intro j
    rw [hv]
    simp only [bvs, List.map_append, List.map_replicate, List.getD_eq_getElem?_getD]
    by_cases c : j < body.val.length
    · rw [List.getElem?_append_left (by simpa using c)]
    · rw [List.getElem?_append_right (by simpa using c), List.getElem?_replicate,
        List.getElem?_eq_none (l := List.map _ _) (by simpa using c)]
      split <;> rfl
  rw [hr, padM_getD _ _ _ (by simp) (by rw [hg]; exact List.getD_eq_default _ _ (by simpa using hb)) h, hg]

def Fills (a : Array U8 208#usize) (M : List (Fin 256)) : Prop := ∀ p < 208, (a.val[p]!).val = (M.getD p 0).val

theorem Fills.ok {a : Array U8 208#usize} {M : List (Fin 256)} (h : Fills a M) (len : Usize)
    (w : Array U64 27#usize) (hM : M.length ≤ 207) (hl : len.val = M.length) (hw : bvs w.val = selWords M) :
    MessageOk ⟨len, w, a⟩ ∧ msgOf ⟨len, w, a⟩ = M := by
  have ha : a.val.length = 208 := by simp
  have e : msgOf ⟨len, w, a⟩ = M := by
    apply List.ext_getElem
    · simp [msgOf]; omega
    · intro p h1 h2
      apply Fin.ext
      have := h p (by omega)
      rw [List.getD_eq_getElem _ _ h2, getElem!_pos a.val p (by omega)] at this
      simpa [msgOf, bytes] using this
  refine ⟨⟨by simpa [hl] using hM, fun b hb => ?_, by rw [e]; exact hw⟩, e⟩
  obtain ⟨p, hp, rfl⟩ := List.getElem_of_mem hb
  simp only [List.length_drop, ha] at hp
  have := h (len.val + p) (by omega)
  rw [getD_of_le _ _ (by omega), getElem!_pos a.val _ (by omega)] at this
  rw [List.getElem_drop]
  scalar_tac

theorem fromLE_eq (a : Array U8 8#usize) (x : U64) (hx : x.bv = (BitVec.fromLEBytes (a.val.map U8.bv)).cast (by simp)) :
    x.bv = leW fun k => (a.val[k]!).val := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  have ha : a.val.length = 8 := by simp
  rw [leW_bit, hx, BitVec.getLsbD_cast, decide_eq_true hj, Bool.true_and, BitVec.getLsbD_eq_getElem (by simp; omega),
    BitVec.fromLEBytes_getElem _ _ (by simp; omega), getElem!_pos a.val _ (by omega), List.getElem_map]
  rfl

theorem read_words_spec (w : Array U64 27#usize) (a : Array U8 208#usize) (n : Usize) (hn : n.val ≤ 26) :
    api.message.read_words w a n ⦃ r => ∀ j < 27, (bvs r.val).getD j 0 =
      if j < n.val then leW fun k => (a.val[8 * j + k]!).val else (bvs w.val).getD j 0 ⦄ := by
  unfold api.message.read_words api.message.read_words_loop
  refine range_loop _ n (fun i r => i ≤ n.val ∧ ∀ j < 27, (bvs r.val).getD j 0 =
      if j < i then leW fun k => (a.val[8 * j + k]!).val else (bvs w.val).getD j 0) _ ?_ ?_ _ _ (by simp)
  · rintro i it it' r hi ⟨_, h⟩ e
    simp only [api.message.read_words_loop.body, e, bind_tc_ok]
    step as ⟨s, back, hs, hback⟩
    step as ⟨i1, h1⟩
    step as ⟨i2, h2⟩
    step as ⟨i3, h3⟩
    step as ⟨s1, hs1, hs1'⟩
    step as ⟨s2, hs2⟩
    step as ⟨v, hv⟩
    step as ⟨r', hr'⟩
    refine .inl ⟨_, rfl, by omega, fun j hj => ?_⟩
    have hl : (back s2).val = s1.val := by rw [hback, Array.from_slice_val _ _ (by simp [hs2, hs1']; omega), hs2]
    rw [hr', Array.set_val_eq, bvs_set, getD_set _ _ _ _ (by simp; omega)]
    split_ifs with c1 c2 c3
    · rw [fromLE_eq _ _ hv, hl, hs1, c1]
      refine leW_congr fun k hk => ?_
      have : a.val.length = 208 := by simp
      rw [h1]
      simp_lists
    · omega
    · rw [h j hj, if_pos (by omega)]
    · rw [h j hj, if_neg (by omega)]
  · rintro it it' r k hk ⟨h0, h⟩ e
    simp only [api.message.read_words_loop.body, e, bind_tc_ok]
    exact ⟨_, rfl, by rw [show n.val = k by omega]; exact h⟩

theorem bytes_getD (l : List U8) (p : ℕ) : ((bytes l).getD p 0).val = (l[p]!).val := by
  by_cases h : p < l.length
  · simp [bytes, List.getD_eq_getElem?_getD, h]
  · rw [List.getD_eq_default _ _ (by simpa using h), getElem!_neg l p h]; rfl

theorem fills_zeros {a : Array U8 208#usize} {L : List U8} {k : ℕ} (h : a.val = L ++ List.replicate k 0#u8) :
    Fills a (bytes L) := by
  intro p _
  rw [← bytes_getD, h]
  simp only [bytes, List.map_append, List.map_replicate, List.getD_eq_getElem?_getD]
  by_cases c : p < L.length
  · rw [List.getElem?_append_left (by simpa using c)]
  · rw [List.getElem?_append_right (by simpa using c), List.getElem?_replicate,
      List.getElem?_eq_none (l := List.map _ _) (by simpa using c)]
    split <;> rfl

def Made (M : List (Fin 256)) : core.result.Result Message api.message.TooLong → Prop
  | .Ok m => M.length ≤ 207 ∧ MessageOk m ∧ msgOf m = M
  | .Err _ => 207 < M.length

@[step] theorem made_spec (form : U8) (ctx rest : Slice U8) : Message.made form ctx rest
    ⦃ r => Made (byte form :: Fin.ofNat 256 ctx.length :: (bytes ctx.val ++ bytes rest.val)) r ⦄ := by
  unfold Message.made U8.Insts.CoreConvertTryFromUsizeTryFromIntError.try_from core.num.tryFromUScalar
  have hmax : api.message.MAX_M_PRIME.val = 207 := by unfold api.message.MAX_M_PRIME; rfl
  have h8 : UScalar.max .U8 = 255 := by simp; scalar_tac
  by_cases c : ctx.len.val ≤ UScalar.max .U8
  swap
  · simp only [if_neg c, bind_tc_ok, core.result.Result.map_err,
      Message.made.closure.Insts.CoreOpsFunctionFnOnceTupleTryFromIntErrorTooLong.call_once,
      core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual, core.convert.FromSame.from]
    simp [Made] at c ⊢
    scalar_tac
  simp only [if_pos c, bind_tc_ok, core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch]
  split
  · simp [Made]; scalar_tac
  step as ⟨i3, h3⟩
  step as ⟨i5, h5⟩
  split
  · simp [Made]; scalar_tac
  step as ⟨i7, h7⟩
  step as ⟨i9, h9⟩
  have hn : i9.val = 2 + ctx.val.length + rest.val.length := by scalar_tac
  have hn' : i9.val ≤ 207 := by scalar_tac
  step as ⟨s, b0, _, hs, hb0⟩
  step as ⟨s1, hs1⟩
  step as ⟨s2, hs2⟩
  step as ⟨i11, h11⟩
  step as ⟨s3, b1, _, hs3, hb1⟩
  step as ⟨s4, hs4⟩
  · rw [hs3, h11]; simp
  step as ⟨i13, h13⟩
  step as ⟨s5, b2, _, hs5, hb2⟩
  step as ⟨s6, hs6⟩
  · rw [hs5, hn, h13]; simp
  step as ⟨i14, h14⟩
  have e0 : (b0 s2).val = [form, UScalar.cast .U8 ctx.len] ++ List.replicate 206 0#u8 := by
    rw [hb0, hs2, hs1, Array.repeat_val]
    exact setSlice_zeros [] _ 208 _ (by simp)
  have e1 : (b1 s4).val = ([form, UScalar.cast .U8 ctx.len] ++ ctx.val) ++ List.replicate (206 - ctx.val.length) 0#u8 := by
    rw [hb1, hs4, e0]
    exact setSlice_zeros [_, _] _ 206 _ (by omega)
  have e2 : (b2 s6).val = (([form, UScalar.cast .U8 ctx.len] ++ ctx.val) ++ rest.val) ++
      List.replicate (206 - ctx.val.length - rest.val.length) 0#u8 := by
    rw [hb2, hs6, e1, show i13.val = ([form, UScalar.cast .U8 ctx.len] ++ ctx.val).length by simp [h13]; omega]
    exact setSlice_zeros _ _ _ _ (by omega)
  have hf := fills_zeros e2
  have hM : bytes (([form, UScalar.cast .U8 ctx.len] ++ ctx.val) ++ rest.val) =
      byte form :: Fin.ofNat 256 ctx.length :: (bytes ctx.val ++ bytes rest.val) := by
    simp only [bytes, List.map_append, List.map_cons, List.cons_append, List.nil_append]
    congr 2
    apply Fin.ext
    rw [byte_val, UScalar.cast_val_eq, Fin.val_ofNat]
    rfl
  rw [hM] at hf
  generalize byte form :: Fin.ofNat 256 ctx.length :: (bytes ctx.val ++ bytes rest.val) = M at hf hM ⊢
  have hl : i9.val = M.length := by rw [← hM, hn]; simp; omega
  step with read_words_spec as ⟨a5, h5⟩
  step as ⟨a6, h6⟩
  refine ⟨by omega, hf.ok _ _ (by omega) hl ?_⟩
  rw [h6, hl]
  refine padM_eq_selWords _ _ (by simp) (by omega) fun j hj => ?_
  rw [h5 j hj]
  split_ifs with c1
  · rw [bodyW_eq]
    exact leW_congr fun k hk => by rw [hf _ (by omega)]
  · rw [bodyW_of_le _ _ (by unfold nw; omega), bvs_getD _ _ (by simpa using hj)]
    simp only [Array.repeat_val, List.getElem_replicate]
    rfl

@[step] theorem formed_new_spec (ctx msg : Slice U8) : Message.new ctx msg
    ⦃ r => Made (0 :: Fin.ofNat 256 ctx.length :: (bytes ctx.val ++ bytes msg.val)) r ⦄ :=
  made_spec 0#u8 ctx msg

def oid (f : api.message.PreHash) : List (Fin 256) :=
  [0x06, 0x09, 0x60, 0x86, 0x48, 0x01, 0x65, 0x03, 0x04, 0x02,
    match f with | .Sha512 => 3 | .Sha3_512 => 10 | .Shake256 => 12]

theorem prehashed_tail (ctx : Slice U8) (d : Array U8 64#usize) (a : Array U8 75#usize) (i : U8) (pre : List U8)
    (hp : pre.length = 10) (ha : a.val = pre ++ List.replicate 65 0#u8) :
    (do
      let rest2 ← Array.update a 10#usize i
      let (s3, back) ← core.array.Array.index_mut (core.ops.index.IndexMutSlice
        (core.slice.index.SliceIndexRangeFromUsizeSlice U8)) rest2 { start := 11#usize }
      let s4 ← lift (Array.to_slice d)
      let s5 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s3 s4
      let s6 ← lift (Array.to_slice (back s5))
      Message.made 1#u8 ctx s6)
    ⦃ r => Made (1 :: Fin.ofNat 256 ctx.length :: (bytes ctx.val ++ (bytes (pre ++ [i]) ++ bytes d.val))) r ⦄ := by
  step as ⟨r2, h2⟩
  step as ⟨s3, back, _, hs3, hb⟩
  step as ⟨s4, h4⟩
  step as ⟨s5, h5⟩
  step as ⟨s6, h6⟩
  have e1 : r2.val = (pre ++ [i]) ++ List.replicate 64 0#u8 := by
    rw [h2, Array.set_val_eq, ha, List.set_append_right _ _ (by simp [hp]), List.append_assoc]
    simp only [show (10#usize).val - pre.length = 0 by simp [hp]]
    rfl
  have e : s6.val = (pre ++ [i]) ++ d.val := by
    have := setSlice_zeros (pre ++ [i]) d.val 64 0#u8 (by simp)
    rw [show (pre ++ [i]).length = 11 by simp [hp], show 64 - d.val.length = 0 by simp] at this
    rw [h6, Array.val_to_slice, hb, h5, h4, e1, Array.val_to_slice]
    exact this.trans (List.append_nil _)
  refine WP.spec_mono (made_spec _ _ _) fun r hr => ?_
  rw [e] at hr
  simp only [bytes, List.map_append] at hr ⊢
  exact hr

@[step] theorem prehashed_spec (ctx : Slice U8) (f : api.message.PreHash) (d : Array U8 64#usize) :
    Message.prehashed ctx f d
    ⦃ r => Made (1 :: Fin.ofNat 256 ctx.length :: (bytes ctx.val ++ (oid f ++ bytes d.val))) r ⦄ := by
  unfold Message.prehashed
  step as ⟨s, back, _, hs, hb⟩
  step as ⟨s1, h1⟩
  step as ⟨s2, h2⟩
  have e : (back s2).val = [6#u8, 9#u8, 96#u8, 134#u8, 72#u8, 1#u8, 101#u8, 3#u8, 4#u8, 2#u8] ++
      List.replicate 65 0#u8 := by
    rw [hb, h2, h1, Array.repeat_val]
    exact setSlice_zeros [] _ 75 _ (by simp)
  cases f <;> simp only [bind_tc_ok] <;> exact prehashed_tail ctx d _ _ _ rfl e

theorem again_loop_spec (body : Slice U64) (M : List (Fin 256)) (hb : bvs body.val = chunks8 M) (n : Usize)
    (hn : n.val = body.val.length) (h26 : n.val ≤ 26) :
    Message.again_loop ⟨0#usize, n⟩ body (Array.repeat 208#usize 0#u8) ⦃ a => Fills a M ⦄ := by
  unfold Message.again_loop
  have hw : nw M.length = n.val := by rw [← chunks8_length, ← hb, hn, bvs_length]
  refine range_loop _ n (fun i a => i ≤ n.val ∧ ∀ p < 208,
      (a.val[p]!).val = if p < 8 * i then (M.getD p 0).val else 0) _ ?_ ?_ _ _ ⟨by simp, fun p hp => ?_⟩
  · rintro i it it' a hi ⟨_, h⟩ e
    simp only [Message.again_loop.body, e, bind_tc_ok]
    step as ⟨i1, h1⟩
    step as ⟨i2, h2⟩
    step as ⟨i3, h3⟩
    step as ⟨s, back, _, hs, hback⟩
    step as ⟨x, hx⟩
    step as ⟨y, hy⟩
    step as ⟨s1, hs1⟩
    step as ⟨s2, hs2⟩
    refine .inl ⟨_, rfl, by omega, fun p hp => ?_⟩
    have ha : a.val.length = 208 := by simp
    have hyl : y.val.length = 8 := by simp
    rw [hback, hs2, hs1, Array.val_to_slice, h1]
    by_cases c : 8 * i.val ≤ p ∧ p < 8 * i.val + 8
    · rw [List.getElem!_setSlice!_middle _ _ _ _ (by omega), if_pos (by omega)]
      have hbw : U64.bv x = bodyW M i.val := by rw [bodyW, ← hb, bvs_getD _ _ (by omega), hx]
      apply Nat.eq_of_testBit_eq
      intro t
      by_cases ht : t < 8
      · have h64 := bodyW_bit M i.val (8 * (p - 8 * i.val) + t)
        rw [decide_eq_true (by omega), Bool.true_and, show 8 * i.val + (8 * (p - 8 * i.val) + t) / 8 = p by omega,
          show (8 * (p - 8 * i.val) + t) % 8 = t by omega] at h64
        rw [← h64, ← hbw, getElem!_pos y.val _ (by omega), BitVec.getLsbD_eq_getElem (by omega),
          ← BitVec.toLEBytes_getElem_testBit _ _ _ (by simp; omega) (by omega)]
        simp only [hy, List.getElem_map]
        rfl
      · have h1 : ∀ x : ℕ, x < 256 → x.testBit t = false := fun x hx =>
          Nat.testBit_lt_two_pow (lt_of_lt_of_le hx (by
            calc 256 = 2 ^ 8 := by norm_num
              _ ≤ 2 ^ t := Nat.pow_le_pow_right (by norm_num) (by omega)))
        rw [h1 _ (by scalar_tac), h1 _ (Fin.isLt _)]
    · rw [List.getElem!_setSlice!_same _ _ _ _ (by omega), h p hp]
      split_ifs <;> first | rfl | omega
  · rintro it it' a k hk ⟨h0, h⟩ e
    simp only [Message.again_loop.body, e, bind_tc_ok]
    refine ⟨_, rfl, fun p hp => ?_⟩
    rw [h p hp]
    split_ifs with c
    · rfl
    · rw [getD_of_le _ _ (by unfold nw at hw; omega)]; rfl
  · rw [Array.repeat_val, List.getElem!_eq_getElem?_getD, List.getElem?_replicate, if_pos (by exact hp),
      if_neg (by simp)]
    rfl

@[step] theorem again_spec (len : Usize) (body : Slice U64) (M : List (Fin 256)) (hM : M.length ≤ 207)
    (hl : len.val = M.length) (hb : bvs body.val = chunks8 M) :
    Message.again len body ⦃ m => MessageOk m ∧ msgOf m = M ⦄ := by
  unfold Message.again
  have hw : body.val.length ≤ 26 := by
    rw [← bvs_length, hb, chunks8_length]; unfold nw; omega
  step as ⟨s, hs⟩
  step as ⟨i2, h2⟩
  step as ⟨i3, h3⟩
  have h26 : i2.val = 26 := by
    have : s.val.length = 208 := by rw [hs, Array.val_to_slice]; exact Array.length_eq _
    scalar_tac
  have hn : i3.val = body.val.length := by scalar_tac
  step with again_loop_spec body M hb i3 hn (by omega) as ⟨a, ha⟩
  step as ⟨w, hw'⟩
  refine ha.ok _ _ hM hl ?_
  rw [selWords_eq _ hM]
  apply List.ext_getElem
  · simp
  · intro j h1 h2
    have hj : j < 27 := by simpa using h2
    rw [← List.getD_eq_getElem _ 0 h1, hw' j hj, hb, hl]
    simp [bodyW]

@[step] theorem mprime_spec (m : Message) (h : MessageOk m) :
    Message.impl.mprime m ⦃ s => bytes s.val = msgOf m ∧ s.length = m.len.val ⦄ := by
  unfold Message.impl.mprime
  have := h.len
  step as ⟨s, h1, h2⟩
  exact ⟨by rw [h1, msgOf]; simp [List.slice], h2⟩

@[step] theorem words_spec (m : Message) : Message.impl.words m ⦃ w => w = m.words ⦄ := by
  simp [Message.impl.words]

end Refine.Aggregate.Messages
