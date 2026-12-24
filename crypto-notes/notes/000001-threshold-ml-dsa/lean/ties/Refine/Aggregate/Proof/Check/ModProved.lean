import Refine.Aggregate.Proof.Check.ModPicks
import Refine.Aggregate.Proof.Check.Proved
import Refine.Aggregate.Proof.Messages.Table
import Refine.Aggregate.Proof.Table.ModStmt
import Refine.Aggregate.Proof.Table.ModSystem
open Aggregate.Iop.KeyLists Aggregate.Reader Aggregate.Reader.Mod Refine.Aggregate.Messages Refine.Aggregate.Table Refine.Aggregate.Table.Mod aggregate_verify.forms.two_layer

namespace Refine.Aggregate.Check.Mod
open Aeneas Aeneas.Std Result Aeneas.Std.WP Finset Aggregate.Iop Aggregate.Iop.Compile Aggregate.Iop.Mod.Scheme aggregate_verify Refine.Aggregate.Check Refine.Aggregate.Math.Check
open Aggregate.Iop.CompileOuter (Words)
open Aggregate.Iop.Entries (Call)
open Aggregate.Iop.KeyLists (saltOf)
open Aggregate.Iop.Mod.Compiled (own kindOf pinOf)
open Aggregate.Iop.Mod.Indices (classOf)
open aggregate_verify.forms.two_layer (Asked)

variable {c : header.Header} {com : Words Nw}

def DigOk (F : Mod.Scheme.Fixed Nw) (com : Words Nw) {T : Type}
    (inst : core.ops.function.FnOnce T (Slice Picked) (alloc.vec.Vec (Array U64 7#usize))) (d : T) : Prop :=
  ∀ picks : Slice Picked, (∀ x ∈ picks.val, MessageListOk (held x)) → inst.call_once d picks ⦃ v =>
    v.val.map (fun a => wds a.val) =
      picks.val.map fun x => List.ofFn (F.dig (saltOf com) (MessageClaim.code (messagesOf (held x)))) ⦄

theorem held_ok {b : Cls} {n : ℕ} (hb : Serves b n) {T : Type} (inst) (call : Call)
    {v : List Entry} {es} (hv : Reads n v es) (hk : v.length = innerCount b) (hk4 : v.length ≤ 4)
    (spare : Usize) (hsp : spare.val = 64) (st : layout.Stack) (ln : Usize) (picks : Slice Picked) (of : Slice Usize)
    (hS : Shared (PickIs call n es) picks.val (nats of.val) v.length)
    (h1 : st.mu_max.val = (pinOf own b).MU) (h2 : st.m_max.val = (pinOf own b).M) (hl : ln.val = (classOf n).ln) :
    HeldOk b (names (classOf n) call es)
      (proved.closure.Insts.CoreOpsFunctionFnOnceTupleSharedSliceE4OptionE4 (T0 := T) inst)
      (spare, st, ln, picks, of) := by
  intro p hp _
  obtain ⟨f1, f2, -, -, -⟩ := class_fits b hb.1
  have hln := ln_le n
  have hcz : ln.val + 2 ≤ Mod.Scheme.cz b := by rw [hl]; unfold Mod.Scheme.cz; rw [hb.2.1]; split <;> omega
  have hof := hS.len
  rw [nats_length] at hof
  simp only [proved.closure.Insts.CoreOpsFunctionFnOnceTupleSharedSliceE4OptionE4.call_once,
    proved.closure.Insts.CoreOpsFunctionFnMutTupleSharedSliceE4OptionE4.call_mut,
    proved.closure.Insts.CoreOpsFunctionFnTupleSharedSliceE4OptionE4.call, table_of,
    bind_tc_ok, uncurry_apply_pair, Bool.false_eq_true, if_false, bind_assoc_eq]
  have hL : Lends Picked.Insts.CoreBorrowBorrowMessageList picks.val spare.val ln.val
      fun q => (picks.val[q]?.map fun x => messagesOf (held x)).getD [] := fun q hq => by
    obtain ⟨i, hi, ha, hb⟩ := hS.kept _ (List.getElem_mem hq)
    obtain ⟨hx, he⟩ := hv i hi
    have e : (held picks.val[q]).count.val = v[i].count.val := by
      rw [← listOf_length, hb, length_pick, ← he, hx.count]
    have := count_le hx
    have := hx.step4.2.2.1.card_pos
    have := hx.count
    exact ⟨_, borrow_eq _, ha, by simp [hq], by omega, by rw [hl, hsp]; omega⟩
  have hpt : ∀ x ∈ nats of.val, x < picks.length := fun x hx => by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    obtain ⟨y, hy, -⟩ := hS.points i (by rw [← hS.len]; exact hi)
    rw [List.getD_eq_getElem _ _ hi] at hy
    exact (List.getElem?_eq_some_iff.1 hy).1
  step with table_with_spec _ spare st ln picks of p _ (by omega) hL (hS.le.trans hk4) (by scalar_tac) hpt
    (by omega) (by omega) (by omega) (by omega) (by rw [h1, h2]; exact hp) as ⟨x, r, hr, hx⟩
  refine ⟨x, hr, ?_⟩
  rw [hx, h1, h2, hl, show of.length = v.length from hof, hsp, hb.2.1, ← hk]
  congr 1
  refine mtEntries_congr fun i hi => ?_
  obtain ⟨y, hy, -, e⟩ := hS.points i hi
  simp only [pt, hy, Option.map_some, Option.getD_some, e]
  rfl

theorem proved_spec [X : aggregate_verify.Ext] {g} (I : Implements X g) (F : Mod.Scheme.Fixed Nw) (h0 : HeaderIs g c com) (a : Asked)
    (ha : AskedOk a) (cls : U8) (hb : Serves (byte cls) (listSize com)) (v : Slice Entry) {es}
    (hv : Reads (listSize com) v.val es) (hk : v.length = innerCount (byte cls)) (h4 : v.length ≤ 4)
    (h5 : (classOf (listSize com)).Step5 v.length es (callOf a)) (words : Slice U8) (h8 : 8 ∣ words.length)
    (hw : words.length ≤ 2 ^ 18) (p : pins.SystemPin) (hkey : wds p.pin.key.val = List.ofFn (F.key (byte cls))) (t)
    (kind : Usize) (hkind : t.2.val.head? = some (some kind)) (hsys : SysOk F (byte cls) t.1 kind.val) {T : Type}
    (inst) (d : T) (hd : DigOk F com inst d) {kd} (hkd : kindOf own (byte cls) = some kd)
    (hn : I.named (byte cls) (List.ofFn (cv (g (.keys com))) ++ 0 :: (Mod.Scheme.statement F com (byte cls)
      (names (classOf (listSize com)) (callOf a) es) (pt (wordsOf (bytes words.val)))).tail)) :
    let s := classOf (listSize com)
    let w := wordsOf (bytes words.val)
    let nm := names s (callOf a) es
    let st := Mod.Scheme.statement F com (byte cls) nm (pt w)
    proved inst p t c a cls v words d ⦃ r => ExactK r (32 * (Mod.Scheme.cz (byte cls) + 24) ≤ words.length ∧
      Mod.Scheme.AccTrue F (byte cls) st nm ∧
      ((Aggregate.Reader.outerCheck (byte cls) (Mod.Scheme.sysOf F (byte cls) st) kd (pinOf own (byte cls)).cols (List.ofFn (cv (g (.keys com)))) st
        (w.drop (4 * (Mod.Scheme.cz (byte cls) + 24)))).on g).isSome) (∃ z, · = .Proof z) fun _ => True ⦄ := by
  intro s w nm st
  have h := HeaderOk.of h0
  obtain ⟨sys, kinds⟩ := t
  obtain ⟨f1, f2, f3, f4, -⟩ := class_fits (byte cls) hb.1
  have hsh := hb.2.1
  rw [hsh] at f4
  obtain ⟨⟨s1, s2, s3⟩, ⟨k, hk1, kd', -, -, -, -, -, -, -, hpay, -⟩, -⟩ := id hsys
  have hcl : (classOf (listSize com)).ln ≤ (classOf (listSize com)).lc ∧ (classOf (listSize com)).lc ≤ 14 := by
    rcases class_cases (listSize com) with ⟨_, e, _⟩ | ⟨_, _, e, _⟩ | ⟨_, e, _⟩ <;> rw [e] <;> simp
  have hln := ln_le (listSize com)
  have e1 := h.ln
  have e2 := h.lc
  have hcz : Mod.Scheme.cz (byte cls) ≤ 21 := by unfold Mod.Scheme.cz; split <;> omega
  have hp2 : 2 ^ c.ln.val ≤ 2 ^ 12 := Nat.pow_le_pow_right (by norm_num) (by omega)
  unfold proved
  simp only [uncurry_apply_pair, core.slice.Slice.first, deref_val, show kinds.val.head? = _ from hkind, bind_tc_ok,
    get_ln, get_lc, hw_eq, get_id_ref, get_id_words, pins.fields.Pin.key]
  have hum : 2 ^ 31 ≤ Usize.max := by scalar_tac
  step with wide_spec as ⟨ln, hln1⟩
  step as ⟨i3, hi3⟩
  step with wide_spec as ⟨height, hh⟩
  have hnb : ln.val < Usize.numBits := by
    have := System.Platform.numBits_eq; simp only [Usize.numBits, UScalarTy.numBits]; omega
  step as ⟨i5, hi5⟩
  have hi5' : i5.val = 2 ^ c.ln.val := by
    rw [hi5, hln1, Nat.one_shiftLeft]; exact Nat.mod_eq_of_lt (by scalar_tac)
  step as ⟨i6, hi6⟩
  step as ⟨i7, hi7⟩
  step as ⟨i9, hi9⟩
  have hi9' : i9.val ≤ 100 := by omega
  have hmul : v.length * i9.val ≤ 4 * 100 := Nat.mul_le_mul h4 hi9'
  step as ⟨stated, hst⟩
  obtain ⟨hkl, hke⟩ := List.getElem?_eq_some_iff.1 hk1
  rw [if_pos (by scalar_tac)]
  step as ⟨k', hk'⟩
  have hfit : k'.payload = stated := by
    apply UScalar.eq_of_val_eq
    rw [hk', hke, hpay, size, hsh, ← hk, hst, hi9, hi7, hh, hi3, hi6, hi5', e1, e2]
    simp
  simp only [hfit, decide_true, base.demand_eq, if_true, core.result.Result.map_err,
    core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
  step with accumulator_columns_spec as ⟨cols, hcols⟩
  rw [e1, f4] at hcols
  replace hcols : cols.val = Mod.Scheme.cz (byte cls) := hcols
  step with accumulator_words_spec cols (by rw [hcols]; omega) as ⟨i12, hi12⟩
  step as ⟨i13, hi13⟩
  have e13 : i13.val + 1 = 4 * (Mod.Scheme.cz (byte cls) + 24) := by rw [hi13, hi12, hcols]; omega
  step with acc_and_proof_spec words i13 h8 (by omega) as ⟨r2, hr2⟩
  rw [e13] at hr2
  rcases r2 with ⟨acc, proof⟩ | err
  swap
  · simp only [bind_tc_ok, core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      WP.spec_ok]
    exact ⟨fun hc => hr2.1 (by have := hc.1; omega), hr2.2⟩
  obtain ⟨hlen, hacc, hproof⟩ := hr2
  simp only [bind_tc_ok, uncurry_apply_pair] at hacc hproof ⊢
  step with picks_spec h a ha v hv h4 h5 as ⟨picks, of, r3, hr3, hS⟩
  subst hr3
  simp only [bind_tc_ok, uncurry_apply_pair]
  step with hd picks.deref (fun x hx => by
    rw [deref_val] at hx
    obtain ⟨i, -, e, -⟩ := hS.kept x hx
    exact e) as ⟨digs, hdigs⟩
  rw [deref_val] at hdigs
  have hof := hS.len
  rw [nats_length] at hof
  step with payload_of_spec F h v hv h4 of.deref digs.deref stated nm (by rw [Slice.length, deref_val]; exact hof)
    (fun _ _ => rfl) (fun i hi => by
      obtain ⟨y, hy, -, e⟩ := hS.points i hi
      have := congrArg (·[(nats of.val).getD i 0]?) hdigs
      simp only [List.getElem?_map, hy, Option.map_some, e] at this
      simp only [deref_val]
      exact Option.map_eq_some_iff.1 this) as ⟨pay, r4, hr4, hpayload⟩
  subst hr4
  have hpp : wds pay.val = payload F (byte cls) com nm := by
    rw [hpayload, payload_eq, hsh, ← hk]
  simp only [bind_tc_ok]
  step with salt_spec h as ⟨salt, hsalt⟩
  have hwl : w.length = words.length / 8 := by
    rw [length_wordsOf, bytes_length]; show (words.length + 7) / 8 = _; omega
  have hal : acc.val.length = 4 * (Mod.Scheme.cz (byte cls) + 24) := by
    rw [← wds_length, hacc, List.length_take]; show min _ w.length = _; omega
  step with expand_at_acc (byte cls) hb.1 sys.stack cols acc.deref (pt w) s1 s2 s3 hcols
    (by rw [deref_val, hcols, hal]) (fun i hi => by
      rw [deref_val, hacc]; exact (Math.Check.pt_take w i (by rw [hcols] at hi; exact hi)).symm) as ⟨acc1, hacc1⟩
  step with root_spec h as ⟨root, hroot⟩
  step as ⟨s8, hs8⟩
  step with level_spec as ⟨lvl, hlvl⟩
  have hs8' : wds s8.val = saltOf com := by rw [← hsalt, hs8]; simp
  step with statement_pins F (byte cls) com nm (pt w) lvl p.pin.key.to_slice root s8 acc1.deref pay.deref hlvl (by simpa using hkey) hroot
    hs8' (by rw [deref_val]; exact hacc1) (by rw [deref_val]; exact hpp) as ⟨stmt, hstmt⟩
  simp only [get_version, h.version, Address.spare_module, alloc.vec.Vec.index,
    core.slice.index.SliceIndexRangeFullSlice.index, bind_tc_ok]
  have hst2 : wds stmt.deref.val = st := by rw [deref_val, hstmt]
  have hheld := held_ok (T := T) hb inst (callOf a) hv hk h4 64#usize (by simp) sys.stack ln picks.slice of.slice hS
    s1 s2 (hln1.trans e1)
  step with core_params_with_spec I F _ _ sys kind ⟨cls, c.id, 0#u32, stmt.deref⟩ proof.deref com nm (pt w)
    hb.1 hkd hsys rfl hst2 (by
      rw [deref_val, ← wds_length, hproof, List.length_drop]; show w.length - _ ≤ _; omega) hheld (by
      have e : wds c.id.val = List.ofFn (cv (g (.keys com))) := by rw [← h0.2.2.2.2.2.2, wds_fn]
      simpa [e, hstmt, nm, w, s] using hn) as ⟨r5, hr5⟩
  rw [deref_val] at hst2
  simp only [Accepts, hst2, wds_fn, h0.2.2.2.2.2.2, deref_val, hproof] at hr5
  rcases r5 with _ | err
  · simp only [WP.spec_ok, ExactK, and_true]
    exact ⟨by omega, And.right hr5, And.left hr5⟩
  · simp only [proved.closure_1.Insts.CoreOpsFunctionFnOnceTupleErrorRefusal.call_once, bind_tc_ok,
      WP.spec_ok]
    exact ⟨fun hc => (show ¬ _ from hr5) ⟨hc.2.2, hc.2.1⟩, _, rfl⟩

end Refine.Aggregate.Check.Mod
