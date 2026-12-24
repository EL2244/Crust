import Refine.Aggregate.Proof.Check.MathCover
import Refine.Aggregate.Proof.Check.ModHeader
import Refine.Aggregate.Proof.Check.Open
open Aggregate.Iop.KeyLists Aggregate.Reader Aggregate.Reader.Mod aggregate_verify.api.open_error aggregate_verify.header

namespace Refine.Aggregate.Check.Mod
open Aggregate.Iop.Mod.Scheme Refine.Aggregate.Check
open Aggregate.Iop.CompileOuter hiding kindOf pinOf game Lost Unsound wordBuild
open Aggregate.Iop.Entries (Bytes Entry Call listed gives)
open Aggregate.Iop.KeyLists (Addr Salt Dig7 Lst addr tr wd saltOf bitWords Short207 Solver)
open Aggregate.Iop.Mod.Compiled (own kindOf pinOf)
open Aggregate.Iop.Mod.Indices (classOf)
open Aeneas Aeneas.Std Result Aeneas.Std.WP Finset Aggregate.Iop Aggregate.Iop.Compile aggregate_verify Refine.Aggregate.Math.Check
open aggregate_verify.forms.two_layer (Asked)
open aggregate_verify.signers (Signers)
open aggregate_verify.api.need (Need)

def OpenKinds (b : Slice U8) (named : Prop) (r : core.result.Result Header OpenError) : Prop :=
  (r matches .Err .UnknownVersion ↔ (0 < b.length ∧ b.length ≤ 8 * (15 + 2 ^ 16) ∧ 8 ∣ b.length) ∧
      ¬ (bytes b.val).head? = some 0x7d) ∧
    (r matches .Err .WrongId ↔ (0 < b.length ∧ b.length ≤ 8 * (15 + 2 ^ 16) ∧ 8 ∣ b.length) ∧
      (bytes b.val).head? = some 0x7d ∧ ¬ named)

theorem kinds_early {b : Slice U8} {named : Prop}
    (h : ¬ (0 < b.length ∧ b.length ≤ 8 * (15 + 2 ^ 16) ∧ 8 ∣ b.length)) : OpenKinds b named (.Err .Malformed) := by
  simp only [OpenKinds]; constructor <;> simp only [Bool.false_eq_true, false_iff] <;> tauto

theorem kinds_late {b : Slice U8} {named : Prop} {r : core.result.Result Header OpenError}
    (ho : (bytes b.val).head? = some 0x7d) (hn : named) (hr : r = .Err .Malformed ∨ ∃ c, r = .Ok c) : OpenKinds b named r := by
  simp only [OpenKinds]; rcases hr with rfl | ⟨c, rfl⟩ <;> constructor <;> simp only [Bool.false_eq_true, false_iff] <;> tauto

theorem kinds_unknown {b : Slice U8} {named : Prop} (hs : 0 < b.length ∧ b.length ≤ 8 * (15 + 2 ^ 16) ∧ 8 ∣ b.length)
    (ho : ¬ (bytes b.val).head? = some 0x7d) : OpenKinds b named (.Err .UnknownVersion) := by
  have := hs.2.1; simp only [OpenKinds]; exact ⟨by simp [hs, ho]; simp [Slice.length] at this; omega, by simp [ho]⟩

theorem kinds_wrong {b : Slice U8} {named : Prop} (hs : 0 < b.length ∧ b.length ≤ 8 * (15 + 2 ^ 16) ∧ 8 ∣ b.length)
    (ho : (bytes b.val).head? = some 0x7d) (hn : ¬ named) : OpenKinds b named (.Err .WrongId) := by
  have := hs.2.1; simp only [OpenKinds]; exact ⟨by simp [ho], by simp [hs, ho, hn]; simp [Slice.length] at this; omega⟩

theorem com_refused2 {p : Prop} {R : Header → Prop} {e : OpenError} {K : _ → Prop} (h : ¬ p) (hk : K (.Err e)) :
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual Header
      (core.convert.FromSame OpenError) (.Err e) ⦃ r => Exact r p R ∧ K r ⦄ := by
  simpa [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual, Exact] using ⟨h, hk⟩

theorem low_byte_first (l : List (Fin 256)) : ((wordsOf l).getD 0 0).val % 2 ^ 8 = (l.getD 0 0).val := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_mod_two_pow, testBit_wordsOf]
  by_cases hj : j < 8
  · simp [hj, show j < 64 by omega, Nat.div_eq_of_lt hj, Nat.mod_eq_of_lt hj]
  · have : (l.getD 0 0).val < 2 ^ j := lt_of_lt_of_le (l.getD 0 0).isLt (Nat.pow_le_pow_right (n := 2) (by norm_num) (by omega : 8 ≤ j))
    have e : (l.getD 0 0).val.testBit j = false := Nat.testBit_lt_two_pow this
    simpa [hj, List.getD_eq_getElem?_getD] using e

variable [X : aggregate_verify.Ext] {g : Cell Srt → Val}

theorem open_spec (I : Implements X g) (b : Slice U8) (trusted : header.Id) :
    Header.«open» .Module b trusted ⦃ r =>
      Exact r (8 ∣ b.length ∧ Mod.Opens (headerOf b) ∧ fn trusted = cv (g (.keys (headerOf b)))) (fun c => HeaderIs g c (headerOf b)) ∧
      OpenKinds b (fn trusted = cv (g (.keys (headerOf b)))) r ⦄ := by
  have hlen : (headerOf b).1.length = min 262144 ((b.val.length + 7) / 8) := by simp [headerOf, cut, length_wordsOf]
  have hbound : Mod.Opens (headerOf b) → 15 ≤ (headerOf b).1.length ∧ (headerOf b).1.length ≤ 16143 := fun h => by
    have hl := h.2.2.2.2.1
    have := h.2.2.2.1
    split at hl <;> omega
  unfold Header.«open»
  simp only [core.slice.Slice.is_empty, com_max_bytes_eq, com_head_eq, bind_tc_ok, get_byte_module, lift]
  split
  · rename_i c0
    refine (WP.spec_ok _).2 ⟨fun h => ?_, kinds_early fun h => ?_⟩
    · have := hbound h.2.1
      scalar_tac
    · simp at c0; scalar_tac
  rename_i c0
  split
  · rename_i cm
    refine (WP.spec_ok _).2 ⟨fun h => ?_, kinds_early fun h => ?_⟩
    · have := hbound h.2.1
      scalar_tac
    · scalar_tac
  rename_i cm
  step as ⟨r, hr⟩
  cases r with
  | Err e =>
    simp only [core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok,
      Header.«open».closure.Insts.CoreOpsFunctionFnOnceTupleErrorOpenError.call_once]
    exact com_refused2 (fun h => hr h.1) (kinds_early fun h => hr h.2.2)
  | Ok v =>
  obtain ⟨h8, hv⟩ := hr
  replace hv : wds v.val = wordsOf (bytes b.val) := hv
  have hl : v.val.length = (b.val.length + 7) / 8 := by simpa [length_wordsOf] using congrArg List.length hv
  have hc : (headerOf b).1 = wds v.val := by
    rw [hv, headerOf, cut]; exact List.take_of_length_le (by rw [← hv, wds_length]; show _ ≤ 262144; scalar_tac)
  have hcut : cut (wds v.val) = headerOf b := by rw [hv]; rfl
  have hvals : vals (headerOf b) = u64s v.val := by rw [vals, hc, wds, u64s, List.map_map]; rfl
  generalize headerOf b = com at *
  simp only [core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
  step as ⟨w0, hw0⟩
  have hsz : 0 < b.length ∧ b.length ≤ 8 * (15 + 2 ^ 16) ∧ 8 ∣ b.length := ⟨by simp at c0; scalar_tac, by scalar_tac, h8⟩
  have hfirst : w0.val % 256 = ((bytes b.val).getD 0 0).val := by
    have e := low_byte_first (bytes b.val)
    rw [← hv] at e
    have : v.val.length ≠ 0 := by scalar_tac
    rw [List.getD_eq_getElem _ _ (by simp; omega)] at e
    simpa [wds, hw0] using e
  have hhead : (bytes b.val).head? = some ((bytes b.val).getD 0 0) := by
    cases hb : b.val with
    | nil => simp [Slice.length, hb] at hsz
    | cons x l => simp [bytes]
  have hours : (bytes b.val).head? = some 0x7d ↔ w0.val % 256 = 125 := by
    rw [hhead, hfirst, Option.some.injEq, Fin.ext_iff]; rfl
  have e0 : (vals com).getD 0 0 = w0.val := by
    rw [hvals, u64s, List.getD_eq_getElem _ _ (by simp; scalar_tac), List.getElem_map, hw0]
  have ho := opens_iff com
  have hs := indicesOf_eq com
  have hu := unitOf_iff com
  rw [e0] at ho hs hu
  by_cases c1 : UScalar.cast .U8 w0 = 125#u8
  swap
  · simp only [base.demand_eq, c1, decide_false, Bool.false_eq_true, if_false, bind_tc_ok]
    refine com_refused2 (fun h => c1 ?_) ?_
    · have := (ho.1 h.2.1).1
      scalar_tac
    · exact kinds_unknown hsz fun e => c1 (by have := hours.1 e; scalar_tac)
  have c1' : w0.val % 256 = 0x7d := by have := congrArg UScalar.val c1; simpa using this
  have fb : Version.from_byte 125#u8 = ok (some .Module) := rfl
  have hours' : (bytes b.val).head? = some 0x7d := hours.2 c1'
  simp only [base.demand_eq, c1, decide_true, if_true, bind_tc_ok, fb, core.option.Option.unwrap_or]
  have hd : v.deref.val = v.val := by simp [alloc.vec.Vec.deref]
  step with id_of_spec I _ (by rw [hd]; show _ ≤ 262144; scalar_tac) as ⟨id, hid⟩
  rw [hd, hcut] at hid
  step as ⟨b1, hb1⟩
  cases b1 with
  | false =>
    simp only [Bool.false_eq_true, if_false, bind_tc_ok]
    have hn : ¬ fn trusted = cv (g (.keys com)) := fun h => by simpa using hb1.2 (h.trans hid.symm)
    exact com_refused2 (fun h => hn h.2.2) (kinds_wrong hsz hours' hn)
  | true =>
  have ht := (hb1.1 rfl).trans hid
  simp only [if_true, bind_tc_ok]
  step as ⟨i5, hi5⟩
  step as ⟨n, hn⟩
  have en : n.val = listSize com := by rw [hs, hn]
  split
  · rename_i c
    refine (WP.spec_ok _).2 ⟨fun h => ?_, kinds_late hours' ht (.inl rfl)⟩
    have := (ho.1 h.2.1).2.1
    simp only [bne_iff_ne, ne_eq] at c
    exact c (by apply UScalar.eq_of_val_eq; simpa using this)
  rename_i c2
  have c2' : w0.val &&& 0xfffffe00 = 0 := by
    simp only [bne_iff_ne, ne_eq, not_not] at c2
    simpa using congrArg UScalar.val c2
  step with class_of_spec as ⟨o, hcl⟩
  rw [classForm_eq, en] at hcl
  cases o with
  | none =>
    simp only [core.option.Option.ok_or, bind_tc_ok]
    refine com_refused2 (K := OpenKinds b _) (fun h => ?_) (kinds_late hours' ht (.inl rfl))
    rw [if_pos (ho.1 h.2.1).2.2.1] at hcl
    cases hcl
  | some p =>
  obtain ⟨lc, ln⟩ := p
  have hr : 1 ≤ listSize com ∧ listSize com ≤ 16128 := by
    by_contra c; rw [if_neg c] at hcl; cases hcl
  rw [if_pos hr] at hcl
  have hcls : (⟨lc.val, ln.val⟩ : Shape) = classOf (listSize com) := by
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hcl
    rw [hcl.1, hcl.2]
  have hvl : com.1.length = v.val.length := by rw [hc, wds_length]
  have eu : (i5 &&& 1#u64 = 1#u64) ↔ unitOf com := by
    rw [hu, ← hi5]
    exact ⟨fun h => by simpa using congrArg UScalar.val h, fun h => by apply UScalar.eq_of_val_eq; simpa using h⟩
  have n32 : (UScalar.cast .U32 n).val = listSize com := by rw [← en]; scalar_tac
  simp only [core.option.Option.ok_or, bind_tc_ok, com_contains]
  by_cases u : unitOf com
  · simp only [eu.2 u, if_true, bind_tc_ok]
    step as ⟨i11, hi11⟩
    split
    · refine (WP.spec_ok _).2 ⟨fun h => ?_, kinds_late hours' ht (.inl rfl)⟩
      have := (ho.1 h.2.1).2.2.2.1
      rw [if_pos u] at this
      scalar_tac
    have l14 : v.val.length = 15 := by scalar_tac
    step as ⟨ws, hws⟩
    have : ws.val = [] := by rw [hws]; simp [l14]
    have w0' : weights com = [] := by simp [weights, hvl, l14]
    have op : Mod.Opens com := ho.2 ⟨c1', c2', hr, by rw [if_pos u, hvl, l14], by simp [w0'], fun c => c.1 u, fun c => absurd u c⟩
    simp only [this, u64s, List.map_nil, List.not_mem_nil, decide_false, Bool.false_eq_true, if_false]
    simp only [if_true]
    refine (WP.spec_ok _).2 ⟨⟨⟨h8, op, ht⟩, op, rfl, hc.symm, n32, hcls, ?_, hid⟩, kinds_late hours' ht (.inr ⟨_, rfl⟩)⟩
    rw [totalOf_eq op.2.2.2.2.1, if_pos u, en]
  · simp only [mt eu.1 u, if_false, bind_tc_ok]
    have ez : (UScalar.cast .Usize n).val = listSize com := by rw [← en]; exact com_cast_usize n (by omega)
    step as ⟨i11, hi11⟩
    split
    · refine (WP.spec_ok _).2 ⟨fun h => ?_, kinds_late hours' ht (.inl rfl)⟩
      have := (ho.1 h.2.1).2.2.2.1
      rw [if_neg u] at this
      scalar_tac
    have l14 : v.val.length = 15 + listSize com := by scalar_tac
    step as ⟨ws, hws⟩
    have ew : u64s ws.val = weights com := by rw [hws, weights, hvals, u64s, u64s, List.map_drop]
    rw [ew]
    split
    · rename_i c
      exact (WP.spec_ok _).2 ⟨fun h => (ho.1 h.2.1).2.2.2.2.1 (by simpa using c), kinds_late hours' ht (.inl rfl)⟩
    rename_i c3
    simp only [Bool.false_eq_true, if_false]
    step as ⟨b3, hb3⟩
    have ea : (∀ x ∈ ws.val, x.val = 1) ↔ ∀ w ∈ weights com, w = 1 := by rw [← ew]; simp [u64s]
    split
    · rename_i c
      exact (WP.spec_ok _).2 ⟨fun h => (ho.1 h.2.1).2.2.2.2.2.1 ⟨u, ea.1 (hb3.1 c)⟩, kinds_late hours' ht (.inl rfl)⟩
    rename_i c4
    step as ⟨o1, ho1⟩
    rw [ew] at ho1
    cases o1 with
    | none =>
      simp only [bind_tc_ok]
      refine com_refused2 (K := OpenKinds b _) (fun h => ?_) (kinds_late hours' ht (.inl rfl))
      rw [if_pos ((ho.1 h.2.1).2.2.2.2.2.2 u)] at ho1
      cases ho1
    | some t =>
      have lt : (weights com).sum < 2 ^ 64 := by by_contra c; rw [if_neg c] at ho1; cases ho1
      rw [if_pos lt] at ho1
      have op : Mod.Opens com := ho.2 ⟨c1', c2', hr, by rw [if_neg u, hvl, l14], by simpa using c3,
        fun c => c4 (hb3.2 (ea.2 c.2)), fun _ => lt⟩
      simp only [bind_tc_ok]
      refine (WP.spec_ok _).2 ⟨⟨⟨h8, op, ht⟩, op, rfl, hc.symm, n32, hcls, ?_, hid⟩, kinds_late hours' ht (.inr ⟨_, rfl⟩)⟩
      rw [totalOf_eq op.2.2.2.2.1, if_neg u]
      simpa using ho1

def partsWords (root sigma weights : List U64) : List Word :=
  KeyLists.wd (0x7d + 2 ^ 8 * (if ∀ w ∈ weights, w.val = 1 then 1 else 0) + 2 ^ 32 * weights.length) ::
    wds root ++ wds sigma ++ if ∀ w ∈ weights, w.val = 1 then [] else wds weights

open Classical in
theorem from_parts_spec (I : Implements X g) (root : Slice U64) (sigma : Array U64 7#usize) (weights : Slice U64)
    (hr : root.length = 7) (h1 : 1 ≤ weights.length) (hn : weights.length ≤ 16128) (h0 : ∀ w ∈ weights.val, w.val ≠ 0)
    (ht : (u64s weights.val).sum < 2 ^ 64) : Header.from_parts .Module root sigma weights ⦃ r => ∃ c, r = some c ∧
      let com := cut (partsWords root.val sigma.val weights.val)
      HeaderIs g c com ∧ listSize com = weights.length ∧ ∀ j < weights.length, weightOf com j = weights.val[j]!.val ⦄ := by
  have hr' : root.val.length = 7 := hr
  have h1' : 1 ≤ weights.val.length := h1
  have hn' : weights.val.length ≤ 16128 := hn
  unfold Header.from_parts
  simp only [lift, bind_tc_ok, com_head_eq, get_byte_module]
  have en : (UScalar.cast .U64 weights.len).val = weights.val.length := by
    rw [UScalar.cast_val_eq]; apply Nat.mod_eq_of_lt; simp [UScalarTy.numBits]; omega
  generalize UScalar.cast .U64 weights.len = n at en
  step with class_of_spec as ⟨o, hcl⟩
  rw [classForm_eq, en, if_pos ⟨h1', hn'⟩] at hcl
  obtain ⟨⟨lc, ln⟩, rfl, hp⟩ := Option.map_eq_some_iff.1 hcl
  simp only [core.option.Option.Insts.CoreOpsTry_traitTry.branch, bind_tc_ok]
  step as ⟨u, hu⟩
  step as ⟨i4, hi4⟩
  step as ⟨i6, hi6⟩
  generalize hw : core.convert.num.FromU64U8.from 125#u8 ||| i4 ||| i6 = w0
  have ew : w0.val = 0x7d + 2 ^ 8 * (if u = true then 1 else 0) + 2 ^ 32 * weights.val.length := by
    have a6 : i6.val = 2 ^ 32 * weights.val.length := by
      rw [hi6, en, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by simp [U64.size, U64.numBits]; omega), mul_comm]
    have a4 : i4.val = 2 ^ 8 * (if u = true then 1 else 0) := by
      rw [hi4]; cases u <;> simp [core.convert.num.FromU64Bool.from, U64.size, U64.numBits]
    rw [← hw, UScalar.val_or, UScalar.val_or, a6, a4, core.convert.num.FromU64U8.from_val_eq, Nat.lor_comm, add_comm]
    cases u
    · exact (Nat.two_pow_add_eq_or_of_lt (b := 125) (by norm_num) _).symm
    · exact (Nat.two_pow_add_eq_or_of_lt (b := 381) (by norm_num) _).symm
  step with Table.extend_words_spec as ⟨r1, hr1⟩
  · simp [alloc.slice.Slice.into_vec, alloc.vec.Vec.val]; scalar_tac
  replace hr1 : r1.val = w0 :: root.val := by rw [hr1]; simp [alloc.slice.Slice.into_vec, alloc.vec.Vec.val]
  step with Table.extend_words_spec r1 sigma.to_slice (by simp [hr1]; scalar_tac) as ⟨r2, hr2⟩
  replace hr2 : r2.val = w0 :: root.val ++ sigma.val := by rw [hr2, hr1]; simp
  have l2 : r2.val.length = 15 := by simp [hr2, hr']
  rw [if_neg (by scalar_tac)]
  have hws : (if u = true then ok r2 else alloc.vec.Vec.extend_from_slice core.clone.CloneU64 r2 weights)
      ⦃ v => v.val = r2.val ++ if u = true then [] else weights.val ⦄ := by
    split
    · simp
    · refine Table.extend_words_spec _ _ ?_
      have : 16143 ≤ Usize.max := by
        clear * -
        scalar_tac
      omega
  step with hws as ⟨v, hv⟩
  have lv : v.val.length = 15 + if u = true then 0 else weights.val.length := by rw [hv]; cases u <;> simp [l2]
  have lv' : v.val.length ≤ 16143 := by split at lv <;> omega
  step as ⟨o1, ho1⟩
  rw [if_pos ht] at ho1
  obtain ⟨t, rfl, et⟩ := Option.map_eq_some_iff.1 ho1
  simp only [bind_tc_ok]
  have hd : v.deref.val = v.val := by simp [alloc.vec.Vec.deref]
  step with id_of_spec I _ (by rw [hd]; show _ ≤ 262144; omega) as ⟨id, hid⟩
  have pw : partsWords root.val sigma.val weights.val = wds v.val := by
    have : (∀ w ∈ weights.val, w.val = 1) = (u = true) := propext hu.symm
    simp only [partsWords, this]
    rw [← ew, Math.Check.wd_val, hv, hr2]
    cases u <;> simp [wds]
  refine ⟨_, rfl, ?_⟩
  rw [hd] at hid
  rw [pw]
  have hc : (cut (wds v.val)).1 = wds v.val := List.take_of_length_le (by rw [wds_length]; show _ ≤ 262144; omega)
  generalize cut (wds v.val) = com at hc hid
  have hvals : vals com = u64s v.val := by rw [vals, hc, wds, u64s, List.map_map]; rfl
  have e0 : (vals com).getD 0 0 = w0.val := by rw [hvals, hv, hr2]; rfl
  have a0 : (com.at 0).val = w0.val := by rw [← getD_vals, e0]
  have hs : listSize com = weights.val.length := by rw [listSize, a0, ew]; split <;> omega
  have eu : unitOf com ↔ u = true := by rw [unitOf, a0, ew]; cases u <;> simp <;> omega
  have hl : com.1.length = 15 + if unitOf com then 0 else listSize com := by
    rw [hc, wds_length, lv, hs]; simp only [eu]
  have ws : weights.val.length = (u64s weights.val).length := by simp [u64s]
  have ewt : ¬ u = true → Math.Check.weights com = u64s weights.val := fun c => by
    rw [Math.Check.weights, hvals, hv, if_neg c, u64s, List.map_append, List.drop_left' (by simp [l2])]; rfl
  have wj : ∀ j < weights.val.length, weightOf com j = weights.val[j]!.val := fun j hj => by
    rw [getElem!_pos weights.val j hj, weightOf]
    split
    · rename_i c; exact (hu.1 (eu.1 c) _ (List.getElem_mem hj)).symm
    · rename_i c
      rw [← getD_weights, ewt (mt eu.2 c), u64s, List.getD_eq_getElem _ _ (by simpa using hj), List.getElem_map]
  have tot : totalOf com = (u64s weights.val).sum := by
    rw [totalOf, hs, sum_eq_range, ← ws]
    refine sum_congr rfl fun j hj => ?_
    have hj' := mem_range.1 hj
    rw [wj j hj', getElem!_pos weights.val j hj', u64s, List.getD_eq_getElem _ _ (by simpa using hj'), List.getElem_map]
  have op : Mod.Opens com := by
    refine ⟨by rw [a0, ew]; split <;> omega, by rw [a0, ew]; split <;> omega, by omega, by omega, hl, fun j hj => ?_,
      fun c => ?_, by rw [tot]; exact ht⟩
    · rw [hs] at hj
      rw [wj j hj, getElem!_pos weights.val j hj]
      exact h0 _ (List.getElem_mem hj)
    · by_contra d
      refine c (eu.2 (hu.2 fun x hx => ?_))
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
      by_contra f
      exact d ⟨j, by omega, by rwa [wj j hj, getElem!_pos weights.val j hj]⟩
  refine ⟨⟨op, rfl, hc.symm, by rw [hs, ← en]; scalar_tac, ?_, by rw [tot]; exact et, hid⟩, hs, wj⟩
  simp only [Prod.mk.injEq] at hp
  rw [hs, hp.1, hp.2]

end Refine.Aggregate.Check.Mod
