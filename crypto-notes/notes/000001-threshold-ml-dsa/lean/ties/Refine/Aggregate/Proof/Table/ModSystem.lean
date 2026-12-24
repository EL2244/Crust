import Refine.Aggregate.Proof.Opening.ModTop
import Refine.Aggregate.Proof.Table.ModAcc
import Refine.Aggregate.Proof.Table.System
open Aggregate.Reader aggregate_verify.outer.params aggregate_verify.outer.steps aggregate_verify.systems aggregate_verify.systems.system.System4

namespace Refine.Aggregate.Table.Mod
open Aeneas Aeneas.Std Result Aeneas.Std.WP Aggregate.Iop Aggregate.Iop.Compile Aggregate.Iop.Mod.Scheme aggregate_verify Refine.Aggregate.Table
open Aggregate.Iop.CompileOuter (Words)
open Aggregate.Iop.Fields (K E2 E4)
open Refine.Aggregate.Terms (ParseOk)
open Aggregate.Iop.Mod.Compiled (own kindOf pinOf)
open Refine.Aggregate (SysOk size)

theorem payload_size (F : Fixed Nw) (b : Cls) (com : Words Nw) (x : Names) : (payload F b com x).length = size b :=
  payload_length F b com x

theorem len_fits {b : Cls} (hb : table.lookup b.val ≠ none) :
    36 + 4 * nv b + size b ≤ 2 ^ (pinOf own b).ly.sl := by
  have := (class_fits b hb).2.2.2.2.2
  rwa [len, if_neg hb] at this

variable [X : aggregate_verify.Ext] {g : Cell Srt → Val}

def Accepts (g : Cell Srt → Val) (F : Fixed Nw) (kd : Kind) (c : Claimed) (proof : Slice U64) : Prop :=
  ((Aggregate.Reader.outerCheck (byte c.class) (sysOf F (byte c.class) (wds c.stmt.val)) kd (pinOf own (byte c.class)).cols
    (wds c.id.val) (wds c.stmt.val) (wds proof.val)).on g).isSome

theorem core_own_of (A : Prop) (F : Fixed Nw) (sys : system.System 4#usize) (kind : Usize)
    (c : Claimed) (proof : Slice U64) (com : Words Nw) (nm : Names) (acc : ℕ → Word)
    (hb : table.lookup (byte c.class).val ≠ none) (hA : CoreDecides A sys kind.val c proof)
    (h : SysOk F (byte c.class) sys kind.val)
    (hst : wds c.stmt.val = statement F com (byte c.class) nm acc) :
    check_own sys kind c proof ⦃ r =>
      Parsed (nv (byte c.class)) (wds c.stmt.val) A r ⦄ := by
  obtain ⟨-, ⟨k, hk, hK⟩, ⟨o, ho, -⟩, -⟩ := h
  have hc5 := hA k hk o ho
  obtain ⟨_, -, -, hlay, -, -, -, hnv, hpay, -⟩ := id hK
  obtain ⟨-, -, -, -, hsl, -⟩ := class_fits _ hb
  have hlen := len_fits hb
  obtain ⟨m1, m2, -⟩ := pin_small (byte c.class)
  have esl : k.lay.sl.val = (pinOf own (byte c.class)).ly.sl := congrArg Layout.sl hlay
  have el : c.stmt.val.length = 36 + 4 * nv (byte c.class) + k.payload.val := by
    rw [← wds_length, hst, statement_length, payload_size, hpay]
  rw [← hpay] at hlen
  have hok : ParseOk k.lay.sl.val k.acc_vars.val (wds c.stmt.val) := by
    rw [hnv, hst, parseOk_statement, payload_size, ← hpay, esl]
    exact ⟨hsl, hlen⟩
  have hget : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice Params) sys.params.deref kind =
      ok (some k) := by
    simp [core.slice.Slice.get, core.slice.index.Usize.get, Option.mem_def.1 hk]
  unfold check_own
  simp only [hget, Option.mem_def.1 ho, core.option.Option.ok_or, core.option.Option.as_ref,
    alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
  step with parsed_spec c.stmt k.acc_vars k.payload k.lay.sl (by rw [hnv, nv]; omega) (by rw [hnv, nv]; omega)
    as ⟨r, hr⟩
  cases r with
  | Err e => exact absurd ⟨hok, by rw [hnv, el]⟩ hr
  | Ok s =>
    simp only [bind_tc_ok]
    step with hc5 as ⟨r3, h3⟩
    rw [hnv] at hr
    cases r3 with
    | Ok u =>
      simp only [bind_tc_ok, spec_ok]
      exact ⟨h3.1 rfl, hr.2⟩
    | Err e =>
      simp only [bind_tc_ok, core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
        spec_ok]
      exact fun a => by cases h3.2 a

theorem core_params_with_of {T : Type} (A : Prop) (F : Fixed Nw)
    (inst : core.ops.function.FnOnce T (Slice (field.E 4#usize)) (Option (field.E 4#usize))) (held : T)
    (sys : system.System 4#usize) (kind : Usize) (c : Claimed) (proof : Slice U64)
    (com : Words Nw) (nm : Names) (acc : ℕ → Word) (hb : table.lookup (byte c.class).val ≠ none)
    (hA : CoreDecides A sys kind.val c proof) (h : SysOk F (byte c.class) sys kind.val)
    (hst : wds c.stmt.val = statement F com (byte c.class) nm acc)
    (hc : HeldOk (byte c.class) nm inst held) :
    check_with_accumulator inst sys kind c proof held ⦃ r =>
      Decides (A ∧ AccTrue F (byte c.class) (wds c.stmt.val) nm) r ⦄ := by
  unfold check_with_accumulator
  step with core_own_of A F sys kind c proof com nm acc hb hA h hst as ⟨r, hr⟩
  cases r with
  | Err e =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual, spec_ok]
    exact fun a => hr a.1
  | Ok s =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
    rw [hst]
    refine spec_mono (check_acc_spec F _ nm inst held sys kind.val s com acc h hc (hst ▸ hr.2.1)) fun r h => ?_
    cases r with
    | Ok _ => exact ⟨hr.1, h⟩
    | Err _ => exact fun a => h a.2

omit X in
theorem guarded_of (F : Fixed Nw) (st : layout.Stack) (k : Params) (c : Claimed)
    (com : Words Nw) (nm : Names) (acc : ℕ → Word)
    (hb : table.lookup (byte c.class).val ≠ none) (hs : StackOk (sysOf F (byte c.class) []) st)
    (hK : ParamsOk (byte c.class) (size (byte c.class)) k)
    (hty : c.ty.val = 0) (hst : wds c.stmt.val = statement F com (byte c.class) nm acc) :
    Opening.Guarded k.lay.sl.val st.lty.val c := by
  obtain ⟨_, -, -, hlay, -, -, -, -, hpay, -⟩ := hK
  obtain ⟨-, -, hlty, -, -, -⟩ := class_fits _ hb
  have hlen := len_fits hb
  have esl : k.lay.sl.val = (pinOf own (byte c.class)).ly.sl := congrArg Layout.sl hlay
  have el : c.stmt.val.length = 36 + 4 * nv (byte c.class) + k.payload.val := by
    rw [← wds_length, hst, statement_length, payload_size, hpay]
  rw [← hpay] at hlen
  have h1 : c.stmt.val[1]!.val = 65535 := by
    have := wds_getD c.stmt.val 1
    rw [hst] at this
    exact (congrArg Fin.val this).symm
  have : st.lty.val = 4 := hs.2.2.trans hlty
  exact ⟨by omega, by rw [el, esl]; exact hlen, by omega, by rw [hty]; positivity, by omega, by omega⟩

theorem core_params_with_spec {T : Type} (I : Implements X g) (F : Fixed Nw)
    (inst : core.ops.function.FnOnce T (Slice (field.E 4#usize)) (Option (field.E 4#usize))) (held : T)
    (sys : system.System 4#usize) (kind : Usize) (c : Claimed) (proof : Slice U64) {kd : Kind}
    (com : Words Nw) (nm : Names) (acc : ℕ → Word) (hb : table.lookup (byte c.class).val ≠ none)
    (hkd : kindOf own (byte c.class) = some kd) (h : SysOk F (byte c.class) sys kind.val) (hty : c.ty.val = 0)
    (hst : wds c.stmt.val = statement F com (byte c.class) nm acc) (hp : proof.val.length ≤ 2 ^ 15)
    (hc : HeldOk (byte c.class) nm inst held)
    (hn : I.named (byte c.class) (wds c.id.val ++ 0 :: (wds c.stmt.val).tail)) :
    check_with_accumulator inst sys kind c proof held ⦃ r =>
      Decides (Accepts g F kd c proof ∧ AccTrue F (byte c.class) (wds c.stmt.val) nm) r ⦄ := by
  refine core_params_with_of _ F inst held sys kind c proof com nm acc hb (fun k hk o ho => ?_) h hst hc
  obtain ⟨hs, ⟨k', hk', hK⟩, ⟨o', ho', hO⟩, -⟩ := h
  cases Option.mem_unique hk hk'
  cases Option.mem_unique ho ho'
  have hg := guarded_of F sys.stack k c com nm acc hb hs hK hty hst
  exact Opening.Mod.outerCheck_spec I F k sys.stack c proof o.val hK hkd hs hO hty hg hp hn

end Refine.Aggregate.Table.Mod
