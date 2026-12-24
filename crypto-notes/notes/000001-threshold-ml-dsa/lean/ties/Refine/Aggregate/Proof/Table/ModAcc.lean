import Refine.Aggregate.Proof.Table.Acc
import Refine.Aggregate.Proof.Table.Accumulator
import Refine.Aggregate.Proof.Table.ModMathAcc
import Refine.Aggregate.Proof.Table.Parse
open Aggregate.Iop.ClaimFold Aggregate.Reader aggregate_verify.systems

namespace Refine.Aggregate.Table.Mod
open Aeneas Aeneas.Std Result Aeneas.Std.WP Aggregate.Iop Aggregate.Iop.Compile Aggregate.Iop.Mod.Scheme aggregate_verify Refine.Aggregate.Table
open Aggregate.Iop.CompileOuter (Words)
open Aggregate.Iop.Fields (K E2 E4)
open Refine.Aggregate.Terms (accPoint accValue)
open Aggregate.Iop.Mod.Compiled (own pinOf)
open Refine.Aggregate (SysOk)

def HeldOk {T : Type} (b : Cls) (nm : Names)
    (inst : core.ops.function.FnOnce T (Slice (field.E 4#usize)) (Option (field.E 4#usize))) (c : T) : Prop :=
  ∀ p : Slice (field.E 4#usize), p.val.length = nv b →
    Held (zOf (pinOf own b).MU (pinOf own b).M (cz b)) (fun k => pt4 p.val k) →
    inst.call_once c p ⦃ r => ∃ v, r = some v ∧
      toE4 v = entrySum (pinOf own b).MU (pinOf own b).M
        (MessageClaim.mtEntries (shape b).ln (innerCount b) fun i => word (nm i).2) fun k => pt4 p.val k ⦄

theorem fixed_e4 (F : Fixed Nw) : (F.e4 : (Fin 4 → Word) → E4) = e4 := funext fun v => F.low4 v

theorem check_acc_spec {T : Type} (F : Fixed Nw) (b : Cls) (nm : Names)
    (inst : core.ops.function.FnOnce T (Slice (field.E 4#usize)) (Option (field.E 4#usize))) (c : T)
    (sys : system.System 4#usize) (kind : ℕ) (s : statement.Statement 4#usize) (com : Words Nw) (acc : ℕ → Word)
    (h : SysOk F b sys kind) (hc : HeldOk b nm inst c)
    (hs : ∃ p v, s.acc = some (p, v) ∧ p.val.map toE4 = accPoint e4 (statement F com b nm acc) (nv b) ∧
      toE4 v = accValue e4 (statement F com b nm acc) (nv b)) :
    system.System4.check_acc inst sys s c ⦃ r => Decides (AccTrue F b (statement F com b nm acc) nm) r ⦄ := by
  obtain ⟨-, -, -, a, ha, hA⟩ := h
  obtain ⟨p, v, e, hp, hv⟩ := hs
  obtain ⟨m1, m2, -⟩ := pin_small b
  have hlen : p.val.length = nv b := by simpa using congrArg List.length hp
  have held : Held (zOf (pinOf own b).MU (pinOf own b).M (cz b)) fun k => pt4 p.val k := by
    have := held_statement F b com nm acc
    rw [fixed_e4] at this
    unfold pt4
    rw [hp]
    exact this
  unfold system.System4.check_acc
  rw [Option.mem_def.1 ha, e]
  simp only [alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref, bind_tc_ok]
  step with accumulator_value_spec (sysOf F b []) _ a.val p.deref hA (by show (pinOf own b).MU + (pinOf own b).M ≤ _; omega)
    as ⟨r, hr⟩
  rw [if_pos (by simp only [Slice.length, deref_val]; exact hlen), deref_val] at hr
  obtain ⟨x, rfl, hx⟩ := hr
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
  step with hc p.deref (by simpa using hlen) (by simpa using held) as ⟨o, y, ho, hy⟩
  subst ho
  simp only [core.option.Option.ok_or, bind_tc_ok]
  step as ⟨z, hz⟩
  step as ⟨q, hq⟩
  rw [hz, hx held, hy, hv, deref_val] at hq
  have key := accTrue_iff F b (statement F com b nm acc) nm
  rw [fixed_e4, ← hp] at key
  rw [check_eq, spec_ok]
  cases q
  · exact fun t => absurd (hq.2 (key.1 t)) (by simp)
  · exact key.2 (hq.1 rfl)

end Refine.Aggregate.Table.Mod
