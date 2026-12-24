import Refine.MoulinMajorityFull.Proof.BatchCheckedFlow
import Refine.MoulinMajorityFull.Proof.BatchCourseBase
import Refine.MoulinMajorityFull.Proof.BatchPlan
open Common MoulinMajority
open moulin_majority_full.alloc.vec.Vec.Insts moulin_majority_full.coordinator
noncomputable section
namespace Refine.MoulinMajorityFull.Coordinator
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Shared.Games Moulin.Proof moulin_majority_full

variable (X : MoulinMajority.Rust.Ext)

theorem mid_meets {G : Setup} {t : MoulinMajority.Task G} {E D : RunState G} {d : coordinator.Relay} (hC : Check.Checks t 11) (hb : ByteBlame.Road.Batch t) (k0 : t.slots = 0)
    (h0 : Check.OnRunState t (Keeps E) 0 d D) (due : E.due = none)
    (least : E.l.task.partyList.head? = some E.l.party) (hi : E.l.party ∈ E.l.task.parties)
    {prog : program.Program} {m : Prog} (hp : Prog.Is prog m) (e : m.Closed) (hm' : m.products = t.plan.products)
    (seen : List OpenedRelation) (out : Outputs Affine) (r3 : Broadcast G)
    {cl : params.Params} (hcl : ClassReads cl (G.params t.committee))
    {key : fips.PublicKey} (hpk : PublicKeyIs key E.key.rho (X.ora (.a E.key.rho)) E.key.t) {outs : batch.Outputs}
    (hm : outs.m.val = []) {dz : ℕ → ℕ → Fq}
    (hO : ∀ k (hk : k < outs.attempts.val.length), ∃ τ shown tr, outs.attempts.val[k] = some (τ, shown, tr) ∧
      ∃ y, out.revealed τ.val = some y ∧ Audit.Tab Audit.IsP shown.val 2816 y ∧
        Audit.Tab Audit.IsQ tr.image.val 1536 (fun j => (E.images (1536 * τ.val + j)).2) ∧
        Audit.Tab Audit.IsQ tr.z.val 1280 (dz τ.val))
    (hrise : (outs.attempts.val.map fun e => (e.map (·.1.val)).getD 0).Pairwise (· < ·))
    (hcover : ∀ τ, (out.revealed τ).isSome → ∃ k, ∃ hk : k < outs.attempts.val.length, (outs.attempts.val[k]).map (·.1.val) = some τ)
    (hpast : ∀ τ, t.attempts ≤ τ → out.revealed τ = none) (htries : t.attempts < 2 ^ 16) (few : t.attempts ≤ 32)
    (hz : ∀ τ, (out.revealed τ).isSome → ∀ k < 1280, dz τ k = E.dy (2816 * candidateOf E.l.task E.drawn τ + k)) :
    Meets X.toTables (runStateLine t) endKind
      (do let (r3', d3) ← engine.check.follow d prog
          let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3'
          match cf3 with
          | core.ops.control_flow.ControlFlow.Continue _ => do
            let (r4, d4) ← d3.commit
            let cf4 ← core.result.Result.Insts.CoreOpsTry.branch r4
            match cf4 with
            | core.ops.control_flow.ControlFlow.Continue _ => do
              let s ← secret.Secret.Insts.CoreDefaultDefault.default (alloc.vec.Vec.Insts.CoreDefaultDefault field.Fp)
                (Moulin_majority_fullSecretWipe field.Fp.Insts.ZeroizeDefaultIsZeroes)
              let s1 ← secret.Secret.Insts.CoreDefaultDefault.default (alloc.vec.Vec.Insts.CoreDefaultDefault field.Fq)
                (Moulin_majority_fullSecretWipe field.Fq.Insts.ZeroizeDefaultIsZeroes)
              let (r5, desk5) ← batch.load Relay.Insts.Moulin_majority_fullOpenOpener d4 key cl s s1 outs
              let cf5 ← core.result.Result.Insts.CoreOpsTry.branch r5
              match cf5 with
              | core.ops.control_flow.ControlFlow.Continue val3 =>
                ok (core.result.Result.Ok (Finished.Batch desk5.rid desk5.digest val3), desk5)
              | core.ops.control_flow.ControlFlow.Break residual => do
                let r6 ← core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual Finished
                  (core.convert.FromSame End) residual
                ok (r6, desk5)
            | core.ops.control_flow.ControlFlow.Break residual => do
              let r5 ← core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual Finished
                (core.convert.FromSame End) residual
              ok (r5, d4)
          | core.ops.control_flow.ControlFlow.Break residual => do
            let r4 ← core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual Finished
              (core.convert.FromSame End) residual
            ok (r4, d3))
      ((earlyP role (do t.plan.check t E.l.party seen 11
                        let _ ← exchange { echo := t.parties, step := .commit }
                        pure (Batch.keptOf t out r3)) >>= Early.tailB).run D) (runStateLine t d)
      fun y d' v => match v.1 with
        | .done p => ∃ o, y = .Ok o ∧ DoneIs (Online.coordinatorRels X.toTables) o (.ready v.2 p) ∧ v.2.l.task = t.afterCommit ∧ leftOf d' = {}
        | .last _ => False := by
  have hJ := keeps_stays E
  rw [StateT.run_bind]
  rw [show (do t.plan.check t E.l.party seen 11
               let _ ← exchange { echo := t.parties, step := .commit }
               pure (Batch.keptOf t out r3) : PreCommit G (PrepResult G)) =
      (t.plan.check t E.l.party seen 11).bind (fun _ => (exchange { echo := t.parties, step := .commit }).bind
        fun _ => pure (Batch.keptOf t out r3)) from rfl]
  rw [earlyP_bind, StateT.run_bind, LawfulMonad.bind_assoc]
  refine meets_bind (k := fun r d' => uncurry _ (r, d')) (Check.follow_spec hC hb hJ h0 hp e hm' E.l.party seen) ?_ ?_
  · rintro _ d6 ⟨v, D6⟩ ⟨rfl, rfl, h6⟩
    simp only [uncurry_apply_pair, afterLast]
    rw [show core.result.Result.Insts.CoreOpsTry.branch (core.result.Result.Ok () : core.result.Result Unit End) =
        ok (core.ops.control_flow.ControlFlow.Continue ()) by simp [core.result.Result.Insts.CoreOpsTry.branch]]
    simp only [bind_tc_ok]
    rw [show ((exchange { echo := t.parties, step := .commit }).bind fun _ => pure (Batch.keptOf t out r3) : PreCommit G (PrepResult G)) =
      (exchange { echo := t.parties, step := .commit }).bind (fun _ => pure (Batch.keptOf t out r3)) from rfl,
      earlyP_bind, StateT.run_bind, LawfulMonad.bind_assoc]
    refine meets_bind (k := fun r d' => uncurry _ (r, d')) (commit_load h6.runState h6.task (by rw [if_pos k0, h6.count]) h6.attempts h6.start h6.small h6.rest due _) ?_ ?_
    · rintro _ d7 ⟨v7, D7⟩ ⟨rfl, ⟨y, rfl⟩, ht7, hk7, hL7⟩
      dsimp only at ht7 hk7 hL7 ⊢
      simp only [uncurry_apply_pair, afterLast]
      rw [show core.result.Result.Insts.CoreOpsTry.branch (core.result.Result.Ok () : core.result.Result Unit End) =
        ok (core.ops.control_flow.ControlFlow.Continue ()) by simp [core.result.Result.Insts.CoreOpsTry.branch]]
      simp only [bind_tc_ok]
      have hO' : ∀ k (hk : k < outs.attempts.val.length), ∃ τ shown tr, outs.attempts.val[k] = some (τ, shown, tr) ∧
          ∃ y, (Batch.keptOf t out r3).revealed τ.val = some y ∧ Audit.Tab Audit.IsP shown.val 2816 y ∧
            Audit.Tab Audit.IsQ tr.image.val 1536 (fun j => (MoulinMajority.unpack [(true, 1536 * D7.l.task.attempts)]
              ((D7.past.getD 3 {}).common.drop (Form.size [(false, 3136 * D7.l.task.attempts)])) (1536 * τ.val + j)).2) ∧
            Audit.Tab Audit.IsQ tr.z.val 1280 (dz τ.val) := fun k hk => by
        obtain ⟨τ, sh, tr, e1, y, ey, a, b, c⟩ := hO k hk
        refine ⟨τ, sh, tr, e1, y, ey, a, ?_, c⟩
        have := hk7.images
        simp only [RunState.images] at this
        rw [this]; exact b
      exact tail_meets X (κ := Batch.keptOf t out r3) k0 hL7 ht7 (by rw [hk7.t, hk7.party]; exact least)
        (by rw [hk7.t, hk7.party]; exact hi) hcl (by rw [hk7.key]; exact hpk) hm hO' hrise hcover hpast htries few
        (fun τ hτ k hk => by rw [hz τ hτ k hk, hk7.dy, hk7.drawn, hk7.t])
    · intro r d' h hk
      obtain ⟨x, rfl⟩ := endKind_err hk
      exact ⟨.Err x, by simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual],
        by cases x <;> first | exact hk | (rename_i u; cases u <;> exact hk)⟩
  · intro r d' h hk
    obtain ⟨x, rfl⟩ := endKind_err hk
    exact ⟨.Err x, by simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual],
      by cases x <;> first | exact hk | (rename_i u; cases u <;> exact hk)⟩

end Refine.MoulinMajorityFull.Coordinator
