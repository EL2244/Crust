import Refine.MoulinMajorityFull.Proof.BatchCheckedFlow
import Refine.MoulinMajorityFull.Proof.CoordinatorPackedLaws
import Refine.MoulinMajorityFull.Proof.PackedRunCoordinatorTail
open Refine.MoulinMajorityFull.PackedRun MoulinMajority.Packed
open MoulinMajority moulin_majority_full.alloc.vec.Vec.Insts moulin_majority_full.coordinator
noncomputable section
namespace Refine.MoulinMajorityFull.Coordinator
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Shared.Games Moulin.Proof moulin_majority_full
open Moulin.Engine (nth)
variable {G : Setup} {D₀ D : RunState G} {d : Relay} {first : link.received.Received}

theorem pkAt_two [Rust.Ext] (h : EarlyAt D₀ first 2 d D) : PackedAt D₀ first 2 d D := ⟨h, by omega, by omega⟩
theorem least_after {t : _root_.MoulinMajority.Task G} (h : Packed.Ok t) {i} (least : t.partyList.head? = some i) : t.afterCommit.partyList.head? = some i := by
  obtain ⟨r, e⟩ := after_olds t
  have ne : t.afterCommit.parties.Nonempty := (Task.Ok.after h.setup h.task).2.1
  rw [← e, List.head?_append] at least
  rcases u : t.afterCommit.partyList with _ | ⟨a, l⟩
  · exact absurd (by simpa [Task.partyList] using congrArg List.length u) ne.ne_empty
  · rwa [u] at least
variable (X : Rust.Ext)

theorem pk_commit_meets (ok' : Packed.Ok D₀.l.task) {hb : batch.CoordinatorPart} (h18 : PackedAt D₀ hb.first 18 d D) (due : D₀.due = none)
    (least : D₀.l.task.partyList.head? = some D₀.l.party) {key : fips.PublicKey}
    (hpk : PublicKeyIs key D₀.key.rho (X.ora (.a D₀.key.rho)) D₀.key.t) {cl : params.Params} (hcl : ClassReads cl (G.params D₀.l.task.committee))
    {γ : ℕ → Broadcast G} (h3 : γ 3 = D.drawn) {outs : batch.Outputs}
    (hO : OutputsAt (runStateSetting D₀ hb cl key) D γ outs) :
    Meets X.toTables (runStateLine D₀.l.task) endKind
      (do let (r4, d4) ← d.commit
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
            ok (r5, d4))
      ((earlyP role (Frame.locking D₀.l.task D₀.l.party (Packed.ended D₀.l.task γ)) >>= Early.tailB).run D) (runStateLine D₀.l.task d)
      fun y d' v => match v.1 with
        | .done p => ∃ o, y = .Ok o ∧ DoneIs (Online.coordinatorRels X.toTables) o (.ready v.2 p) ∧ v.2.l.task = D₀.l.task.afterCommit ∧ leftOf d' = {}
        | .last _ => False := by
  have A := h18.1
  have word := h18.2.2 (by omega)
  have after' := least_after ok' least
  have keeps : D₀.l.party ∈ D₀.l.task.signers := D₀.l.task.after_old ▸ (Finset.mem_sort _).1 (List.mem_of_mem_head? after')
  have n : D.l.n = 17 := by have := A.next; omega
  have len : D.past.length = 17 := A.past.trans n
  obtain ⟨e, et, -⟩ := A.runState
  rw [show Frame.locking D₀.l.task D₀.l.party (Packed.ended D₀.l.task γ) =
      (exchange { echo := echo D₀.l.task D₀.l.party, step := .commit }).bind fun _ => pure (Packed.ended D₀.l.task γ) by
    simp only [Frame.locking, require, if_pos keeps]; rfl,
    StateT.run_bind, earlyP_bind, StateT.run_bind, LawfulMonad.bind_assoc]
  refine meets_bind (k := fun r d' => uncurry _ (r, d')) (commit_load e et (by rw [if_neg ok'.packed, n]) A.before.attempts A.before.start
    A.before.small (Keeps.refl (E := D) (by omega)) (A.same.2.2.2.2.2.trans due) _) ?_ ?_
  · rintro _ d7 ⟨v7, D7⟩ ⟨rfl, ⟨y, rfl⟩, ht7, k7, hL7⟩
    dsimp only at ht7 k7 hL7 ⊢
    simp only [uncurry_apply_pair, afterLast]
    rw [show core.result.Result.Insts.CoreOpsTry.branch (core.result.Result.Ok () : core.result.Result Unit End) =
      ok (core.ops.control_flow.ControlFlow.Continue ()) by simp [core.result.Result.Insts.CoreOpsTry.branch]]
    simp only [bind_tc_ok]
    have past (m : ℕ) (hm : m < 17) : D7.past.getD m {} = D.past.getD m {} := by
      obtain ⟨s, u⟩ := k7.past
      rw [← u, List.getD_append _ _ _ _ (by omega)]
    have nx : D7.nx = shownOf D₀.l.task D.read := funext₂ fun τ g => by
      rw [← et, ← nx_read, RunState.nx, RunState.nx, past 5 (by omega), k7.t]
    have ky : D7.key = D₀.key := k7.key.trans A.same.1
    have told (τ) : (Packed.ended D₀.l.task γ).revealed τ = (coinOf D₀.l.task γ τ).map fun _ => 0 := rfl
    have few := (AtRunState'.attempts_le e.group.batch).trans' (le_of_eq (congrArg Task.attempts et.symm))
    refine pk_tail_meets X (κ := Packed.ended D₀.l.task γ) ok'.packed hL7 ht7 (by rw [k7.party, A.same.2.2.2.1]; exact after') hcl (ky ▸ hpk)
      (List.eq_nil_of_length_eq_zero hO.m.1) (fun τ y u => ?_) (fun τ lt m => ?_) (fun k hk => ?_) hO.rising
      (fun τ u => hO.cover τ (by rwa [told, Option.isSome_map] at u)) (fun τ le => by rw [told, coinOf, if_neg (by omega)]; rfl) few
    · rw [told, Option.map_eq_some_iff] at u
      exact u.choose_spec.2.symm
    · have lm : m.val < 1536 := m.isLt
      have := word (1536 * τ + m) (by nlinarith)
      rw [RunState.seventh, et] at this
      rw [past 6 (by omega), this, ky, k7.drawn, k7.dy, nx]
      simp only [coordinatorWord, ofQ, show (1536 * τ + m.val) / 1536 = τ by omega, show (1536 * τ + m.val) % 1536 = m.val by omega,
        nth, dif_pos (show m.val < 6 * 256 from lm), Pi.add_apply]
    · obtain ⟨τ, sh, tr, e1, s, a, b, c, -⟩ := hO.attempts k hk
      refine ⟨τ, sh, tr, e1, by rwa [told, Option.isSome_map], ?_, ?_, ?_⟩
      · rw [nx]; exact a
      · rw [ky, k7.drawn, k7.dy, ← h3]; exact b
      · rw [k7.drawn, k7.dy, ← h3]; exact c
  · intro r d' h hk
    obtain ⟨x, rfl⟩ := endKind_err hk
    exact ⟨.Err x, by simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual],
      by cases x <;> first | exact hk | (rename_i u; cases u <;> exact hk)⟩
end Refine.MoulinMajorityFull.Coordinator
