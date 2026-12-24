import Refine.MoulinMajorityFull.Proof.BatchCoordinatorRules
import Refine.MoulinMajorityFull.Proof.BatchNew
import Refine.MoulinMajorityFull.Proof.CoordinatorCodeRoundBase
import Refine.MoulinMajorityFull.Proof.CoordinatorFirstCommit
import Refine.MoulinMajorityFull.Proof.DealSend
import Refine.MoulinMajorityFull.Proof.KeyRunBase
import Refine.MoulinMajorityFull.Proof.KeyStaged
import Refine.MoulinMajorityFull.Proof.LinkSendWait
import Refine.MoulinMajorityFull.Proof.MovedEntry
open Common _root_.Rust MoulinMajority
open moulin_majority_full.alloc.vec.Vec.Insts moulin_majority_full.coordinator moulin_majority_full.coordinator.Relay.Insts moulin_majority_full.key_share moulin_majority_full.params
noncomputable section
namespace Refine.MoulinMajorityFull.Coordinator
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Shared.Games Moulin.Proof moulin_majority_full

variable (X : MoulinMajority.Rust.Ext)

theorem committee_named {G : Setup} {ρ : ℕ} {r : Committee} (hL : Laid G ρ (bytes r.val)) (h32 : G.params ρ = .c32) :
    (do let i ← Committee.params r; named i) ⦃ o => ∃ c, o = some c ∧ ClassReads c (G.params ρ) ⦄ := by
  have hm : Up.most (G.params ρ) = Draw.classNo (G.params ρ) := by cases G.params ρ <;> rfl
  have h3 := congrArg (·[2]?) hL.1
  have hlen : 2 < r.val.length := by
    have := hL.2.1; simp only [bytes_length] at this; omega
  simp only [List.getElem?_take, show (2 : ℕ) < 3 from by decide, if_true] at h3
  have hb : r.val[2].val = Up.most (G.params ρ) + 65 := by
    rw [show (bytes r.val)[2]? = some (Rust.byte r.val[2]) by simp [bytes, hlen]] at h3
    have hc : Up.most (G.params ρ) + 65 < 256 := by cases G.params ρ <;> decide
    simp only [List.map_cons, List.map_nil, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at h3
    have := congrArg Fin.val h3
    simpa [Fin.val_ofNat, Nat.mod_eq_of_lt hc] using this
  unfold Committee.params
  simp only [bind_assoc_eq]
  step as ⟨i, hi⟩
  have hmark : MARK.val = 65 := by unfold MARK; rfl
  step as ⟨j, hj⟩
  refine named_class (G.params ρ) _ ?_ h32
  rw [U8.cast_Usize_val_eq, hj, hi, hb, hmark, ← hm]; omega

theorem olds_few {G : Setup} {t : MoulinMajority.Task G} (ok : G.Ok) (ht : t.Ok) : t.partyList.length ≤ 128 := by
  rw [Task.partyList, Finset.length_sort]
  have hinj : Set.InjOn G.point (G.members t.committee) := (ok.2 t.committee).1.injOn
  calc t.parties.card ≤ (G.members t.committee).card := Finset.card_le_card ht.1
    _ ≤ (Finset.Icc 1 128).card := Finset.card_le_card_of_injOn G.point (fun j _ => Finset.mem_Icc.2 (ok.1 j)) hinj
    _ = 128 := by simp

theorem batchRun_eq {G : Setup} (D : RunState G) :
    (batchRun (G := G)).run D = (earlyP role (D.l.task.plan.party D.l.task D.l.party) >>= Early.tailB).run D := by
  simp only [batchRun, StateT.run_bind, StateT.run_get, pure_bind]
  congr 1

theorem tail_meets {G : Setup} {t : MoulinMajority.Task G} {κ : PrepResult G} {D : RunState G} {d : coordinator.Relay} (k0 : t.slots = 0)
    (hL : LoadAt t (narrowed D) 0 d (narrowed D)) (ht : D.l.task = t)
    (least : D.l.task.partyList.head? = some D.l.party) (hi : D.l.party ∈ D.l.task.parties) {cl : Params} (hcl : ClassReads cl (G.params t.committee))
    {key : fips.PublicKey} (hpk : PublicKeyIs key D.key.rho (X.ora (.a D.key.rho)) D.key.t) {outs : batch.Outputs}
    (hm : outs.m.val = []) {dz : ℕ → ℕ → Fq}
    (hO : ∀ k (hk : k < outs.attempts.val.length), ∃ τ shown tr, outs.attempts.val[k] = some (τ, shown, tr) ∧
      ∃ y, κ.revealed τ.val = some y ∧ Audit.Tab Audit.IsP shown.val 2816 y ∧
        Audit.Tab Audit.IsQ tr.image.val 1536 (fun j => (MoulinMajority.unpack [(true, 1536 * D.l.task.attempts)] ((D.past.getD 3 {}).common.drop (Form.size [(false, 3136 * D.l.task.attempts)])) (1536 * τ.val + j)).2) ∧
        Audit.Tab Audit.IsQ tr.z.val 1280 (dz τ.val))
    (hrise : (outs.attempts.val.map fun e => (e.map (·.1.val)).getD 0).Pairwise (· < ·))
    (hcover : ∀ τ, (κ.revealed τ).isSome → ∃ k, ∃ hk : k < outs.attempts.val.length, (outs.attempts.val[k]).map (·.1.val) = some τ)
    (hpast : ∀ τ, t.attempts ≤ τ → κ.revealed τ = none) (htries : t.attempts < 2 ^ 16) (few : t.attempts ≤ 32)
    (hz : ∀ τ, (κ.revealed τ).isSome → ∀ k < 1280, dz τ k = D.dy (2816 * candidateOf D.l.task D.drawn τ + k)) :
    Meets X.toTables (runStateLine t) endKind
      (do let s ← secret.Secret.Insts.CoreDefaultDefault.default (alloc.vec.Vec.Insts.CoreDefaultDefault field.Fp)
            (Moulin_majority_fullSecretWipe field.Fp.Insts.ZeroizeDefaultIsZeroes)
          let s1 ← secret.Secret.Insts.CoreDefaultDefault.default (alloc.vec.Vec.Insts.CoreDefaultDefault field.Fq)
            (Moulin_majority_fullSecretWipe field.Fq.Insts.ZeroizeDefaultIsZeroes)
          let (r5, desk5) ← batch.load Moulin_majority_fullOpenOpener d key cl s s1 outs
          let cf5 ← core.result.Result.Insts.CoreOpsTry.branch r5
          match cf5 with
          | core.ops.control_flow.ControlFlow.Continue val3 =>
            ok (core.result.Result.Ok (Finished.Batch desk5.rid desk5.digest val3), desk5)
          | core.ops.control_flow.ControlFlow.Break residual => do
            let r6 ← core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual Finished
              (core.convert.FromSame End) residual
            ok (r6, desk5))
      ((Early.tailB (.done κ)).run D) (runStateLine t d)
      fun y d' v => match v.1 with
        | .done p => ∃ o, y = .Ok o ∧ DoneIs (Online.coordinatorRels X.toTables) o (.ready v.2 p) ∧ v.2.l.task = t.afterCommit ∧ leftOf d' = {}
        | .last _ => False := by
  subst ht
  have eG : (Early.tailB (.done κ)).run D =
      (lateP role 0 serve (Early.loadOf κ (Early.zsOf κ D))).run (Early.zsOf κ D) := by
    have z : (Early.zsOf κ D).l.task.slots = 0 := k0
    simp only [Early.tailB, Early.loadOf, StateT.run_bind, StateT.run_get, StateT.run_modify, pure_bind, z, if_true, after_plain z]
  rw [eG]
  have hs : secret.Secret.Insts.CoreDefaultDefault.default (alloc.vec.Vec.Insts.CoreDefaultDefault field.Fp)
      (Moulin_majority_fullSecretWipe field.Fp.Insts.ZeroizeDefaultIsZeroes) = ok (alloc.vec.Vec.new field.Fp) := by
    simp [secret.Secret.Insts.CoreDefaultDefault.default, alloc.vec.Vec.Insts.CoreDefaultDefault.default]
  have hs1 : secret.Secret.Insts.CoreDefaultDefault.default (alloc.vec.Vec.Insts.CoreDefaultDefault field.Fq)
      (Moulin_majority_fullSecretWipe field.Fq.Insts.ZeroizeDefaultIsZeroes) = ok (alloc.vec.Vec.new field.Fq) := by
    simp [secret.Secret.Insts.CoreDefaultDefault.default, alloc.vec.Vec.Insts.CoreDefaultDefault.default]
  rw [hs, hs1]
  simp only [bind_tc_ok]
  have hL₀ := hL.zsOf κ
  have nw : narrowed (Early.zsOf κ D) = Early.zsOf κ D := if_pos k0
  have hL' := nw ▸ hL₀
  have m := Batch.load_meets Moulin_majority_fullOpenOpener (runStateLine D.l.task) role (RunStateAt D.l.task D.l.task) (LoadAt D.l.task (Early.zsOf κ D)) false
    (runState_load_laws D.l.task (Early.zsOf κ D) hi 0) hL' hpk hcl (share := alloc.vec.Vec.new field.Fp)
    (sq := alloc.vec.Vec.new field.Fq) rfl rfl hm
    (fun k hk => let ⟨τ, sh, tr, e, y, ey, a, b, c⟩ := hO k hk; ⟨τ, sh, tr, e, y, ey, a, b, c, fun h => absurd h (by decide)⟩)
    hrise hcover hpast htries
  refine meets_then m ?_ ?_
  · rintro r d' ⟨v, E⟩ ⟨hA, hv⟩
    cases v with
    | last _ => exact hv.elim
    | done pool =>
      obtain ⟨ts, rfl, hti, hlen, htold⟩ := hv
      obtain ⟨hready, hEt, hleft⟩ := ready_of (nw.symm ▸ hA) (by rw [after_plain k0]; exact least)
        (by simp only [k0, if_true]; exact hti)
        (by have : (Early.zsOf κ D).l.task.attempts = D.l.task.attempts := rfl; omega) htold hz
      exact ⟨.Ok (Finished.Batch d'.rid d'.digest ts), by simp [core.result.Result.Insts.CoreOpsTry.branch],
        ⟨_, rfl, hready, hEt, hleft⟩⟩
  · intro r d' h hk
    obtain ⟨e, rfl⟩ := endKind_err hk
    exact ⟨.Err e, by simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual],
      by cases e <;> first | exact hk | (rename_i u; cases u <;> exact hk)⟩

end Refine.MoulinMajorityFull.Coordinator
