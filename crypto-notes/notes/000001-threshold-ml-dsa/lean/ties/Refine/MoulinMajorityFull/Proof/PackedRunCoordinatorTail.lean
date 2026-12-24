import Refine.MoulinMajorityFull.Proof.BatchCoordinatorRules
import Refine.MoulinMajorityFull.Proof.BatchNew
import Refine.MoulinMajorityFull.Proof.CoordinatorCodeRoundBase
import Refine.MoulinMajorityFull.Proof.CoordinatorFirstCommit
import Refine.MoulinMajorityFull.Proof.DealSend
import Refine.MoulinMajorityFull.Proof.KeyRunBase
import Refine.MoulinMajorityFull.Proof.KeyStaged
import Refine.MoulinMajorityFull.Proof.LinkSendWait
import Refine.MoulinMajorityFull.Proof.MovedEntry
open Common MoulinMajority
open moulin_majority_full.alloc.vec.Vec.Insts moulin_majority_full.coordinator moulin_majority_full.coordinator.Relay.Insts
noncomputable section
namespace Refine.MoulinMajorityFull.Coordinator
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Shared.Games Moulin.Proof moulin_majority_full
open Moulin.Engine (nth)
variable {G : Setup}

theorem rounded_after (t : MoulinMajority.Task G) : rounded t.afterCommit = rounded t := by
  funext x d; rw [rounded, rounded, Task.after_row]
theorem image_rounded_zero (t : MoulinMajority.Task G) (A : Mat) : image A (rounded t 0 0) = 0 := by
  have : rounded t 0 0 = 0 := by
    refine Prod.ext (funext fun k => ?_) (funext fun k => ?_) <;> simp [rounded, residue, both]
  rw [this]; funext c; simp [image, Mat.app, ringMul, modq]
variable (X : MoulinMajority.Rust.Ext)

theorem pk_tail_meets {t : MoulinMajority.Task G} {κ : PrepResult G} {D : RunState G} {d : coordinator.Relay} (z : t.slots ≠ 0)
    (hL : LoadAt t (narrowed D) 0 d (narrowed D)) (ht : D.l.task = t) (least : t.afterCommit.partyList.head? = some D.l.party)
    {cl : params.Params} (hcl : ClassReads cl (G.params t.committee))
    {key : fips.PublicKey} (hpk : PublicKeyIs key D.key.rho (X.ora (.a D.key.rho)) D.key.t) {outs : batch.Outputs}
    (hm : outs.m.val = []) (zero : ∀ τ y, κ.revealed τ = some y → y = 0)
    (word : ∀ τ < t.attempts, ∀ m : Fin (256 * 6),
      (MoulinMajority.unpack [(true, 1536 * t.attempts)] ((D.past.getD 6 {}).common.drop (Form.size [(false, 256 * t.attempts)])) (1536 * τ + m)).2 =
        nth (imageOf (X.ora (.a D.key.rho)) (after (2816 * candidateOf t D.drawn τ) D.dy)) m + image (X.ora (.a D.key.rho)) (rounded t (D.nx τ) 0) m)
    (hO : ∀ k (hk : k < outs.attempts.val.length), ∃ τ shown tr, outs.attempts.val[k] = some (τ, shown, tr) ∧
      (κ.revealed τ.val).isSome ∧ Audit.Tab Audit.IsP shown.val 2816 (D.nx τ.val) ∧
        Audit.Tab Audit.IsQ tr.image.val 1536 (nth (imageOf (X.ora (.a D.key.rho)) (after (2816 * candidateOf t D.drawn τ.val) D.dy))) ∧
        Audit.Tab Audit.IsQ tr.z.val 1280 (after (2816 * candidateOf t D.drawn τ.val) D.dy))
    (hrise : (outs.attempts.val.map fun e => (e.map (·.1.val)).getD 0).Pairwise (· < ·))
    (hcover : ∀ τ, (κ.revealed τ).isSome → ∃ k, ∃ hk : k < outs.attempts.val.length, (outs.attempts.val[k]).map (·.1.val) = some τ)
    (hpast : ∀ τ, t.attempts ≤ τ → κ.revealed τ = none) (few : t.attempts ≤ 32) :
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
  have z' : ¬ (Early.zsOf κ D).l.task.slots = 0 := z
  obtain ⟨f1, f2, -, f4, -⟩ := narrowed_facts (Early.zsOf κ D)
  have eG : (Early.tailB (.done κ)).run D = (lateP role 0 serve (openMaskedKey (narrowed (Early.zsOf κ D)).l.task D.l.party D.key
      (MoulinMajority.unpack [(true, 1536 * D.l.task.attempts)] ((D.past.getD 6 {}).common.drop (Form.size [(false, 256 * D.l.task.attempts)]))) κ.revealed)).run
        (narrowed (Early.zsOf κ D)) := by
    simp only [Early.tailB, StateT.run_bind, StateT.run_get, StateT.run_modify, pure_bind, z', if_false, narrowed]
    rfl
  rw [eG]
  have hs : secret.Secret.Insts.CoreDefaultDefault.default (alloc.vec.Vec.Insts.CoreDefaultDefault field.Fp)
      (Moulin_majority_fullSecretWipe field.Fp.Insts.ZeroizeDefaultIsZeroes) = ok (alloc.vec.Vec.new field.Fp) := by
    simp [secret.Secret.Insts.CoreDefaultDefault.default, alloc.vec.Vec.Insts.CoreDefaultDefault.default]
  have hs1 : secret.Secret.Insts.CoreDefaultDefault.default (alloc.vec.Vec.Insts.CoreDefaultDefault field.Fq)
      (Moulin_majority_fullSecretWipe field.Fq.Insts.ZeroizeDefaultIsZeroes) = ok (alloc.vec.Vec.new field.Fq) := by
    simp [secret.Secret.Insts.CoreDefaultDefault.default, alloc.vec.Vec.Insts.CoreDefaultDefault.default]
  rw [hs, hs1]
  simp only [bind_tc_ok]
  have et : (narrowed (Early.zsOf κ D)).l.task = D.l.task.afterCommit := f1
  have hi : D.l.party ∈ (narrowed (Early.zsOf κ D)).l.task.parties := by
    rw [et]; exact (Finset.mem_sort _).1 (List.mem_of_mem_head? least)
  have m := Batch.load_meets_gen Moulin_majority_fullOpenOpener (runStateLine D.l.task) role _ _ false
    (runState_load_laws D.l.task (narrowed (Early.zsOf κ D)) hi 0) (hL.zsOf κ) hpk (by rw [et, Task.after_home]; exact hcl)
    (share := alloc.vec.Vec.new field.Fp) (sq := alloc.vec.Vec.new field.Fq) rfl rfl hm
    (word := MoulinMajority.unpack [(true, 1536 * D.l.task.attempts)] ((D.past.getD 6 {}).common.drop (Form.size [(false, 256 * D.l.task.attempts)])))
    (told := κ.revealed) (dz := fun τ => after (2816 * candidateOf D.l.task D.drawn τ) D.dy) (sh := D.nx)
    (im := fun τ => nth (imageOf (X.ora (.a D.key.rho)) (after (2816 * candidateOf D.l.task D.drawn τ) D.dy)))
    (fun τ y e m => by
      have lt : τ < D.l.task.attempts := by by_contra u; rw [hpast τ (by omega)] at e; cases e
      rw [zero τ y e, image_rounded_zero, et, rounded_after, word τ lt m]; exact add_zero _)
    (fun k hk => let ⟨τ, sh, tr, e, s, a, b, c⟩ := hO k hk
      ⟨τ, sh, tr, e, _, (Option.some_get s).symm, a, b, c, fun h => absurd h (by decide)⟩)
    hrise hcover (by rw [et, Task.after_tries]; exact hpast) (by rw [et, Task.after_tries]; omega)
  refine meets_then m ?_ ?_
  · rintro r d' ⟨v, E⟩ ⟨hA, hv⟩
    cases v with
    | last _ => exact hv.elim
    | done pool =>
      obtain ⟨ts, rfl, hti, hlen, htold⟩ := hv
      rw [et, Task.after_home, rounded_after] at hti
      rw [et, Task.after_tries] at hlen
      obtain ⟨hready, hEt, hleft⟩ := ready_of (dz := fun τ => after (2816 * candidateOf D.l.task D.drawn τ) D.dy) hA least
        (by simp only [z, if_false]; exact hti) (by omega) htold fun _ _ _ _ => rfl
      exact ⟨.Ok (Finished.Batch d'.rid d'.digest ts), by simp [core.result.Result.Insts.CoreOpsTry.branch],
        ⟨_, rfl, hready, hEt, hleft⟩⟩
  · intro r d' h hk
    obtain ⟨e, rfl⟩ := endKind_err hk
    exact ⟨.Err e, by simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual],
      by cases e <;> first | exact hk | (rename_i u; cases u <;> exact hk)⟩
end Refine.MoulinMajorityFull.Coordinator
