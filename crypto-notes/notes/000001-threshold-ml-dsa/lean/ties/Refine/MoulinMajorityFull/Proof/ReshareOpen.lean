import Refine.MoulinMajorityFull.Proof.CheckExchange
import Refine.MoulinMajorityFull.Proof.FipsBase
import Refine.MoulinMajorityFull.Proof.KeyOpenAt
import Refine.MoulinMajorityFull.Proof.PortFitSum
import Refine.MoulinMajorityFull.Proof.PortReshareCoin
import Refine.MoulinMajorityFull.Proof.ReshareLate
import Refine.MoulinMajorityFull.Proof.ReshareLoops
import Refine.MoulinMajorityFull.Proof.ReshareSplit
import Refine.MoulinMajorityFull.Proof.ReshareSums
open MoulinMajority MoulinMajority.ResharingField
open moulin_majority_full.key_share moulin_majority_full.link.received moulin_majority_full.quorum moulin_majority_full.resharing
noncomputable section
namespace Refine.MoulinMajorityFull
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow moulin_majority_full
open Refine.MoulinMajorityFull.Check (Tab IsP IsQ IsLp IsLq)
variable {G : Setup} [X : MoulinMajority.Rust.Ext] (t : MoulinMajority.Task G) (i : Party G)

def sumSent : Outgoing G OutputShares :=
  { body := fun o => { sum := if i ∈ t.parties then cut (2960, 1312) (weightIn t.parties i • reshareHeld t i o + o .pad) else 0 } }
def coinSent : Outgoing G OutputShares :=
  { body := fun o => { entry := fun _ => if i ∈ t.parties then o .checkCoin else 0 }, echo := t.parties, lists := i ∈ t.parties }
def CoinField (fld : wire.Field) : Prop :=
  ∃ a1 f, ELEMENTS = ok a1 ∧ wire.Field.new (wire.Route.Echo wire.Name.Coin) a1 = ok f ∧
    fld = { f with «from» := Side.Old, «to» := Side.All }

structure ReshareOpens {R S : Type} (I : prep.Running R) (line : R → Line) (p : Role G S) (keep : OutputShares)
    (At : ℕ → R → S → Prop) (sent : alloc.vec.Vec U8) (coins : alloc.vec.Vec U8) : Prop where
  sums : ∀ x σ, At 0 x σ → Meets X.toTables line endKind (moved.sums I x (Array.make 2#usize [2960#usize, 1312#usize]) sent)
    ((lateRound p keep (sumSent t i)).run σ) (line x) fun r x' v => At 1 x' v.2 ∧ ∃ dp dq y, r = .Ok (dp, dq) ∧
      v.1 = .done y ∧ Tab IsP dp.val 2960 (fun k => (y.1.sum k).1) ∧ Tab IsQ dq.val 1312 (fun k => (y.1.sum k).2)
  coin : ∀ x σ fld, At 1 x σ → CoinField fld → LandsLate p keep line X.toTables (I.carry x (vecOne fld) (vecOne coins))
    (coinSent t i) σ (line x) fun ld x' _ l σ' => At 2 x' σ' ∧ ∃ (okP okQ : Prop) (z : Vals),
      AtZero field.Fp.Insts.Moulin_majority_fullFieldScalar IsP ld 0#usize .Old 0#usize 16 (fun k => (z k).1) okP ∧
      AtZero field.Fq.Insts.Moulin_majority_fullFieldScalar IsQ ld 0#usize .Old 1#usize 32 (fun k => (z k).2) okQ ∧
      (okP ∧ okQ ↔ (fit G.point t.parties t.f l).isSome) ∧
      ∀ c, fit G.point t.parties t.f l = some c → (∀ k < 16, (c 0 k).1 = (z k).1) ∧ ∀ k < 32, (c 0 k).2 = (z k).2
  noted : ∀ x σ o, At 2 x σ → ∃ x', I.noted x key.COINS o = ok (o, x') ∧ (o = .Ok () → At 3 x' σ) ∧ line x' = line x

omit X in
theorem meets_round_late_pair {L T β : Type} {S : Type} {p : Role G S} {keep : OutputShares}
    {serve : (x : Ask) → StateT S Prg x.Ans} {line : L → Line} {X : Tables}
    {R : core.result.Result T End → L → Last β × S → Prop} {c s σ l Q}
    (h : LandsLate p keep line X c s σ l Q) {k : Broadcast G → (Party G → Vals) → PostCommit G β}
    {K : core.result.Result Received End → L → Result (core.result.Result T End × L)}
    (hok : ∀ d L' r l σ', Q d L' r l σ' → Meets X line endKind (K (.Ok d) L') ((lateP p keep serve (k r l)).run σ') (line L') R)
    (herr : ∀ e L', K (.Err e) L' = ok (.Err e, L')) :
    Meets X line endKind (do let (r, L₁) ← c; K r L₁) ((lateP p keep serve (.send s k)).run σ) l R := by
  have e : (do let (r, L₁) ← c; K r L₁) = c >>= uncurry K := by
    have : (fun x : core.result.Result Received End × L => match x with | (r, L₁) => K r L₁) = uncurry K := by
      funext x; rcases x; rfl
    rw [← this]
  rw [e]
  exact meets_round_late h hok herr

theorem resharing_open_meets {R S : Type} {I : prep.Running R} {line : R → Line} {p : Role G S} {keep : OutputShares}
    {serve : (x : Ask) → StateT S Prg x.Ans} {At : ℕ → R → S → Prop} {sent : alloc.vec.Vec U8}
    {coins : alloc.vec.Vec U8} (O : ReshareOpens t i I line p keep At sent coins) {x : R} {σ : S} (h0 : At 0 x σ) :
    Meets X.toTables line endKind («open» I x sent coins) ((lateP p keep serve (reshareEarly t i)).run σ) (line x)
      fun r x' v => At 3 x' v.2 ∧ ∃ o d ρ, r = .Ok o ∧ v.1 = .done (d, ρ) ∧
        Tab IsP o.d.1.val 2960 (fun k => (d.sum k).1) ∧ Tab IsQ o.d.2.val 1312 (fun k => (d.sum k).2) ∧
        IsLp o.r.1 ρ.1 ∧ IsLq o.r.2 ρ.2 := by
  unfold «open»
  refine Check.meets_step (Q := fun a => a = Array.make 2#usize [2960#usize, 1312#usize]) (by
    unfold MOVED SHARE SHARE_Q
    simp only [Check.degree_eq]
    step as ⟨i, hi⟩
    step with Fips.len_l_spec as ⟨i1, hi1⟩
    step as ⟨i2, hi2⟩
    have e1 : i = 2960#usize := by scalar_tac
    have e2 : i2 = 1312#usize := by scalar_tac
    subst e1 e2
    rfl) ?_
  rintro _ rfl
  have hE : reshareEarly t i = .send (sumSent t i) fun r _ => .send (coinSent t i) fun _ l =>
      (fitted t.parties t.f l >>= fun c => pure (r, ResharingField.wide (c 0))) := rfl
  rw [hE, lateP_send_round, StateT.run_bind]
  refine meets_bind_pair (O.sums x σ h0) ?_ ?_
  · rintro t' x' ⟨lv, σ'⟩ ⟨h1, dp, dq, y, rfl, rfl, tp, tq⟩
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
    refine Check.meets_step (ok_self (by unfold ELEMENTS; simp only [Check.degree_eq]; step*)) fun a1 ha1 => ?_
    refine Check.meets_step (ok_self (field_new_total _ a1)) fun f hf => ?_
    refine Check.meets_step (field_between_spec f _ _) fun fld hfld => ?_
    have hC : CoinField fld := ⟨a1, f, ha1, hf, hfld⟩
    simp only [Std.lift, bind_tc_ok, secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut, core.mem.take,
      alloc.vec.Vec.Insts.CoreDefaultDefault.default]
    simp only [Std.uncurry_apply_pair]
    refine meets_round_late_pair (O.coin x' σ' fld h1 hC) ?_ ?_
    · rintro d L' r l σ'' ⟨h2, okP, okQ, z, hP, hQ, hok, hz⟩
      obtain ⟨r2, e2, v4, b4, rfl, t4, eb4⟩ := spec_imp_exists (coin_spec fpLaws hP)
      obtain ⟨r3, e3, v8, b8, rfl, t8, eb8⟩ := spec_imp_exists (coin_spec fqLaws hQ)
      simp only [e2, e3, bind_tc_ok, Std.uncurry_apply_pair]
      cases hfit : fit G.point t.parties t.f l with
      | none =>
        have hno : ¬ (okP ∧ okQ) := by rw [hok, hfit]; simp
        have hprog : (lateP p keep serve (fitted t.parties t.f l >>= fun c => pure (y.1, ResharingField.wide (c 0)))).run σ'' =
            halt .fail := by
          simp only [fitted, hfit, Option.elim]
          rfl
        rw [hprog]
        obtain ⟨x'', hn, -, hl'⟩ := O.noted L' σ'' (.Err (.Failed .OpenedDegree)) h2
        have hc : ∀ b, b = false → check Test.OpenedDegree b = ok (.Err (.Failed .OpenedDegree)) := by
          rintro b rfl; exact Check.check_eq_ite .OpenedDegree (p := False) (by simp)
        refine meets_halt (t := .Err (.Failed .OpenedDegree)) (L' := x'') ?_ hl' rfl
        by_cases hb4 : b4 = true
        · have hb8 : b8 = false := by
            cases b8
            · rfl
            · exact absurd ⟨eb4.1 hb4, eb8.1 rfl⟩ hno
          rw [if_pos hb4, hc b8 hb8]
          simp [hn]
        · rw [if_neg hb4, hc false rfl]
          simp [hn]
      | some c =>
        have hyes : okP ∧ okQ := hok.2 (by rw [hfit]; rfl)
        have hb4 : b4 = true := eb4.2 hyes.1
        have hb8 : b8 = true := eb8.2 hyes.2
        have hprog : (lateP p keep serve (fitted t.parties t.f l >>= fun c => pure (y.1, ResharingField.wide (c 0)))).run σ'' =
            pure (.done (y.1, ResharingField.wide (c 0)), σ'') := by
          simp only [fitted, hfit, Option.elim]
          rfl
        rw [hprog]
        obtain ⟨x'', hn, h2', hl'⟩ := O.noted L' σ'' (.Ok ()) h2
        replace t4 := t4.congr (g := fun k => (c 0 k).1) fun k hk => ((hz c hfit).1 k hk).symm
        replace t8 := t8.congr (g := fun k => (c 0 k).2) fun k hk => ((hz c hfit).2 k hk).symm
        rw [if_pos hb4, Check.check_eq_ite .OpenedDegree (p := True) (by simp [hb8])]
        simp only [if_true, bind_tc_ok, hn, Std.uncurry_apply_pair]
        refine Check.meets_step (Check.read_any lpElemLaws (n := 16) (f := fun k => (c 0 k).1) t4.deref le_rfl) fun f1 hf1 => ?_
        refine Check.meets_step (Check.read_any lqElemLaws (n := 32) (f := fun k => (c 0 k).2) t8.deref le_rfl) fun f2 hf2 => ?_
        refine meets_pure rfl hl' ⟨h2' rfl, _, y.1, ResharingField.wide (c 0), rfl, rfl, tp, tq, ?_, ?_⟩
        · exact hf1
        · exact hf2
    · intro e L'
      simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
  · intro t' L1 h hk
    obtain ⟨e, rfl⟩ := endKind_err hk
    refine ⟨.Err e, by simp [Check.branch_err, Check.residual_err], ?_⟩
    cases e with
    | Failed x => cases x <;> exact hk
    | _ => exact hk
end Refine.MoulinMajorityFull
