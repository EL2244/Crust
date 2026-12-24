import Refine.MoulinMajorityFull.Proof.PartyRefRuns
import Refine.MoulinMajorityFull.Proof.PartyRefRunsStep
open MoulinMajority moulin_majority_full.participant
noncomputable section
namespace Refine.MoulinMajorityFull
open Aeneas Aeneas.Std Result moulin_majority_full Shared.Games Classical Aeneas.Std.WP
namespace RefRuns
variable (X : Rust.Ext)

theorem sound_host {D B J : Type} (q : PartyQ D B J) : q.sound.2.host = q.host := by
  unfold PartyQ.sound; split <;> rfl

theorem party_sound_eq [Rust.Ext] (p : Participant) : Participant.sound p =
    ok (if Host.sound p.host then (.Ok (), p) else (.Err .Source, { p with waiting := ⟨[]⟩, ready := ⟨[]⟩ })) := by
  unfold Participant.sound
  simp only [guard.clear, core.result.Result.is_err, bind_tc_ok, host.Host.sound, Bool.false_eq_true,
    if_false]
  cases h : Host.sound p.host <;> simp [alloc.collections.btree.map.BTreeMapKVGlobal.new]

theorem mis_host {p : Participant} {q : QM} (hm : MIs X p q) (h : Host) :
    MIs X { p with host := h } { q with host := h } := { hm with host := rfl }
theorem mis_empty {p : Participant} {q : QM} (hm : MIs X p q) (h : Host) :
    MIs X { p with host := h, waiting := ⟨[]⟩, ready := ⟨[]⟩ } { q with host := h, waiting := fun _ => none, ready := fun _ => none } :=
  { hm with host := rfl, waiting := mapIs_empty _ _ _, ready := mapIs_empty _ _ _ }

theorem refruns_spec_and {α : Type} {m : Result α} {P Q : α → Prop} (h1 : m ⦃ P ⦄) (h2 : m ⦃ Q ⦄) :
    m ⦃ fun x => P x ∧ Q x ⦄ := by
  obtain ⟨y, e, hy⟩ := spec_imp_exists h1
  obtain ⟨y', e', hy'⟩ := spec_imp_exists h2
  rw [e] at e'
  have := Result.ok_injective e'
  subst this
  rw [e]; exact (spec_ok _).2 ⟨hy, hy'⟩

theorem sound_len [Rust.Ext] (p : Participant) :
    Participant.sound p ⦃ y => y.2.waiting.items.length ≤ p.waiting.items.length ⦄ := by
  rw [party_sound_eq]; refine (spec_ok _).2 ?_; split <;> simp

set_option maxHeartbeats 4000000 in
theorem advance_ref (hf : DutyFun X) {p : Participant} {q : QM} (hp : MIs X p q) (r o : participant.Run)
    {c : host.Chain runs.Done} {qc : Chain (DutyQ batch.Ready signing.Signing)} (hc : ChainLike X c qc)
    (g : Option (Option link.Reply)) (hs : c.started = true → g.isSome) (n : Usize) {y : Except EndQ StepQ × QM}
    (hn : p.waiting.items.length ≤ Usize.max)
    (hq : q.advance (Parts.run X) (Rel.num r) (Rel.num o) qc n.val (g.map link.line.got) = .ok y) :
    (haveI := X; Participant.advance p r o c n g) ⦃ y' => ResIs StepIs y'.1 y.1 ∧ MIs X y'.2 y.2 ⦄ := by
  unfold Participant.advance
  refine spec_bind (refruns_spec_and (sound_ref X hp) (@sound_len X p)) fun y1 hy1 => ?_
  obtain ⟨r1, p1⟩ := y1
  obtain ⟨⟨hr1, hm1⟩, hlen1⟩ := hy1
  have hn1 : p1.waiting.items.length ≤ Usize.max := le_trans hlen1 hn
  have hh1 := sound_host q
  unfold PartyQ.advance at hq
  generalize q.sound = qs at hq hr1 hm1 hh1
  obtain ⟨e, q1⟩ := qs
  dsimp only at hr1 hm1 hh1
  cases e with
  | error ex =>
    have := Result.ok_injective hq; subst this
    cases r1 with
    | Ok u => exact absurd hr1 (by simp [ResIs])
    | Err e' =>
      simp only [Std.uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual, core.convert.FromSame.from,
        spec_ok]
      exact ⟨hr1, hm1⟩
  | ok u =>
    cases u
    cases r1 with
    | Err e' => exact absurd hr1 (by simp [ResIs])
    | Ok u =>
      simp only [Std.uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
      obtain ⟨⟨st, qc', h'⟩, estep, hq2⟩ := okKeeps_bind_eq hq
      simp only [Std.uncurry_apply_pair] at hq2
      have hF : PartyQ.Fits st qc' := by
        by_contra hF; rw [if_pos hF] at hq2; exact absurd hq2 Aeneas.Std.fail_not_ok
      rw [if_neg (not_not.2 hF)] at hq2
      have hfit' : (∀ m, st = .waiting m → FitsV m) ∧ (∀ m, qc'.left = some m → FitsV m) :=
        ⟨fun m hm b hb => hF.1 b (by rw [hm, hb]), fun m hm b hb => hF.2 b (by rw [hm, hb])⟩
      have hph : p1.host = q1.host := hm1.host
      refine spec_bind (refruns_run_spec X hf hc p1.host g hs (by rw [hph]; exact estep) hfit'.1) fun z hz => ?_
      obtain ⟨stand, c1, h1⟩ := z
      obtain ⟨hst, ht1, hl1, hd1, hs1, hh1'⟩ := hz
      dsimp only at hst ht1 hl1 hd1 hs1 hh1'
      refine spec_bind (refruns_left_spec c1 (by rw [hl1]; exact hfit'.2)) fun z hz => ?_
      obtain ⟨lo, c2⟩ := z
      obtain ⟨hlo, hc2, hs2⟩ := hz
      dsimp only at hlo hc2 hs2
      obtain ⟨-, -, -, -, -, -, -, hqd, -⟩ := refruns_chain_step X hf hc q1.host _ estep
      obtain ⟨d, hd, hdu, -⟩ := hc
      simp only [Std.uncurry_apply_pair, party_sound_eq]
      subst hh1'
      rcases lo with _ | _ | v <;> simp only [Std.uncurry_apply_pair, bind_tc_ok, secret.Secret.new]
      all_goals
        cases st with
        | waiting m =>
          cases stand with
          | Err e => exact absurd hst (by simp [StandIs])
          | Ok sv =>
            cases sv with
            | Done o' => exact absurd hst (by simp [StandIs])
            | Waiting mv =>
              simp only [bind_tc_ok, Std.uncurry_apply_pair, Bool.false_eq_true, if_false]
              have hmv : mv.map (fun v => Rust.bytes v.val) = m := hst
              simp only [PartyQ.afterStep] at hq2
              by_cases hsd : Host.sound h1 = true
              · simp only [PartyQ.sound, hsd, if_true] at hq2
                have hy := (Result.ok_injective hq2).symm
                simp only [PartyQ.settle, PartyQ.dropIfEnded] at hy
                simp only [hsd, if_true, core.result.Result.is_err, bind_tc_ok, Bool.false_eq_true, if_false]
                have hw : Rel.WaitIs (Parts.DutyIs X) host.ChainDone.runOn (o, n, c2) (Rel.num o, n.val, qc') :=
                  ⟨rfl, rfl, d, hqd ▸ hd, by rw [hc2]; exact hd1.trans hdu, by rw [hc2]; exact ht1, hs2.trans hs1⟩
                refine spec_bind (Rel.MapIs.insert Rel.num_inj Rel.run_cmp hm1.waiting r hw) fun z hz => ?_
                obtain ⟨bm0, bm⟩ := z
                obtain ⟨-, hbm⟩ := hz
                simp only [Std.uncurry_apply_pair]
                subst hy
                cases mv with
                | none =>
                  subst hmv
                  exact (spec_ok _).2 ⟨trivial, { mis_host X hm1 h1 with waiting := hbm }⟩
                | some v =>
                  subst hmv
                  exact (spec_ok _).2 ⟨rfl, { mis_host X hm1 h1 with waiting := hbm }⟩
              · simp only [PartyQ.sound, hsd, if_false, Bool.false_eq_true] at hq2
                have hy := (Result.ok_injective hq2).symm
                subst hy
                simp only [hsd, Bool.false_eq_true, if_false]
                cases mv with
                | none =>
                  exact (spec_ok _).2 ⟨rfl, mis_empty X hm1 h1⟩
                | some v =>
                  simp only [core.mem.drop, bind_tc_ok]
                  exact (spec_ok _).2 ⟨rfl, mis_empty X hm1 h1⟩
        | done od =>
          cases stand with
          | Err e => exact absurd hst (by simp [StandIs])
          | Ok sv =>
            cases sv with
            | Waiting mv => exact absurd hst (by simp [StandIs])
            | Done dd =>
              have hdd : Parts.doneQ dd = od := hst
              subst hdd
              simp only [bind_tc_ok, Std.uncurry_apply_pair, Bool.false_eq_true, if_false]
              simp only [PartyQ.afterStep] at hq2
              by_cases hsd : Host.sound h1 = true
              · simp only [PartyQ.sound, hsd, if_true] at hq2
                have hy := (Result.ok_injective hq2).symm
                subst hy
                simp only [hsd, if_true, core.result.Result.is_err, bind_tc_ok, Bool.false_eq_true, if_false]
                cases dd with
                | Key rep =>
                  simp only [Parts.doneQ, PartyQ.settle, PartyQ.dropIfEnded]
                  refine spec_bind (drop_steps_ref X (mis_host X hm1 h1) o hn1) fun p' hp' => (spec_ok _).2 ⟨rfl, hp'⟩
                | Batch rb =>
                  simp only [Parts.doneQ, PartyQ.settle, PartyQ.dropIfEnded]
                  refine spec_bind (Rel.MapIs.insert Rel.num_inj Rel.run_cmp hm1.ready r (rfl : rb = rb)) fun z hz => ?_
                  obtain ⟨z0, bm⟩ := z
                  obtain ⟨-, hbm⟩ := hz
                  exact (spec_ok _).2 ⟨trivial, { mis_host X hm1 h1 with ready := hbm }⟩
                | Signing l =>
                  cases l with
                  | none => exact (spec_ok _).2 ⟨trivial, mis_host X hm1 h1⟩
                  | some v => exact (spec_ok _).2 ⟨rfl, mis_host X hm1 h1⟩
                | Reshared l =>
                  simp only [Parts.doneQ, PartyQ.settle, PartyQ.dropIfEnded]
                  refine spec_bind (drop_steps_ref X (mis_host X hm1 h1) o hn1) fun p' hp' => (spec_ok _).2 ⟨rfl, hp'⟩
                | Helped l =>
                  simp only [Parts.doneQ, PartyQ.settle, PartyQ.dropIfEnded]
                  refine spec_bind (drop_steps_ref X (mis_host X hm1 h1) o hn1) fun p' hp' => (spec_ok _).2 ⟨rfl, hp'⟩
              · simp only [PartyQ.sound, hsd, if_false, Bool.false_eq_true] at hq2
                have hy := (Result.ok_injective hq2).symm
                subst hy
                simp only [hsd, Bool.false_eq_true, if_false]
                cases dd with
                | Signing l =>
                  cases l with
                  | none => exact (spec_ok _).2 ⟨rfl, mis_empty X hm1 h1⟩
                  | some v =>
                    simp only [secret.Secret.new, core.mem.drop, bind_tc_ok]
                    exact (spec_ok _).2 ⟨rfl, mis_empty X hm1 h1⟩
                | Reshared l =>
                  simp only [secret.Secret.new, core.mem.drop, bind_tc_ok]
                  exact (spec_ok _).2 ⟨rfl, mis_empty X hm1 h1⟩
                | Helped l =>
                  simp only [secret.Secret.new, core.mem.drop, bind_tc_ok]
                  exact (spec_ok _).2 ⟨rfl, mis_empty X hm1 h1⟩
                | _ => exact (spec_ok _).2 ⟨rfl, mis_empty X hm1 h1⟩
        | ended ee =>
          cases stand with
          | Ok sv => exact absurd hst (by cases sv <;> simp [StandIs])
          | Err e' =>
            have hee : Parts.endQ e' = ee := hst
            subst hee
            have hql := (hlo.trans hl1).symm
            simp only [bind_tc_ok, Std.uncurry_apply_pair]
            rcases e' with t | _ | _ | _ | _ | _ | _
            · cases t
              all_goals
                simp only [PartyQ.afterStep, Parts.endQ, Parts.testNo] at hq2
                simp only [bind_tc_ok, Std.uncurry_apply_pair, Bool.false_eq_true, if_false]
                by_cases hsd : Host.sound h1 = true
                · simp only [PartyQ.sound, hsd, if_true] at hq2
                  have hy := (Result.ok_injective hq2).symm
                  subst hy
                  simp only [hsd, if_true, core.result.Result.is_err, bind_tc_ok]
                  refine spec_bind (drop_steps_ref X (mis_host X hm1 h1) o hn1) fun p' hp' => ?_
                  simp only [PartyQ.settle, PartyQ.dropIfEnded, PartyQ.leftOf, hql]
                  simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual, core.convert.FromSame.from, bind_tc_ok, spec_ok, ResIs, StepIs, Parts.endQ, Parts.testNo, core.mem.drop, core.mem.take,
                      secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut, End.Insts.CoreCmpPartialEqEnd.eq, Aeneas.Std.Discriminant.read_discriminant, End.read_discriminant,
                      core.result.Result.Insts.CoreOpsTry.branch, secret.Secret.new, alloc.vec.Vec.Insts.CoreDefaultDefault.default,
                      alloc.vec.Vec.new]
                  try exact hp'
                · simp only [PartyQ.sound, hsd, if_false, Bool.false_eq_true] at hq2
                  have hy := (Result.ok_injective hq2).symm
                  subst hy
                  simp only [hsd, Bool.false_eq_true, if_false]
                  simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual, core.convert.FromSame.from, bind_tc_ok, spec_ok, ResIs, StepIs, Parts.endQ, Parts.testNo, core.mem.drop, core.mem.take,
                      secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut, End.Insts.CoreCmpPartialEqEnd.eq, Aeneas.Std.Discriminant.read_discriminant, End.read_discriminant,
                      core.result.Result.Insts.CoreOpsTry.branch, secret.Secret.new, alloc.vec.Vec.Insts.CoreDefaultDefault.default,
                      alloc.vec.Vec.new]
                  try exact mis_empty X hm1 h1
            case Source =>
              simp only [PartyQ.afterStep, Parts.endQ] at hq2
              simp only [PartyQ.sound, Host.fail, Bool.false_eq_true, if_false] at hq2
              have hy := (Result.ok_injective hq2).symm
              subst hy
              simp only [bind_tc_ok, Std.uncurry_apply_pair, if_true, Bool.false_eq_true, if_false]
              refine spec_bind (Pₘ := fun h2 => h2 = Host.fail h1)
                (by simp only [host.Host.fail]; exact (spec_ok _).2 rfl) fun h2 hh2 => ?_
              subst hh2
              simp only [Host.fail, Bool.false_eq_true, if_false, Std.uncurry_apply_pair]
              simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual, core.convert.FromSame.from, bind_tc_ok, spec_ok, ResIs, StepIs, Parts.endQ, Parts.testNo, core.mem.drop, core.mem.take,
                  secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut, End.Insts.CoreCmpPartialEqEnd.eq, Aeneas.Std.Discriminant.read_discriminant, End.read_discriminant,
                  core.result.Result.Insts.CoreOpsTry.branch, secret.Secret.new, alloc.vec.Vec.Insts.CoreDefaultDefault.default,
                      alloc.vec.Vec.new]
              try exact mis_empty X hm1 _
            all_goals
              simp only [PartyQ.afterStep, Parts.endQ, Parts.testNo] at hq2
              simp only [bind_tc_ok, Std.uncurry_apply_pair, Bool.false_eq_true, if_false]
              by_cases hsd : Host.sound h1 = true
              · simp only [PartyQ.sound, hsd, if_true] at hq2
                have hy := (Result.ok_injective hq2).symm
                subst hy
                simp only [hsd, if_true, core.result.Result.is_err, bind_tc_ok]
                refine spec_bind (drop_steps_ref X (mis_host X hm1 h1) o hn1) fun p' hp' => ?_
                simp only [PartyQ.settle, PartyQ.dropIfEnded, PartyQ.leftOf, hql]
                simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual, core.convert.FromSame.from, bind_tc_ok, spec_ok, ResIs, StepIs, Parts.endQ, Parts.testNo, core.mem.drop, core.mem.take,
                    secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut, End.Insts.CoreCmpPartialEqEnd.eq, Aeneas.Std.Discriminant.read_discriminant, End.read_discriminant,
                    core.result.Result.Insts.CoreOpsTry.branch, secret.Secret.new, alloc.vec.Vec.Insts.CoreDefaultDefault.default,
                      alloc.vec.Vec.new]
                try exact hp'
              · simp only [PartyQ.sound, hsd, if_false, Bool.false_eq_true] at hq2
                have hy := (Result.ok_injective hq2).symm
                subst hy
                simp only [hsd, Bool.false_eq_true, if_false]
                simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual, core.convert.FromSame.from, bind_tc_ok, spec_ok, ResIs, StepIs, Parts.endQ, Parts.testNo, core.mem.drop, core.mem.take,
                    secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut, End.Insts.CoreCmpPartialEqEnd.eq, Aeneas.Std.Discriminant.read_discriminant, End.read_discriminant,
                    core.result.Result.Insts.CoreOpsTry.branch, secret.Secret.new, alloc.vec.Vec.Insts.CoreDefaultDefault.default,
                      alloc.vec.Vec.new]
                try exact mis_empty X hm1 h1
end RefRuns
end Refine.MoulinMajorityFull
