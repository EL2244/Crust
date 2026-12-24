import Refine.GlazeJoined.Proof.Sign.AnswerTop
/-! # The calls of a signer -/
noncomputable section
namespace Refine.GlazeJoined.Sign
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_joined Classical
open Common (Bytes)
open Fips204 (R)
open Mldsa (Gives read intProduct par)
open Glaze (F Four Flow Runs Words64 Holds Canon Small Vec cshake fp fourOf ip text strs stream digest two eight setOf latentOf fixedOf ranges Named)
open glaze_proof.field (Fp)
attribute [local irreducible] Glaze.Runs
set_option linter.unusedSectionVars false

section
variable [Ext] {g : keys.Group} {A Φ} {K : keys.Key}
theorem open_sent_spec (s : sign.Signer) (msg : Slice U8) : s.open_sent msg ⦃ _ => True ⦄ := by
  unfold sign.Signer.open_sent
  split
  · exact (spec_ok _).2 trivial
  rename_i p _
  refine spec_bind (block_spec p msg) fun r hr => ?_
  cases r with
  | Err => exact (spec_ok _).2 trivial
  | Ok b =>
    cases e : (poolOf p).block (bytes msg.val) <;> simp only [e, Res] at hr
    refine spec_bind (vec_at _ b (hr.1 ▸ hr.2)) fun x _ => ?_
    cases x <;> simp [ct.open_slice]
/-- A step of the pool is a step of the signer. -/
theorem on_pool {p last} (E : Env g A Φ K) {x : Result (core.result.Result (Vec U8) sign.Abort × sign.Pool)} {t : Step Pool}
    (h : Runs x t (Gave (setting g A Φ) K)) : Runs (x >>= fun (r, p1) => ok (r, (⟨⟨g⟩, K, some p1, last⟩ : sign.Signer)))
      (t.map fun (r, q) => (r, { signerOf ⟨⟨g⟩, K, some p, last⟩ with pool := some q })) (Told text g A Φ K) := by
  refine Glaze.Runs.map h ?_
  rintro ⟨r, p1⟩ ⟨y, q⟩ - ⟨h1, h2, h3⟩
  refine (spec_ok _).2 ⟨h1, ?_, rfl, rfl, ?_⟩
  · cases h2; rfl
  · rintro _ ⟨⟩; exact ⟨E, h3⟩
/-- After the step, the call opens what it sends. -/
theorem opens {x : Result (core.result.Result (Vec U8) sign.Abort × sign.Signer)} {t} (h : Runs x t (Told text g A Φ K))
    {k : core.result.Result (Vec U8) sign.Abort × sign.Signer → Result _} (hk : ∀ r, k r ⦃ r' => r' = r ⦄) : Runs (x >>= k) t (Told text g A Φ K) :=
  Runs.then _ h fun r _ q => spec_mono (hk r) fun _ e => e ▸ q
theorem told {α : Type} {f : α → Bytes} {x : Result (core.result.Result α sign.Abort × sign.Signer)} {t} (h : Runs x t (Told f g A Φ K)) :
    Runs (x >>= fun (r, s') => pure (outcome f r, s')) t fun r y => r.1 = y.1 ∧ signerOf r.2 = y.2 ∧ Held g A Φ K r.2 :=
  Runs.then _ h fun _ _ q => (spec_ok _).2 q

theorem step_runs (B : Given) (P : Premises g A Φ K) {s} (I : Held g A Φ K s) (a : Ask) (ha : a.Ok (setting g A Φ)) :
    Runs (a.run s) ((signerOf s).step cshake (setting g A Φ) (keyOf g A K) a.call) fun r y => r.1 = y.1 ∧ signerOf r.2 = y.2 ∧ Held g A Φ K r.2 := by
  have tk := fun r => take_spec B P I r
  obtain ⟨sg, sk, sp, sl⟩ := s
  obtain ⟨rfl, rfl, I3⟩ : sg = ⟨g⟩ ∧ sk = K ∧ _ := ⟨I.group, I.key, I.pool⟩
  have no {α : Type} (f : α → Bytes) (e : sign.Abort) : Runs (ok (.Err e, (⟨⟨g⟩, sk, sp, sl⟩ : sign.Signer)))
    (some (.error (abortOf e), signerOf ⟨⟨g⟩, sk, sp, sl⟩)) (Told f g A Φ sk) := Glaze.Runs.ok ⟨rfl, rfl, I⟩
  have sent (msg : Slice U8) (r : core.result.Result (Vec U8) sign.Abort × sign.Signer) := open_sent_spec r.2 msg
  have plain (p) (h : sp = some p) : sk.form.tossed = ok false := by
    obtain ⟨b, e, hb⟩ := spec_imp_exists (tossed_spec sk.form)
    have := (I3 p h).1.form ▸ (I3 p h).1.made.row.2.1
    rw [e, show b = false from Bool.eq_false_iff.2 fun c => by have := hb.1 c; omega]
  cases a with
  | take r => exact told (tk r ha)
  | retire b =>
    refine told ?_
    cases sp with
    | none => exact no _ .Coordinator
    | some p =>
      obtain ⟨E, G⟩ := I3 p rfl
      simp only [sign.Signer.retire, Signer.step, Ask.call, signerOf, Option.map_some, List.length_map, alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref, bind_tc_ok]
      split
      · have hb : b.val < p.state.val.length := by scalar_tac
        rw [if_pos hb]
        refine rb (vec_mut _ b hb) ?_
        rintro ⟨_, back⟩ ⟨-, hv⟩
        refine rb (wipe_spec E (G.put _ _ .Spent (hv _) trivial) b (by simp [hv, hb])) fun q ⟨r1, r2, _⟩ => Glaze.Runs.ok ⟨rfl, ?_, rfl, rfl, ?_⟩
        · rw [put_eq p _ _ _ (hv _)] at r1
          exact congrArg (fun x => (⟨some x, _⟩ : Signer)) r1
        · rintro _ ⟨⟩; exact ⟨E, r2⟩
      · rw [if_neg (by scalar_tac)]; exact no _ .Coordinator
  | commit m u =>
    refine told ?_
    simp only [sign.Signer.commit, sign.Signer.commit_on, lift, bind_tc_ok, alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref]
    cases sp with
    | none => exact no _ .Coordinator
    | some p =>
      have := commit_runs (I3 p rfl).1 (I3 p rfl).2 m u.to_slice ⟨ha, by simp⟩
      rw [to_slice_val] at this
      exact on_pool (I3 p rfl).1 this
  | reveal m a =>
    refine told (opens ?_ ?_)
    · simp only [sign.Signer.reveal_closed, sign.names, kd, array_eq, bind_tc_ok, alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref]
      refine rb (?_ : WP.spec _ fun c : Bool => c = true ↔ bytes a.key.val = (keyOf g A sk).group ∧ nats a.set.val = (keyOf g A sk).set) fun c hc => ?_
      · split
        · rename_i h
          refine spec_bind (vec_full _) fun x ex => ?_
          rw [sizes_eq, spec_ok, decide_eq_true_eq, ex, of_decide_eq_true h]
          exact ⟨fun e => ⟨rfl, congrArg nats e⟩, fun e => nats_inj.1 e.2⟩
        · rename_i h
          exact (spec_ok _).2 ⟨nofun, fun e => absurd (decide_eq_true (Std.Array.ext _ _ (bytes_inj.1 e.1))) h⟩
      cases sp with
      | none => exact no _ .Coordinator
      | some p =>
        simp only [Signer.step, Ask.call, signerOf, Option.map_some]
        split
        · rename_i h
          rw [if_pos (hc.1 h)]
          exact on_pool (p := p) (I3 p rfl).1 (reveal_runs (I3 p rfl).1 (I3 p rfl).2 m a.message ha.2)
        · rename_i h
          rw [if_neg (mt hc.2 h)]
          exact no _ .Key
    · rintro ⟨r, s⟩
      cases r <;> simp only [uncurry_apply_pair, branch_ok, branch_err, residual, bind_tc_ok, ct.open_slice]
      · exact spec_bind (open_sent_spec s m) fun _ _ => (spec_ok _).2 rfl
      · exact (spec_ok _).2 rfl
  | score m u =>
    refine told ?_
    simp only [sign.Signer.score, lift, bind_tc_ok]
    refine opens ?_ ?_
    · simp only [sign.Signer.score_closed, bind_tc_ok, alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref]
      cases sp with
      | none => exact no _ .Coordinator
      | some p =>
        have := score_runs (I3 p rfl).1 (I3 p rfl).2 m u.to_slice ⟨ha, by simp⟩
        rw [to_slice_val] at this
        exact on_pool (I3 p rfl).1 this
    · rintro ⟨r, s⟩
      cases r <;> simp only [uncurry_apply_pair, branch_ok, branch_err, residual, bind_tc_ok, ct.open_slice]
      · exact spec_bind (open_sent_spec s m) fun _ _ => (spec_ok _).2 rfl
      · exact (spec_ok _).2 rfl
  | prove m u =>
    refine told ?_
    simp only [sign.Signer.prove, lift, bind_tc_ok]
    refine opens ?_ ?_
    · simp only [sign.Signer.prove_closed, bind_tc_ok, alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref, kd]
      cases sp with
      | none => exact no _ .Coordinator
      | some p =>
        have := prove_runs (I3 p rfl).1 (I3 p rfl).2 m u.to_slice ⟨ha, by simp⟩
        rw [to_slice_val] at this
        simp only [plain p rfl, bind_tc_ok, Bool.false_eq_true, if_false]
        exact on_pool (I3 p rfl).1 this
    · rintro ⟨r, s⟩
      cases r <;> simp only [uncurry_apply_pair, branch_ok, branch_err, residual, bind_tc_ok, ct.open_slice] <;> exact (spec_ok _).2 rfl
  | answer m =>
    refine told ?_
    simp only [sign.Signer.answer, bind_tc_ok, alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref, kd]
    cases sp with
    | none => exact no _ .Coordinator
    | some p =>
      simp only [plain p rfl, bind_tc_ok, Bool.false_eq_true, if_false]
      exact on_pool (I3 p rfl).1 (answer_runs (I3 p rfl).1 (I3 p rfl).2 m ha)

theorem held_of (B : Given) (P : Premises g A Φ K) {h s} (a : After g (setting g A Φ) K h s) : Held g A Φ K s := by
  induction a with
  | new e =>
    have : sign.Signer.new ⟨g⟩ K ⦃ s => Held g A Φ K s ⦄ := (spec_ok _).2 ⟨rfl, rfl, nofun⟩
    rwa [e, spec_ok] at this
  | step _ ha e ih =>
    have := (step_runs B P ih _ ha).dspec
    rw [e, dspec_ok] at this
    obtain ⟨_, -, h⟩ := this
    exact h.2.2

end
theorem signs_of (B : Given) : Signs := fun g A Φ K P => ⟨(spec_ok _).2 rfl, fun _ s a => by
  have I := held_of B P a
  exact ⟨congrArg ok I.key, congrArg ok I.key, fun x hx => (step_runs B P I x hx).mono fun _ _ _ h => ⟨h.1, h.2.1⟩⟩⟩

end Refine.GlazeJoined.Sign
