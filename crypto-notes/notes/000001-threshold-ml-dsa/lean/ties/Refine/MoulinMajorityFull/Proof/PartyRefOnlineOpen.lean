import Refine.MoulinMajorityFull.Proof.PartyRefOnlineFacts
open Common Rust
open MoulinMajority moulin_majority_full.link moulin_majority_full.participant moulin_majority_full.signing
noncomputable section
namespace Refine.MoulinMajorityFull.RefOnline
open Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_majority_full Shared.Games Classical alloc.collections.btree.map

theorem online_branch_ok {T ε : Type} (x : T) : core.result.Result.Insts.CoreOpsTry.branch (.Ok x : core.result.Result T ε) =
    ok (.Continue x) := rfl
theorem online_branch_err {T ε : Type} (e : ε) : core.result.Result.Insts.CoreOpsTry.branch (.Err e : core.result.Result T ε) =
    ok (.Break (.Err e)) := rfl
theorem online_ok_or_some {α ε : Type} (x : α) (e : ε) : core.option.Option.ok_or (some x) e = ok (.Ok x) := rfl
theorem online_ok_or_none {α ε : Type} (e : ε) : core.option.Option.ok_or (none : Option α) e = ok (.Err e) := rfl
theorem online_vec_of (S : Slice U8) : ∃ v, vec (bytes S.val) = ok v ∧ alloc.vec.Vec.deref v = S := by
  have hS : (bytes S.val).length ≤ Usize.max := by simp
  obtain ⟨v, e, hv⟩ := spec_imp_exists (vec_spec (bytes S.val) hS)
  exact ⟨v, e, Slice.ext _ _ (by rw [Code.deref_val]; exact bytes_injective hv)⟩
theorem online_value_ok {β : Type} (x : β) : Parts.value (ok x) = some x := by
  unfold Parts.value returned
  split
  · next h => exact congrArg some (cast (by rw [Result.ok.injEq]) h.choose_spec : x = h.choose).symm
  · next h => exact absurd ⟨x, rfl⟩ h
theorem online_from_residual {T : Type} (e : End) :
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual T (core.convert.FromSame End)
      (.Err e) = ok (.Err e) := by
  simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
    core.convert.FromSame.from]
theorem take_refused [X : Rust.Ext] (a : Attempts) (approved : Bool) (listed message : Slice U8) :
    OkKeeps (fun y => ∀ e, y.1 = .Err e → y.2 = a) (Attempts.take a approved listed message) := by
  unfold Attempts.take
  refine okKeeps_bind fun _ => okKeeps_bind fun _ => okKeeps_bind fun _ => okKeeps_bind fun _ => okKeeps_bind fun r => ?_
  cases r <;> simp only [online_branch_ok, online_branch_err, online_from_residual, bind_tc_ok]
  · refine okKeeps_bind fun z => ?_
    obtain ⟨s, t⟩ := z
    exact okKeeps_bind fun _ => okKeeps_bind fun _ => okKeeps_bind fun _ => okKeeps_bind fun _ => okKeeps_bind fun _ =>
      okKeeps_bind fun _ => okKeeps_ok fun _ e => by cases e
  · exact okKeeps_ok fun _ _ => rfl
theorem base_online_returns [X : Rust.Ext] (b : link.Base) (tr m : Slice U8) : Base.signing b tr m ⦃ _ => True ⦄ := by
  unfold Base.signing
  simp only [Aeneas.Std.lift, bind_tc_ok]
  refine spec_bind (hash_spec (spells_toStr "sign" (by decide +kernel)) _) fun dg _ => ?_
  simp [alloc.sync.Arc.Insts.CoreCloneClone.clone]

variable {X : Rust.Ext}
theorem party_open_online_ref (hbg : BeginRef X) (hdr : DropRef X) {p : Participant}
    {s : SignerQ batch.Ready Signing} (h : MI X p s.party) (hsz : p.signings.items.length < Usize.max)
    (hn : p.waiting.items.length ≤ Usize.max) (b : participant.Run) (req : Slice U8) (hl : (bytes req.val).length < 2 ^ 61) {rid tries msg : Bytes}
    (hd : (decodeParts (bytes req.val)).filter (·.length = 3) = some [rid, tries, msg]) {y}
    (hq : SignerQ.online X.toTables (Parts.ops X) (Parts.run X) s (Rel.num b) rid tries msg = .ok y) :
    Participant.open_signing p b req ⦃ z => StartIs z.1 (y.2.1, y.1) ∧ MI X z.2 y.2.2.party ⦄ := by
  have hd' : decodeParts (bytes req.val) = some [rid, tries, msg] := by
    revert hd; cases decodeParts (bytes req.val) <;> simp [Option.filter]
  unfold Participant.open_signing
  refine spec_bind (spans_spec req 3#usize) fun o ho => ?_
  have hg := Decodes.game ho hl
  cases o with
  | none => exact absurd rfl (hg _ hd')
  | some l =>
    obtain ⟨ps, hps, -, hparts⟩ := hg
    rw [hd'] at hps; cases hps
    simp only [online_ok_or_some, online_branch_ok, bind_tc_ok]
    refine Code.vec_part_bind hparts 0#usize (by simp) fun ridS hrid => ?_
    refine Code.vec_part_bind hparts 1#usize (by simp) fun trS htr => ?_
    refine Code.vec_part_bind hparts 2#usize (by simp) fun msgS hmsg => ?_
    replace hrid : bytes ridS.val = rid := by simpa using hrid
    replace htr : bytes trS.val = tries := by simpa using htr
    replace hmsg : bytes msgS.val = msg := by simpa using hmsg
    step with Rel.MapIs.get_mut Rel.num_inj Rel.run_cmp h.ready b as ⟨o1, back, hr1, hback, hnone⟩
    unfold SignerQ.online at hq
    have hready := h.ready
    generalize hr : s.party.ready (Rel.num b) = rq at hr1 hq
    cases hr1 with
    | none =>
      simp only [pure] at hq
      cases Result.ok_injective hq
      show (ok (core.result.Result.Err End.NoRun, { p with ready := back none }) :
        Result (core.result.Result (participant.Run × participant.Step) End × Participant)) ⦃ _ ⦄
      refine (spec_ok _).2 ⟨rfl, ?_⟩
      exact { h with ready := hnone }
    | @some rb rb' e =>
      subst e
      simp only at hq
      refine spec_bind (Array.Insts.CoreCmpPartialEqShared0Slice.eq_spec core.cmp.PartialEqU8 (fun _ _ => rfl) rb.base.rid ridS) fun bb hbb => ?_
      by_cases hid : rb.base.rid.val = ridS.val
      · have heq : (Parts.ops X).sid rb = rid := by
          show bytes rb.base.rid.val = rid; rw [← hrid, hid]
        rw [if_neg (not_not.2 heq)] at hq
        rw [hbb]
        simp only [hid, decide_true, if_true, Aeneas.Std.lift, bind_tc_ok]
        refine spec_bind (hash_spec (spells_toStr "approval" (by decide +kernel)) _) fun ap hap => ?_
        refine spec_bind (Rel.MapIs.contains_key Rel.dig_cmp h.messages ap) fun apd hapd => ?_
        have hapq : Rel.dig ap = SignerQ.approval X.toTables ((Parts.ops X).keyShare rb) msg := by
          rw [hap, Rel.dig]
          show Rust.fixed (64#usize : Usize).val (arr 64#usize _).val = _
          erw [fixed_arr]
          show X.hashOf "approval" _ = X.toTables.hashOf "approval" [List.ofFn (Rust.fixed 64 rb.key_share.val), msg]
          rw [ofFn_fixed 64 rb.key_share.val (by simp)]
          congr 1
          simp [parts, Array.make, hmsg]
        replace hapd : apd = s.party.messages (SignerQ.approval X.toTables ((Parts.ops X).keyShare rb) msg) := by
          rw [hapd, hapq]; cases s.party.messages _ <;> rfl
        have hex : ∃ r1 t, (haveI := X; Attempts.take rb.attempts apd trS msgS) = ok (r1, t) := by
          cases ho : (Parts.ops X).take rb apd tries msg with
          | none =>
            rw [← hapd, ho] at hq
            exact absurd hq Aeneas.Std.fail_not_ok
          | some res =>
            obtain ⟨v1, e1, d1⟩ := online_vec_of trS
            obtain ⟨v2, e2, d2⟩ := online_vec_of msgS
            simp only [Parts.ops] at ho
            rw [← htr, ← hmsg, e1, bind_tc_ok, e2, bind_tc_ok, d1, d2] at ho
            cases hval : Parts.value (haveI := X; Attempts.take rb.attempts apd trS msgS) with
            | none => rw [hval] at ho; cases ho
            | some v =>
              refine ⟨v.1, v.2, ?_⟩
              unfold Parts.value returned at hval
              split at hval
              · next hh => cases hval; exact hh.choose_spec
              · cases hval
        obtain ⟨r1, t, hv⟩ := hex
        have hops : (Parts.ops X).take rb apd tries msg = some (match r1 with
            | .Ok w => .ok (w, { rb with attempts := t }) | .Err e => .error (Parts.endQ e)) := by
          obtain ⟨v1, e1, d1⟩ := online_vec_of trS
          obtain ⟨v2, e2, d2⟩ := online_vec_of msgS
          have hval : Parts.value (do
              let s ← vec tries; let m ← vec msg
              haveI := X; Attempts.take rb.attempts apd (alloc.vec.Vec.deref s) (alloc.vec.Vec.deref m)) = some (r1, t) := by
            rw [← htr, ← hmsg, e1, bind_tc_ok, e2, bind_tc_ok, d1, d2, hv]
            exact online_value_ok _
          simp only [Parts.ops]
          rw [hval]
          cases r1 <;> rfl
        rw [← hapd, hops] at hq
        have htake : Attempts.take rb.attempts apd trS msgS ⦃ z => z = (r1, t) ⦄ := by rw [hv]; exact (spec_ok _).2 rfl
        step with htake as ⟨r1', t', hrt⟩
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hrt
        have hmi' : MI X { p with ready := back (some { rb with attempts := t' }) }
            { s.party with ready := Function.update s.party.ready (Rel.num b) (some { rb with attempts := t' }) } :=
          { h with ready := hback _ _ rfl rfl }
        cases r1' with
        | Err e =>
          simp only [pure] at hq
          cases Result.ok_injective hq
          obtain rfl : t' = rb.attempts := take_refused _ _ _ _ _ hv e rfl
          simp only [online_branch_err, bind_tc_ok, online_from_residual]
          refine (spec_ok _).2 ⟨rfl, ?_⟩
          rw [Function.update_eq_self_iff.2 hr.symm] at hmi'
          exact hmi'
        | Ok wave1 =>
          simp only at hq
          obtain ⟨yb, hyb, hrest⟩ := okKeeps_bind_eq hq
          simp only [online_branch_ok, bind_tc_ok]
          obtain ⟨b1, hb1, -⟩ := spec_imp_exists (base_online_returns rb.base trS msgS)
          rw [hb1, bind_tc_ok]
          simp only [host.ChainDone.new, bind_tc_ok]
          have hDI : Parts.DutyIs X (DutyQ.online { rb with attempts := t' } tries msg wave1)
              (runs.Duty.Signing b1 wave1) := ⟨trS, msgS, htr, hmsg, hb1, rfl⟩
          have hwv := phases_begin _ _ _ _ yb hyb
          obtain ⟨r, x, m⟩ := yb
          step with hbg _ _ (some b) _ _ hmi' hDI hn _ hyb as ⟨r2, self1, hst, hmi2⟩
          cases r2 with
          | Err e =>
            simp only [StartIs] at hst
            subst hst
            simp only [pure] at hrest
            cases Result.ok_injective hrest
            simp only [online_branch_err, bind_tc_ok, online_from_residual]
            exact (spec_ok _).2 ⟨rfl, hmi2⟩
          | Ok val1 =>
            obtain ⟨r3, st⟩ := val1
            simp only [StartIs] at hst
            obtain ⟨hr3, rfl⟩ := hst
            subst hr3
            simp only [pure] at hrest
            cases Result.ok_injective hrest
            simp only [online_branch_ok, bind_tc_ok]
            step with Rel.MapIs.insert Rel.num_inj Rel.run_cmp hmi2.phases r3 hapq as ⟨old, bm1, hold, hbm1⟩
            have hl2 : self1.signings.items.length = p.signings.items.length := by
              have e : m.phases = s.party.phases := hwv
              exact MapIs_length hmi2.phases (e ▸ h.phases)
            have hl3 := MapIs_update_len Rel.num_inj hmi2.phases r3 _ hbm1
            have hmi3 : MI X { self1 with signings := bm1 } { m with phases := (Function.update m.phases (Rel.num r3)
                (some (SignerQ.approval X.toTables ((Parts.ops X).keyShare rb) msg))) } := { hmi2 with phases := hbm1 }
            refine spec_bind (prune_phases_ref hmi3 (show bm1.items.length ≤ Usize.max by omega)) fun p3 hp3 => ?_
            exact (spec_ok _).2 ⟨⟨rfl, rfl⟩, hp3⟩
      · have hne : (Parts.ops X).sid rb ≠ rid := by
          show bytes rb.base.rid.val ≠ rid
          rw [← hrid]; exact fun e => hid (bytes_injective e)
        rw [if_pos hne] at hq
        simp only [pure] at hq
        cases Result.ok_injective hq
        rw [hbb]
        simp only [hid, decide_false, Bool.false_eq_true, if_false]
        refine (spec_ok _).2 ⟨rfl, ?_⟩
        have hk := hback rb rb rfl rfl
        rw [show Function.update s.party.ready (Rel.num b) (some rb) = s.party.ready from by
          rw [← hr]; exact Function.update_eq_self _ _] at hk
        exact { h with ready := hk }

theorem party_online_ref (hs : SoundRef X) (hbg : BeginRef X) (hdr : DropRef X) {p : Participant}
    {s : SignerQ batch.Ready Signing} (h : MI X p s.party) (hsz : p.signings.items.length < Usize.max)
    (hn : p.waiting.items.length ≤ Usize.max) (hsnd : s.party.host.sound = true) (b : participant.Run)
    (req : Slice U8) (hl : (bytes req.val).length < 2 ^ 61) {rid tries msg : Bytes}
    (hd : (decodeParts (bytes req.val)).filter (·.length = 3) = some [rid, tries, msg])
    {y} (hq : SignerQ.online X.toTables (Parts.ops X) (Parts.run X) s (Rel.num b) rid tries msg = .ok y) :
    Participant.signing p b req ⦃ z => StartIs z.1 (y.2.1, y.1) ∧ MI X z.2 y.2.2.party ⦄ := by
  have hsq : s.party.sound = (.ok (), s.party) := by unfold PartyQ.sound; simp [hsnd]
  unfold Participant.signing
  step with hs p s.party h as ⟨r, p1, hr1, _hr2, hmi1⟩
  rw [hsq] at hr1 hmi1
  obtain rfl : r = .Ok () := hr1.2 rfl
  simp only [online_branch_ok, bind_tc_ok]
  have hsz1 : p1.signings.items.length < Usize.max := by rw [MapIs_length hmi1.phases h.phases]; exact hsz
  have hn1 : p1.waiting.items.length ≤ Usize.max := by rw [MapIs_length hmi1.waiting h.waiting]; exact hn
  exact party_open_online_ref hbg hdr hmi1 hsz1 hn1 b req hl hd hq

end Refine.MoulinMajorityFull.RefOnline
