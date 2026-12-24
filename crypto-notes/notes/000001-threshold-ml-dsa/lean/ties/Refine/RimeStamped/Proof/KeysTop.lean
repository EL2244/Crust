import Refine.RimeStamped.Proof.Confirm
import Refine.RimeStamped.Proof.Keygen
import Refine.Rime87.Proof.Top
/-! # The calls on keys -/
noncomputable section
namespace Rime.Mldsa87.StampedTie
attribute [local instance] plainForm
set_option linter.unusedSectionVars false
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Rust rime Rime.Mldsa87.Encoding Sess
open Common hiding fixed
variable [X : rime.Ext] {φ : Fns} {ρ : Row} {κ : Caps ρ.n} {O : Oracles φ κ}

export MaskedForm.Tie (stops_check)
namespace Sess
export MaskedForm.Tie.Sess (stops_on halts malformed start_at array_at take_at after_of form_differs stuck_spec)
end Sess
theorem refused (hX : Computes φ O) : Refused := fun d hd hx hn => by
  have rd (x : Slice U8) (e : x.val = d.val) : describe.Description.read x ⦃ r => r = .Err .Malformed ⦄ :=
    read_refused hX x (by simpa [e] using hd) (e ▸ hx) (e ▸ hn)
  have chk (b : Slice U8) : group.check_for d b ⦃ Stops ⦄ := by
    unfold group.check_for
    refine spec_bind (holds_spec d b hd) fun r e => ?_
    subst e
    split
    · exact try_ok _ _ (spec_mono (stops_check d b hd rd ‹_›) fun r e => .inl ⟨_, e, rfl⟩)
    · exact stops_on (.inr ⟨_, rfl, rfl⟩) _ Sess.residual
  have cnf (b : Slice U8) : confirm.check_confirmed d b ⦃ Stops ⦄ := by
    unfold confirm.check_confirmed
    refine spec_bind (start_at b) fun r0 h0 => spec_bind (array_at h0 _) ?_
    rintro ⟨_, r1⟩ (⟨_, rfl, k1⟩ | ⟨rfl, -⟩); swap; · exact halts _ Sess.residual
    refine try_ok _ _ ?_
    simp only [lift, bind_tc_ok]
    refine spec_bind (same_spec _ _) fun _ _ => spec_ite (fun _ => spec_bind (array_at k1 _) ?_) fun _ => malformed
    rintro ⟨_, r2⟩ (⟨_, rfl, k2⟩ | ⟨rfl, -⟩); swap; · exact halts _ Sess.residual
    refine try_ok _ _ (spec_bind (take_at k2 _) ?_)
    rintro ⟨_, r3⟩ (⟨_, rfl, -, -⟩ | ⟨rfl, -⟩); swap; · exact halts _ Sess.residual
    exact try_ok _ _ (spec_bind (chk _) fun r e => stops_on e _ Sess.residual)
  have grp (b : Slice U8) : group.group d b ⦃ Stops ⦄ := by
    unfold group.group
    exact spec_bind (chk b) fun r e => stops_on e _ Sess.residual
  have rcv (s) (b : Slice U8) : session.Signer.recover s d b ⦃ Stops ⦄ := by
    unfold session.Signer.recover share.recover
    refine spec_bind (holds_spec d b hd) fun r e => ?_
    subst e
    split
    · refine try_ok _ _ ?_
      simp only [LawfulMonad.bind_assoc]
      refine spec_bind (stops_check d b hd rd ‹_›) fun r e => ?_
      subst e
      refine try_err _ _ ?_
      simp only [Sess.residual, bind_tc_ok]
      refine try_err _ _ ?_
      simp only [Sess.residual]
      exact (spec_ok _).2 (.inl ⟨_, rfl, rfl⟩)
    · refine try_err _ _ ?_
      simp only [Sess.residual]
      exact (spec_ok _).2 (.inr ⟨_, rfl, rfl⟩)
  obtain ⟨h1, h2⟩ := Keygen.refused_start d (rd d rfl)
  refine ⟨h1, fun s fresh b => ⟨h2 s fresh, grp b, rcv s b, fun v => ?_, cnf b, ?_, ?_, ?_, fun gid j v c => ?_⟩⟩
  · unfold confirm.confirm
    exact spec_bind (chk b) fun r e => stops_on e _ Sess.residual
  · unfold halves.ClearGroup.new
    exact spec_bind (grp b) fun r e => stops_on e _ Sess.residual
  · unfold clear.ClearSigner.recover
    exact spec_bind (rcv s b) fun r e => stops_on e _ Sess.residual
  · unfold shaped.ShapedSigner.recover
    exact spec_bind (rcv s b) fun r e => stops_on e _ Sess.residual
  · unfold repair.repair_key repair.Signer.take_parcels repair.Signer.recover_repaired
    exact ⟨spec_bind (cnf b) fun r e => stops_on e _ Sess.residual, spec_bind (chk b) fun r e => stops_on e _ Sess.residual,
      spec_bind (chk b) fun r e => stops_on e _ Sess.residual⟩

omit X in
theorem repairable_spec {y : group.Group} (hr : IsRow y.row ρ) (j : U16) : repair.repairable y j = ok (.Err .Refused) := by
  unfold repair.repairable; simp [hr.seeded]
omit X in
/-- A call that reads a group of this row and then asks whether it has a repair. -/
theorem no_repair {α β : Type} {m : Result (Res β)} (row : β → group.Group) {r : Res β} (e : m = ok r) (hr : ∀ x, r = .Ok x → IsRow (row x).row ρ) (j : U16)
    {f : core.ops.control_flow.ControlFlow (core.result.Result core.convert.Infallible Abort) β → Result (Res α)}
    (k : β → core.ops.control_flow.ControlFlow (core.result.Result core.convert.Infallible Abort) Unit → Result (Res α))
    (h1 : ∀ e, f (.Break (.Err e)) = ok (.Err e)) (h2 : ∀ x e, k x (.Break (.Err e)) = ok (.Err e))
    (h3 : ∀ x, f (.Continue x) = repair.repairable (row x) j >>= fun r => core.result.Result.Insts.CoreOpsTry.branch r >>= k x) :
    (m >>= fun r => core.result.Result.Insts.CoreOpsTry.branch r >>= f) ⦃ After r ⦄ := by
  rw [e, bind_tc_ok]
  cases r with
  | Err e => exact try_err _ _ (by rw [h1]; exact (spec_ok _).2 rfl)
  | Ok x =>
    refine try_ok _ _ ?_
    rw [h3, repairable_spec (hr x rfl), bind_tc_ok]
    exact try_err _ _ (by rw [h2]; exact (spec_ok _).2 ⟨_, rfl, rfl⟩)
omit X in
theorem OnRecord.ok {α : Type} {p : Description (G φ κ)} {b : Bytes} {x : α} {next} (h : OnRecord p b (.Ok x : Res α) next) : ∃ y, next y := by
  by_contra n
  by_cases c : headBytes p <+: b
  · obtain ⟨_, e, -⟩ := h.2.1 c fun y a => n ⟨y, h.2.2 y a⟩; cases e
  · obtain ⟨_, e, -⟩ := h.1 c; cases e
theorem clear_of {y : group.Group} (h : IsRow y.row ρ) (d) : halves.ClearGroup.of y d = ok (.Err .Refused) := by
  unfold halves.ClearGroup.of
  simp only [h.form, form_differs (show params.Form.Stamped ≠ .Clear from nofun), bind_tc_ok, if_true]
theorem others_of (s d b) (hg : group.group d b ⦃ r => ∀ y, r = .Ok y → IsRow y.row ρ ⦄)
    (hs : session.Signer.recover s d b ⦃ r => ∀ x, r = .Ok x → IsRow x.g.row ρ ⦄) :
    group.group d b ⦃ r => halves.ClearGroup.new d b ⦃ After r ⦄ ⦄ ∧ session.Signer.recover s d b ⦃ r =>
      clear.ClearSigner.recover s d b ⦃ After r ⦄ ∧ shaped.ShapedSigner.recover s d b ⦃ After r ⦄ ⦄ := by
  have := big
  refine ⟨by unfold halves.ClearGroup.new; exact after_of hg Sess.residual fun y h => by simp only [clear_of h]; exact (spec_ok _).2 rfl, ?_⟩
  have a : session.Signer.recover s d b ⦃ r => clear.ClearSigner.recover s d b ⦃ After r ⦄ ⦄ := by
    unfold clear.ClearSigner.recover
    refine after_of hs Sess.residual fun x h => ?_
    step as ⟨a, ha⟩
    have ha : a.val = 2 ^ 32 := by scalar_tac
    step as ⟨b, hb⟩
    step as ⟨c, hc⟩
    have hc : c.val = 2 ^ 28 := by scalar_tac
    have := Refine.Gauss.new_spec (b, 1#u64) (c, 1#u64) x.g.row.level.l x.g.row.level.k
    rw [h.level.l', h.level.k, show b.val = 2 ^ 32 - 16 by omega, hc] at this
    refine spec_bind (this (by decide +kernel : Refine.Gauss.Fits (2 ^ 32 - 16, 1) (2 ^ 28, 1) 7 8)) fun _ _ => ?_
    rw [clear_of h, bind_tc_ok]
    exact try_err _ _ (by simp only [Sess.residual]; exact (spec_ok _).2 rfl)
  have a' : session.Signer.recover s d b ⦃ r => shaped.ShapedSigner.recover s d b ⦃ After r ⦄ ⦄ := by
    unfold shaped.ShapedSigner.recover
    exact after_of hs Sess.residual fun x h => by simp only [h.shaped, bind_tc_ok, Bool.false_eq_true, if_false]; exact (spec_ok _).2 rfl
  obtain ⟨r, e, h1⟩ := spec_imp_exists a
  rw [e, spec_ok] at a' ⊢
  exact ⟨h1, a'⟩
theorem open_begin {y : group.Group} (hr : IsRow y.row ρ) (s hds salts) : judge.OpenSession.begin y s hds salts ⦃ r => Refuses r .refused ⦄ := by
  have := hr.sizes; have hn := hr.n
  unfold judge.OpenSession.begin
  refine spec_bind (members_spec s) fun l _ => ?_
  simp only [Std.lift, bind_tc_ok]
  refine spec_bind (Pₘ := fun _ => True) (spec_ite (fun _ => spec_bind (U16.add_spec (by scalar_tac)) fun i _ =>
    spec_bind (place_spec s i) fun _ _ => (spec_ok _).2 trivial) fun _ => (spec_ok _).2 trivial) fun _ _ => ?_
  rw [hr.form, bind_tc_ok, form_differs (show params.Form.Stamped ≠ .Open from nofun), bind_tc_ok, if_pos (by simp)]
  exact (spec_ok _).2 ⟨_, rfl, rfl⟩
theorem others (hX : Computes φ O) (hρ : ρ ∈ served) {p : Description (G φ κ)} (hp : Names p) (d : Slice U8)
    (hd : bytes d.val = paramsBytes (wire φ κ) p) (s b) : group.group d b ⦃ r => halves.ClearGroup.new d b ⦃ After r ⦄ ⦄ ∧
      session.Signer.recover s d b ⦃ r => clear.ClearSigner.recover s d b ⦃ After r ⦄ ∧ shaped.ShapedSigner.recover s d b ⦃ After r ⦄ ⦄ := by
  refine others_of (ρ := ρ) s d b (spec_mono (group_spec hX hρ hp d hd b) ?_) (spec_mono (signer_recover hX hρ hp d hd s b) ?_)
  · rintro _ h x rfl
    obtain ⟨y, a⟩ := h.ok
    revert a; cases run O () (Mldsa87.check p y) with
    | none => rintro ⟨_, e, -⟩; cases e
    | some g => rintro ⟨_, e, k⟩; cases e; exact k.row
  · rintro _ h x rfl
    obtain ⟨y, a, k⟩ := h.ok
    obtain ⟨i, hi⟩ := Classical.not_forall_not.1 fun n => by obtain ⟨_, e, -⟩ := a n; cases e
    have k := k i hi
    revert k; cases run O () (Mldsa87.recover p (key s) i y) with
    | none => rintro ⟨_, e, -⟩; cases e
    | some g => rintro ⟨_, e, k, -⟩; cases e; exact k.1.row
theorem repairs (hX : Computes φ O) (hρ : ρ ∈ served) {p : Description (G φ κ)} (hp : Names p) (d : Slice U8)
    (hd : bytes d.val = paramsBytes (wire φ κ) p) (s b gid j) :
    confirm.check_confirmed d b ⦃ r => repair.repair_key s d b j ⦃ After r ⦄ ⦄ ∧ group.group d b ⦃ r =>
      (∀ v, repair.Signer.take_parcels s d b gid j v ⦃ After r ⦄) ∧ ∀ c, repair.Signer.recover_repaired s d b j c ⦃ After r ⦄ ⦄ := by
  have chk : group.check_for d b ⦃ r => ∀ x, r = .Ok x → IsRow x.g.row ρ ⦄ := by
    refine spec_mono (check_for_spec hX hρ hp d hd b) ?_
    rintro _ ⟨k1, k2, k3⟩ x rfl
    by_cases c : headBytes p <+: bytes b.val; swap; · cases k1 c
    by_cases c' : ∀ y, ¬ IsRecord p (bytes b.val) y; · cases k2 c c'
    obtain ⟨y, a⟩ := Classical.not_forall_not.1 c'
    have k := k3 y a
    split at k
    · obtain ⟨_, e, k⟩ := k; cases e; exact k.key.group.row
    · cases k
  have cnf : confirm.check_confirmed d b ⦃ r => ∀ x, r = .Ok x → IsRow x.row ρ ⦄ := by
    refine spec_mono (confirmed_spec hX hρ hp d hd b) ?_
    rintro _ ⟨k1, k2⟩ x rfl
    by_contra n
    obtain ⟨_, e, -⟩ := k1 fun data rest l e => by
      obtain ⟨y, a⟩ := (k2 data rest l e).ok
      revert a; cases run O () (Mldsa87.check p y) with
      | none => rintro ⟨_, e, -⟩; cases e
      | some g =>
        rw [Option.elim_some]; split
        · rintro ⟨_, e, -⟩; cases e
        · generalize unnamed _ _ = o; cases o <;> rintro ⟨_, e, a⟩ <;> cases e
          exact n a.row
    cases e
  obtain ⟨r, e, hr⟩ := spec_imp_exists cnf
  obtain ⟨r', e', hr'⟩ := spec_imp_exists chk
  have both : (∀ v, repair.Signer.take_parcels s d b gid j v ⦃ After r' ⦄) ∧ ∀ c, repair.Signer.recover_repaired s d b j c ⦃ After r' ⦄ := by
    refine ⟨fun v => ?_, fun c => ?_⟩
    · unfold repair.Signer.take_parcels; exact no_repair (·.g) e' hr' j _ Sess.residual (fun _ => Sess.residual) fun _ => rfl
    · unfold repair.Signer.recover_repaired; exact no_repair (·.g) e' hr' j _ Sess.residual (fun _ => Sess.residual) fun _ => rfl
  refine ⟨?_, ?_⟩
  · rw [e, spec_ok]; unfold repair.repair_key; exact no_repair id e hr j _ Sess.residual (fun _ => Sess.residual) fun _ => rfl
  · unfold group.group
    rw [e', bind_tc_ok]
    cases r' with
    | Err w => exact try_err _ _ (by simp only [Sess.residual]; exact (spec_ok _).2 both)
    | Ok x => exact try_ok _ _ ((spec_ok _).2 both)

theorem keys_of (hX : Computes φ O) (hρ : ρ ∈ served) {p : Description (G φ κ)} (hp : Names p) (d : Slice U8)
    (hd : bytes d.val = paramsBytes (wire φ κ) p) (R : Links φ κ) (h1 : R.run = Keygen.IsRun O p) (h2 : R.group = IsGroup O p)
    (h3 : R.signer = IsSigner O p) (h4 : R.seeded = fun x s => key x.seed = s) : Keys O p d R := by
  cases R
  cases h1; cases h2; cases h3; cases h4
  exact {
    start := Keygen.keys_start hX hρ hp d hd _ rfl
    unlisted := Keygen.keys_unlisted hX hρ hp d hd
    reply := Keygen.keys_reply hX _ rfl
    check := group_spec hX hρ hp d hd
    shows := fun x g h => ⟨(spec_ok _).2 ((congrArg bytes (deref_val _)).trans h.pk), (spec_ok _).2 h.gid, (spec_ok _).2 h.pid⟩
    recover := signer_recover hX hρ hp d hd
    acknowledge := fun x g a s fresh h hs => by
      unfold confirm.Signer.acknowledge
      simp only [lift, bind_tc_ok]
      have := sign_as hX "ack" x.seed _ x.g.gid.to_slice fresh (by decide : bytes (Array.to_slice (Array.make 3#usize [97#u8, 99#u8, 107#u8])).val = _)
        (by decide)
      rwa [to_slice_val, ← dig_bytes, h.1.gid, show key x.seed = s from hs] at this
    joins := confirm_spec hX hρ hp d hd
    confirmed := confirmed_spec hX hρ hp d hd
    repairs := repairs hX hρ hp d hd
    others := ⟨others hX hρ hp d hd, fun x g s v salts h => open_begin h.row s v salts⟩
    stuck := Sess.stuck_spec
    sizes := fun x g h => (spec_ok _).2 ⟨h.row.t, h.row.n, h.row.attempts, by rw [h.row.form]; exact (spec_ok _).2 rfl,
      (spec_ok _).2 h.row.attempts⟩
    holds := fun x g a h => ⟨(spec_ok _).2 h.1, (spec_ok _).2 h.2.i⟩
    keeps := fun _ _ h => h }
end Rime.Mldsa87.StampedTie
