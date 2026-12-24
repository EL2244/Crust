import Refine.Rime.Proof.Confirm
import Refine.Rime.Proof.Keygen
import Refine.Rime.Proof.Unfit
import Refine.Rime.Proof.Session
import Refine.Rime.Proof.Coordinator
/-! # All calls -/
noncomputable section
namespace Rime.Tie
variable [Form]
set_option linter.unusedSectionVars false
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Rust rime Rime.Encoding Sess
open Common hiding fixed
variable [X : rime.Ext] {φ : Fns} {ρ : Row} {κ : Caps ρ.n} {O : Oracles φ κ}

/-- Recovery data that hold d stop at its reading, if d describes no group. -/
theorem stops_check (d b : Slice U8) (hd : d.val.length < 2 ^ 31) (h : ∀ x : Slice U8, x.val = d.val → describe.Description.read x ⦃ r => r = .Err .Malformed ⦄)
    (hb : Rust.le 4 d.val.length ++ bytes d.val <+: bytes b.val) : group.check b ⦃ r => r = .Err .Malformed ⦄ := by
  obtain ⟨c, hc⟩ := hb
  have lb : b.length = 4 + d.val.length + c.length := by have := congrArg List.length hc; simp at this ⊢; omega
  unfold group.check
  refine spec_bind (reader_new_spec _) fun r ⟨h0, h1⟩ => spec_bind (reader_array_spec _ r b (by omega)) ?_
  rintro ⟨res, r2⟩ ⟨k1, k2⟩
  rw [h0, if_pos (by show 4 ≤ b.length - 0; omega)] at k2
  obtain ⟨⟨a, rfl, ha⟩, k2⟩ := k2
  have k2 : r2.at.val = 4 := k2
  have ea : (UScalar.cast .Usize (core.num.U32.from_le_bytes a)).val = d.val.length := by
    have : (core.num.U32.from_le_bytes a).val = d.val.length := by
      rw [u32_from_le, ha, bytes_take, List.drop_zero, ← hc, List.append_assoc]
      erw [List.take_left' (le_length ..)]
      rw [number_le]
      exact Nat.mod_eq_of_lt (show _ < 256 ^ 4 by omega)
    rw [← this]; scalar_tac
  refine try_ok _ _ ?_
  simp only [lift, bind_tc_ok]
  refine spec_bind (reader_take_spec r2 b _ (by omega)) ?_
  rintro ⟨res, r4⟩ ⟨m1, m2⟩
  rw [k2, ea, if_pos (by omega)] at m2
  obtain ⟨⟨v, rfl, hv⟩, -⟩ := m2
  refine try_ok _ _ (spec_bind (h _ (Rust.bytes_injective ?_)) fun r e => ?_)
  · rw [deref_val, hv, bytes_take, bytes_drop, ← hc, List.append_assoc, List.drop_left' (le_length ..), ← Rust.bytes_length, List.take_left]
  · subst e
    refine try_err _ _ ?_
    simp only [Sess.residual, spec_ok]
theorem refused (hX : Computes φ O) : Refused := fun d hd hx hn => by
  have rd (x : Slice U8) (e : x.val = d.val) : describe.Description.read x ⦃ r => r = .Err .Malformed ⦄ := by
    by_cases u : ∀ x ∈ (bytes d.val)[1]?, ∀ t ∈ (bytes d.val)[2]?, ∀ n ∈ (bytes d.val)[3]?,
      Unfit x.val t.val n.val (Rust.number (((bytes d.val).drop 5).take 2))
    · exact read_unfit x (e ▸ u)
    refine read_refused hX x (by simpa [e] using hd) (e ▸ fun a ha b hb c hc => ?_) (e ▸ hn)
    obtain h | h | h := hx a ha b hb c hc
    exacts [.inl h, .inr h, absurd (fun _ ha' _ hb' _ hc' => by
      cases ha.symm.trans ha'; cases hb.symm.trans hb'; cases hc.symm.trans hc'; exact h) u]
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
  obtain ⟨h1, h2⟩ := Keygen.refused_start d (rd d rfl)
  refine ⟨h1, fun s fresh b => ⟨h2 s fresh, ?_, ?_, fun v => ?_, ?_, fun gid j v c => ?_⟩⟩
  · unfold group.group
    exact spec_bind (chk b) fun r e => stops_on e _ Sess.residual
  rotate_left
  · unfold confirm.confirm
    exact spec_bind (chk b) fun r e => stops_on e _ Sess.residual
  · exact cnf b
  · unfold repair.repair_key repair.Signer.take_parcels repair.Signer.recover_repaired
    exact ⟨spec_bind (cnf b) fun r e => stops_on e _ Sess.residual, spec_bind (chk b) fun r e => stops_on e _ Sess.residual,
      spec_bind (chk b) fun r e => stops_on e _ Sess.residual⟩
  · unfold session.Signer.recover share.recover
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
omit X in
theorem IsRow.apart {row : params.Row} (h : IsRow row ρ) : Sess.Apart row :=
  ⟨⟨_, h.form, by unfold formName; split <;> simp⟩, h.shaped, h.level, h.bases, by have := masked_bounds ρ h.mem; have := h.n; omega⟩
theorem others (hX : Computes φ O) (hρ : ρ ∈ served) {p : Description (G φ κ)} (hp : Names p) (d : Slice U8)
    (hd : bytes d.val = paramsBytes (wire φ κ) p) (s b) : group.group d b ⦃ r => halves.ClearGroup.new d b ⦃ After r ⦄ ⦄ ∧
      session.Signer.recover s d b ⦃ r => clear.ClearSigner.recover s d b ⦃ After r ⦄ ∧ shaped.ShapedSigner.recover s d b ⦃ After r ⦄ ⦄ := by
  refine Sess.others_of s d b (spec_mono (group_spec hX hρ hp d hd b) ?_) (spec_mono (signer_recover hX hρ hp d hd s b) ?_)
  · rintro _ h x rfl
    obtain ⟨y, a⟩ := h.ok
    revert a; cases run O () (Rime.check p y) with
    | none => rintro ⟨_, e, -⟩; cases e
    | some g => rintro ⟨_, e, k⟩; cases e; exact k.row.apart
  · rintro _ h x rfl
    obtain ⟨y, a, k⟩ := h.ok
    obtain ⟨i, hi⟩ := Classical.not_forall_not.1 fun n => by obtain ⟨_, e, -⟩ := a n; cases e
    have k := k i hi
    revert k; cases run O () (Rime.recover p (key s) i y) with
    | none => rintro ⟨_, e, -⟩; cases e
    | some g => rintro ⟨_, e, k, -⟩; cases e; exact k.1.row.apart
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
      revert a; cases run O () (Rime.check p y) with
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

omit X in
/-- The relations of the proofs. -/
def links (O : Oracles φ κ) (p : Description (G φ κ)) : Links φ κ where
  run := Keygen.IsRun O p
  group := IsGroup O p
  signer := IsSigner O p
  seeded x s := key x.seed = s
  offer := IsOffer
  committed := IsCommitted
  pending := IsPending
  revealed := IsRevealed
  flagged := IsFlagged O
  relay x t := Keygen.IsBoard O p x.run t
  desk := IsDesk O

omit X in
theorem records {p} [X : rime.Ext] (hX : Computes φ O) (hρ : ρ ∈ served) (hp : Names p) (d : Slice U8) (hd : bytes d.val = paramsBytes (wire φ κ) p) :
    Records O p d (links O p) where
  unlisted := Keygen.keys_unlisted hX hρ hp d hd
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
  others := ⟨others hX hρ hp d hd, fun x g s v salts h => Sess.batch_refuses h.row.apart s v salts⟩
  stuck := Sess.stuck_spec
  sizes := fun x g h => (spec_ok _).2 ⟨h.row.t, h.row.n, h.row.attempts, by rw [h.row.form]; exact (spec_ok _).2 rfl,
    (spec_ok _).2 h.row.attempts⟩
  holds := fun x g a h => ⟨(spec_ok _).2 h.1, (spec_ok _).2 h.2.i⟩
  keeps := fun _ _ h => h
theorem refines_calls [Free] : Refines := by
  intro X φ ρ hρ κ O hX
  refine ⟨identity_key_spec hX, acknowledges hX, refused hX, fun p d hp hd => ⟨description_id_spec hX hρ hp d hd,
    fun t k label keys a e b c => ⟨Free.out ▸ describe_spec hρ hp t k label keys a e b c, fun md nf => by
      have := describe_spec hρ hp t 0#u16 label keys a (by simp [nf]) b c
      rw [decide_eq_false md, Free.out] at this
      exact spec_mono this fun x hx => Rust.bytes_injective (by rw [hx, hd]; simp only [wire, attempts, if_neg nf])⟩, links O p, ?_, Keygen.relays hX hρ hp d hd _ rfl,
    fun x g a st h => signs hX _ rfl rfl rfl rfl rfl (IsSigner.ready h) st, fun y g h => coordinates hX _ rfl (IsGroup.serves h)⟩⟩
  exact ⟨records hX hρ hp d hd, Keygen.keys_start hX hρ hp d hd _ rfl, Keygen.keys_reply hX _ rfl⟩
end Rime.Tie
