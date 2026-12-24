import Refine.RimeSeeded.Proof.Repair
import Refine.RimeSeeded.Proof.Unfit
import Refine.RimeSeeded.Proof.Keygen
import Refine.RimeSeeded.Proof.DescribeWith
import Refine.RimeSeeded.Proof.Session
import Refine.RimeSeeded.Proof.Coordinator
import Refine.Rime.Proof.Top
/-! # All calls -/
noncomputable section
namespace Rime.Tie.Seeded
attribute [local instance] flagsForm
set_option linter.unusedSectionVars false
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Rust rime Sess
open Rime.Encoding hiding entryBytes publicBytes
open Common hiding fixed
variable [X : rime.Ext] {φ : Fns} {ρ : Estimates.Row} {κ : Tie.Caps ρ.n} {O : Oracles (ρ := ρ.toRow) φ κ}

theorem refused (hX : Computes φ O) : Refused := fun d hd hx hn => by
  have rd (x : Slice U8) (e : x.val = d.val) : describe.Description.read x ⦃ r => r = .Err .Malformed ⦄ :=
    by
    by_cases u : ∀ x ∈ (bytes d.val)[1]?, ∀ t ∈ (bytes d.val)[2]?, ∀ n ∈ (bytes d.val)[3]?, Unfit x.val t.val n.val
    · exact read_unfit x (e ▸ u)
    refine read_refused hX x (by simpa [e] using hd) (e ▸ fun a ha n hn => ?_) (e ▸ hn)
    have l : 2 < (bytes d.val).length := by have := (List.getElem?_eq_some_iff.1 hn).1; omega
    obtain h | h | h := hx a ha _ (List.getElem?_eq_getElem l) n hn
    exacts [.inl (congrArg Fin.val h), .inr ⟨congrArg Fin.val h.1, h.2⟩, absurd (fun _ ha' _ hb' _ hc' => by
      cases ha.symm.trans ha'; cases (List.getElem?_eq_getElem l).symm.trans hb'; cases hn.symm.trans hc'; exact h) u]
  have chk (b : Slice U8) : group.check_for d b ⦃ r =>
      r = .Err (if Rust.le 4 d.val.length ++ bytes d.val <+: bytes b.val then .Malformed else .Refused) ⦄ := by
    unfold group.check_for
    refine spec_bind (holds_spec d b hd) fun r e => ?_
    subst e
    split
    · exact try_ok _ _ (stops_check d b hd rd ‹_›)
    · exact try_err _ _ (by simp only [Sess.residual]; exact (spec_ok _).2 rfl)
  have on {α β : Type} {x : Result (Res β)} {w} (h : x ⦃ r => r = .Err w ⦄)
      (f : core.ops.control_flow.ControlFlow (core.result.Result core.convert.Infallible Abort) β → Result (Res α))
      (hf : ∀ e, f (.Break (.Err e)) = ok (.Err e)) :
      (x >>= fun r => core.result.Result.Insts.CoreOpsTry.branch r >>= f) ⦃ r => r = .Err w ⦄ :=
    spec_bind h fun r e => e ▸ try_err _ _ (by rw [hf]; exact (spec_ok _).2 rfl)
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
    refine try_ok _ _ (spec_bind (chk _) fun r e => stops_on ?_ _ Sess.residual)
    subst e; split
    exacts [.inl ⟨_, rfl, rfl⟩, .inr ⟨_, rfl, rfl⟩]
  obtain ⟨h1, h2⟩ := Tie.Keygen.refused_start d (rd d rfl)
  refine ⟨spec_mono h1 fun _ e => by rwa [By, if_neg id], fun s fresh => spec_mono (h2 s fresh) fun _ e => by rwa [By, if_neg id], fun b => ⟨?_, ?_⟩⟩
  · refine spec_mono (P₀ := fun r => r = .Err _) (by unfold group.group; exact on (chk b) _ Sess.residual) ?_
    rintro _ rfl
    have grp : group.group d b ⦃ r => r = .Err (if Rust.le 4 d.val.length ++ bytes d.val <+: bytes b.val then .Malformed else .Refused) ⦄ := by
      unfold group.group; exact on (chk b) _ Sess.residual
    have rc (s) : session.Signer.recover s d b ⦃ r =>
        r = .Err (if Rust.le 4 d.val.length ++ bytes d.val <+: bytes b.val then .Malformed else .Refused) ⦄ := by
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
        exact (spec_ok _).2 rfl
      · refine try_err _ _ ?_
        simp only [Sess.residual]
        exact (spec_ok _).2 rfl
    refine ⟨⟨_, rfl, ?_⟩, fun v => by unfold confirm.confirm; exact on (chk b) _ Sess.residual,
      by unfold halves.ClearGroup.new; exact on grp _ Sess.residual, fun s gid j v c => ⟨rc s,
      by unfold clear.ClearSigner.recover; exact on (rc s) _ Sess.residual, by unfold shaped.ShapedSigner.recover; exact on (rc s) _ Sess.residual,
      ?_, ?_⟩⟩
    · split <;> first | rfl | simp [*, why]
    · unfold repair.Signer.take_parcels; exact on (chk b) _ Sess.residual
    · unfold repair.Signer.recover_repaired; exact on (chk b) _ Sess.residual
  · obtain ⟨r, er, hr⟩ := spec_imp_exists (cnf b)
    rw [er]
    refine (spec_ok _).2 ⟨hr, fun s j => ?_⟩
    obtain ⟨w, rfl, -⟩ | ⟨w, rfl, -⟩ := hr <;> unfold repair.repair_key <;> exact on (er ▸ (spec_ok _).2 rfl) _ Sess.residual
omit X in
theorem IsRow.apart {row : params.Row} (h : IsRow row ρ) : Sess.Apart row :=
  ⟨⟨_, h.form, nofun⟩, h.shaped, h.level, h.bases, by have := line_bounds ρ h.mem; have := h.n; omega⟩
theorem others (hX : Computes φ O) (hρ : ρ ∈ Estimates.rows) {p : Description (G φ κ)} (hp : Names p) (d : Slice U8)
    (hd : bytes d.val = paramsBytes (wire φ κ) p) (s b) : group.group d b ⦃ r => halves.ClearGroup.new d b ⦃ After r ⦄ ⦄ ∧
      session.Signer.recover s d b ⦃ r => clear.ClearSigner.recover s d b ⦃ After r ⦄ ∧ shaped.ShapedSigner.recover s d b ⦃ After r ⦄ ⦄ := by
  refine Sess.others_of s d b (spec_mono (group_spec hX hρ hp d hd b) ?_) (spec_mono (signer_recover hX hρ hp d hd s b) ?_)
  · rintro _ h x rfl
    obtain ⟨y, a⟩ := h.ok
    revert a; cases run O () (Seeded.check p y) with
    | none => rintro ⟨_, e, -⟩; cases e
    | some g => rintro ⟨_, e, k⟩; cases e; exact k.row.apart
  · rintro _ h x rfl
    obtain ⟨y, a, k⟩ := h.ok
    obtain ⟨i, hi⟩ := Classical.not_forall_not.1 fun n => by obtain ⟨_, e, -⟩ := a n; cases e
    have k := k i hi
    revert k; cases run O () (Seeded.recover p (key s) i y) with
    | none => rintro ⟨_, e, -⟩; cases e
    | some g => rintro ⟨_, e, k, -⟩; cases e; exact k.1.row.apart
omit X in
/-- The relations of the proofs on keys. -/
def links (O : Oracles (ρ := ρ.toRow) φ κ) (p : Description (G φ κ)) : KeyLinks φ κ :=
  ⟨Keygen.IsRun O p, IsGroup O p, IsSigner O p, fun x s => key x.seed = s ∧ Intact O x, fun x t => Keygen.IsBoard O p x.run t⟩
theorem key_calls (hX : Computes φ O) (hρ : ρ ∈ Estimates.rows) {p : Description (G φ κ)} (hp : Names p) (d : Slice U8)
    (hd : bytes d.val = paramsBytes (wire φ κ) p) : Keys O p d (links O p) where
  start := Keygen.keys_start hX hρ hp d hd _ rfl
  unlisted := Keygen.keys_unlisted hX hρ hp d hd
  reply := Keygen.keys_reply hX _ rfl
  signed := Keygen.keys_signed _ rfl
  check := group_spec hX hρ hp d hd
  shows := fun x g h => ⟨(spec_ok _).2 ((congrArg bytes (deref_val _)).trans h.pk), (spec_ok _).2 h.gid, (spec_ok _).2 h.pid⟩
  recover := signer_recover hX hρ hp d hd
  acknowledge := fun x g a s fresh h hs => by
    unfold confirm.Signer.acknowledge
    simp only [lift, bind_tc_ok]
    have := sign_as hX "ack" x.seed _ x.g.gid.to_slice fresh (by decide : bytes (Array.to_slice (Array.make 3#usize [97#u8, 99#u8, 107#u8])).val = _)
      (by decide)
    rwa [to_slice_val, ← dig_bytes, h.1.gid, show key x.seed = s from hs.1] at this
  joins := confirm_spec hX hρ hp d hd
  confirmed := confirmed_spec hX hρ hp d hd
  request := request_spec hX hρ hp d hd
  give := give_spec hX
  sealed := fun _ _ h => h
  guarded := guarded_spec hX
  faulty := faulty_spec hX
  take := take_spec hX hρ hp d hd
  reload := reload_spec hX hρ hp d hd
  others := ⟨others hX hρ hp d hd, fun x g s v salts h => Sess.batch_refuses h.row.apart s v salts⟩
  stuck := Sess.stuck_spec
  sizes := fun x g h => (spec_ok _).2 ⟨h.row.t, h.row.n, h.row.attempts, by rw [h.row.form]; exact (spec_ok _).2 rfl,
    (spec_ok _).2 h.row.attempts⟩
  holds := fun x g a h => ⟨(spec_ok _).2 h.1, (spec_ok _).2 h.2.i⟩
omit X in
theorem refines_calls : Refines := by
  intro X φ ρ hρ κ O hX
  obtain ⟨desk, hD⟩ := coordinates hX
  obtain ⟨R, hR, hS⟩ := signs hX desk
  refine ⟨identity_key_spec hX, fun s gid fresh c hl hc => ?_, refused hX, fun p d hp hd => ⟨description_id_spec hX hρ hp d hd,
    fun t label keys a b c => ⟨describe_seeded hρ hp d hd t label keys a b c, describe_seeded hρ hp d hd t label keys a b c⟩,
    links O p, R, key_calls hX hρ hp d hd, Keygen.relays hX hρ hp d hd _ rfl, hS p, hD R hR p⟩⟩
  have := sign_as hX "ack" s c gid fresh hc (by decide)
  rwa [← bytes_fixed gid.val hl] at this
end Rime.Tie.Seeded
