import Refine.RimeOpen.Proof.KeyCalls
import Refine.RimeOpen.Proof.Keygen
import Refine.RimeOpen.Proof.DescribeWith
import Refine.Rime.Proof.Top
/-! # All claims on keys of the open form -/
noncomputable section
namespace Rime.Tie.OpenTie
attribute [local instance] plainForm
set_option linter.unusedSectionVars false
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Rust rime Rime.Encoding Sess
open Common hiding fixed
variable [X : rime.Ext] {φ : Fns} {ℓ : Line} {κ : Caps (rowOf ℓ).n} {O : Oracles φ κ}

theorem refused (hX : Computes φ O) : Refused := fun d hd hx hn => by
  have rd (x : Slice U8) (e : x.val = d.val) : describe.Description.read x ⦃ r => r = .Err .Malformed ⦄ :=
    read_refused hX x (by simpa [e] using hd) (e ▸ fun a ha _ _ => by have := hx a ha; unfold Unserved; simp; omega) (e ▸ hn)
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
  obtain ⟨h1, h2⟩ := Keygen.refused_start d (rd d rfl)
  refine ⟨spec_mono h1 fun _ e => by rwa [By, if_neg id], fun s fresh => spec_mono (h2 s fresh) fun _ e => by rwa [By, if_neg id], fun b => ⟨?_, ?_⟩⟩
  · refine spec_mono (P₀ := fun r => r = .Err _) (by unfold group.group; exact on (chk b) _ Sess.residual) ?_
    rintro _ rfl
    refine ⟨⟨_, rfl, ?_⟩, fun v => by unfold confirm.confirm; exact on (chk b) _ Sess.residual, fun s gid j v c => ⟨?_, ?_, ?_⟩⟩
    · split <;> first | rfl | simp [*, why]
    rotate_left
    · unfold repair.Signer.take_parcels; exact on (chk b) _ Sess.residual
    · unfold repair.Signer.recover_repaired; exact on (chk b) _ Sess.residual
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
  · obtain ⟨r, er, hr⟩ := spec_imp_exists (cnf b)
    rw [er]
    refine (spec_ok _).2 ⟨hr, fun s j => ?_⟩
    obtain ⟨w, rfl, -⟩ | ⟨w, rfl, -⟩ := hr <;> unfold repair.repair_key <;> exact on (er ▸ (spec_ok _).2 rfl) _ Sess.residual
/-- The relations of the proofs on keys. -/
abbrev links (O : Oracles φ κ) (p : Description (G φ κ)) : KeyLinks φ κ :=
  keyLinks O p (Keygen.IsRun O p) fun x t => Keygen.IsBoard O p x.run t
theorem keys_relays (hX : Computes φ O) (hℓ : ℓ ∈ lines) {p : Description (G φ κ)} (hp : Names p) (d : Slice U8)
    (hd : bytes d.val = paramsBytes (wire φ κ) p) : Keys O p d (links O p) ∧ Relays O p d (links O p) :=
  ⟨keys_of hX hℓ hp d hd (Keygen.keys_start hX hℓ hp d hd (links O p) rfl) (Keygen.keys_unlisted hX hℓ hp d hd)
    (Keygen.keys_reply hX (links O p) rfl) (Keygen.keys_unmade hX (links O p) rfl), Keygen.relays hX hℓ hp d hd _ rfl⟩
end Rime.Tie.OpenTie
