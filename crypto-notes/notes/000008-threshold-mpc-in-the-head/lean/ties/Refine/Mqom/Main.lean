import Refine.Mqom.Proof.Finish
import Refine.Mqom.Proof.Verify
import Refine.Mqom.Proof.Wire
import Refine.Mqom.Proof.Reads
import Refine.Mqom.Proof.Records
import Refine.Mqom.Proof.Allot
import Refine.Mqom.Proof.Signer
import Refine.Mqom.Proof.CoordinatorBytes
import Refine.Mqom.Proof.Macs
import Refine.Mqom.Proof.Planes
/-! # The statements of `Spec`, proved -/
namespace Refine.Mqom
open Faest hiding Params PK
open Aeneas Aeneas.Std Aeneas.Std.WP Result Selection Selection.Mqom Selection.Eval TfCore mqom

attribute [local irreducible] sampleChallenge recompute deriveChallenge preFrom

private theorem det_digest (P m) : Deterministic (digest P m) := det_bind (det_others (det_hash _ _)) fun _ => trivial
private theorem ev_digest (P D m) : ev (standard P D) (digest P m) = toBits (xof 3 m 256) := by
  rw [digest, ev_bind, ev_others]; exact congrArg toBits (ev_hash (P := P) (D := D) .hash3 m)

private theorem det_signWith {P} (pk : PK P) (w seed salt msg) : Deterministic (signWith pk w seed salt msg) :=
  det_bind (det_others (det_bind (det_tabulate fun _ => det_dm _ _) fun _ => det_preFrom _ _ _ _)) fun _ =>
    det_bind (det_digest _ _) fun _ => det_fin _ _

theorem generates : Generates := by
  intro P p D x seed h
  obtain ⟨sk, e, h1, h2, h3⟩ := spec_imp_exists (new_inner_spec (D := D) h x seed)
  exact ⟨sk, e, h1, h2, (gives_others (det_publicKey _ _)).2 h3⟩

theorem encodesKeys : EncodesKeys := by
  intro P k h
  obtain ⟨b, e, hb⟩ := spec_imp_exists (key_to_bytes_spec k)
  obtain ⟨k', e', h1, h2, h3⟩ := spec_imp_exists (key_from_bytes_spec k.params b)
  refine ⟨b, e, by rw [hb, pk_bits h, bits_append], e'.trans ?_⟩
  cases k; cases k'
  simp_all [Std.Array.eq_iff]

theorem digests : Digests := by
  intro P D msg
  obtain ⟨μ, e, h⟩ := spec_imp_exists (message_spec msg)
  exact ⟨μ, e, (gives_iff (det_digest _ _)).2 (by rw [ev_digest, ← h, toBits_dig])⟩

theorem verifies : Verifies := by
  intro P k D msg sig h
  obtain ⟨b, e, hb⟩ := spec_imp_exists (verify_spec (D := D) h msg sig)
  exact ⟨b, e, (gives_iff (det_bind (det_digest _ _) fun _ => det_check _ _ _)).2 (by rw [ev_bind, ev_digest, hb])⟩

theorem presigns : Presigns := by
  intro P sk D salt roots r h hr
  obtain ⟨s, e, hs⟩ := spec_imp_exists (presign_inner_spec (D := D) h salt hr)
  exact ⟨s, _, e, (gives_others (det_preFrom _ _ _ _)).2 rfl, hs⟩

theorem finishes : Finishes := by
  intro P D pk w salt roots p s μ hp hs
  obtain ⟨b, e, hb⟩ := spec_imp_exists (finish_inner_spec ((gives_others (det_preFrom _ _ _ _)).1 hp) hs μ)
  exact ⟨b, _, e, (gives_iff (det_fin _ _)).2 rfl, hb⟩

private theorem ev_signWith {P D} (pk : PK P) (w seed salt msg) : ev (standard P D) (signWith pk w seed salt msg) =
    ev (standard P D) ((scheme P).fin (ev (fns P D) (preFrom pk w salt
      (ev (fns P D) (tabulate P.tau fun e => dm (nodeKey P salt e P.ell) seed)))) (toBits (xof 3 msg 256))) := by
  rw [signWith, ev_bind, ev_bind, ev_others, ev_bind, ev_digest]

theorem signs : Signs := by
  intro P sk D seed salt msg h
  refine ⟨_, (gives_iff (det_signWith _ _ _ _ _)).2 rfl, ?_⟩
  obtain ⟨r, e1, hr⟩ := spec_imp_exists (roots_spec (D := D) h salt seed)
  obtain ⟨s, e2, hs⟩ := spec_imp_exists (presign_inner_spec (D := D) h salt (r := r.deref) (by rw [deref_val, hr]))
  obtain ⟨μ, e3, hμ⟩ := spec_imp_exists (message_spec msg)
  obtain ⟨b, e4, hb⟩ := spec_imp_exists (finish_inner_spec rfl hs μ)
  rw [← toBits_dig, hμ, ← ev_signWith] at hb
  generalize ev (standard P D) _ = σ at hb ⊢
  simp only [show sk.sign_with seed salt msg = sk.sign_with_inner seed salt msg from rfl, keys.SecretKey.sign_with_inner,
    e1, e2, e3, e4, bind_tc_ok]
  cases σ <;> cases b <;> simp_all [core.option.Option.expect]

theorem signaturesVerify : SignaturesVerify := by
  intro P p x seed sk coins salt msg b h e1 e2
  obtain ⟨_, e, rfl, hp, hk⟩ := generates P p (fun _ c => c) x seed h
  obtain rfl : sk = _ := by simpa using e1.symm.trans e
  subst hp
  obtain ⟨σ, hσ, hs⟩ := signs P sk (fun _ c => c) coins salt msg h
  obtain ⟨v, ev', hv⟩ := spec_imp_exists (verify_spec (D := fun _ c => c) h msg b.deref)
  rw [gives_iff (det_signWith _ _ _ _ _)] at hσ
  rw [gives_others (det_publicKey _ _)] at hk
  cases σ with
  | none => simpa using e2.symm.trans hs
  | some σ =>
    obtain ⟨_, e3, hb⟩ := hs
    obtain rfl : b = _ := by simpa using e2.symm.trans e3
    rw [ev_signWith] at hσ
    have := correct_preFrom (standard P fun _ c => c) (pk := pkOf P sk.public) (w := keyOf sk.x)
      ((yields_iff (det_publicKey _ _)).2 (by rw [← hk]; simp [publicKey])) salt
      (ev (fns P fun _ c => c) (tabulate P.tau fun e => dm (nodeKey P salt e P.ell) coins)) (toBits (xof 3 (bits msg.val) 256))
    rw [ev', hv, deref_val, hb, parse_bits, ← hσ]
    refine congrArg ok ((Bool.or_eq_true_iff.1 this).resolve_left fun hn => ?_)
    rw [ev_challenge, Option.isNone_iff_eq_none] at hn
    rw [ev_fin, encode_none hn] at hσ
    cases hσ

theorem storesPublic : StoresPublic := fun _ _ _ _ _ _ _ h hk hl ha hc hα =>
  spec_imp_exists (public_new_spec h hk rfl hl ha hc hα)

theorem encodesPublic : EncodesPublic := fun _ _ _ h => spec_imp_exists (public_bytes_spec h)

theorem readsPublic : ReadsPublic := readsPublic'

theorem readsPrefix : ReadsPrefix := readsPrefix'

theorem challenges : Challenges := by
  intro P p D s pub a hidden μ h hs ha
  obtain ⟨id, e1, h1⟩ := spec_imp_exists (signature_id_spec (D := D) hs ha μ)
  obtain ⟨c, e2, h2⟩ := spec_imp_exists (find_spec (D := D) h id)
  exact ⟨id, c, _, e1, e2, (gives_iff (det_challenge _ _ _)).2 (by rw [ev_challenge, ← h1]), h2⟩

theorem selects : Selects := fun _ _ _ _ _ _ _ h hc ht =>
  spec_imp_exists (select_spec h (by rw [deref_val, hc.2.2]) ht)

theorem encodes : Encodes := by
  intro P D pk w salt roots p s hidden id c ch μ y hp hs ha hch hc hy
  obtain ⟨b, e, σ, h1, h2⟩ := spec_imp_exists (encode_preFrom ((gives_others (det_preFrom _ _ _ _)).1 hp) hs ha
    ((gives_others (det_sample _)).1 hch) hc hy)
  exact ⟨b, σ, e, (gives_others (det_encode _ _ _ _)).2 h1, h2⟩

theorem storesRecord : StoresRecord := storesRecord'
theorem readsRecord : ReadsRecord := readsRecord'
theorem loadsRecord : LoadsRecord := loadsRecord'
theorem needsRecord : NeedsRecord := needsRecord'
theorem allots : Allots := allots'
theorem expands : Expands := expands'
theorem occurs : Occurs := occurs'

theorem consents : Consents := consents'
theorem releases : Releases := releases'

theorem deals : Deals := deals'
theorem tickets : Tickets := tickets'
theorem combines : Combines := combines'
theorem encodesPresignature : EncodesPresignature := encodesPresignature'
theorem readsPresignature : ReadsPresignature := readsPresignature'
theorem sharesKey : SharesKey := sharesKey'
theorem weighs : Weighs := weighs'

theorem factors : Factors := factors'
theorem macs : Macs := macs'
theorem grows : Grows := grows'
theorem lines : Lines := lines'
theorem multiplies : Multiplies := multiplies'
theorem batches : Batches := batches'
theorem commits : Commits := commits'

end Refine.Mqom
