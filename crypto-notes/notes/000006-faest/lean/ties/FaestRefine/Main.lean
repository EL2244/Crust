import FaestRefine.Proof.Verify
import FaestRefine.Proof.Sign
import FaestRefine.Proof.Sets
import FaestRefine.Proof.Correct
namespace FaestRefine
open Aeneas Aeneas.Std Aeneas.Std.WP Faest TfCore faest

theorem verifies : Verifies := by
  intro s skWithX sch key msg sig h
  obtain ⟨E, hp, hC⟩ := exists_env h skWithX
  obtain ⟨k, e, rfl, hk⟩ := spec_imp_exists (key_from_bytes_spec E sch hp.symm key)
  obtain ⟨b, e', rfl⟩ := spec_imp_exists (verify_spec E hk msg sig)
  have := gives_verifier E (parseKey _ (TfCore.bits key.val)) (TfCore.bits msg.val) (TfCore.bits sig.val) k.scheme.variant
  exact ⟨k, _, e, e', (congrArg (fun C : Faest.Ctx => Gives (verifier C k.scheme.variant (parseKey _ _) _ _) _) hC).mp this⟩

theorem enc_block {N : Usize} {n : Nat} (a : Std.Array U8 N) (h : 8 * N.val = n) : Enc a.val (block n a) :=
  (Faest.toBits_ofBits (by simp [h])).symm
theorem keyOf_pkOf (E : Env) {k : keys.PublicKey} (h : E.p = k.scheme.params) : KeyOf E k (pkOf _ k) := by
  refine ⟨h.symm, ?_, ?_⟩ <;> unfold pkOf <;> dsimp only <;> exact enc_block _ rfl

/-- A statement about the model of a set follows from the statement about each `Env`. -/
theorem of_env {s p} (h : Set s p) {Q : Ctx → Prop}
    (H : ∀ E : Env, E.p = p → E.skWithX = false → (∃ top, E.C.CSComplete top) → Q E.C) : Q (model s) := by
  obtain ⟨E, hp, hC⟩ := exists_env h false
  exact (congrArg Q hC).mp (H E hp (congrArg Ctx.skWithX hC)
    ((congrArg (fun C : Ctx => ∃ top, C.CSComplete top) hC).mpr ⟨_, (faest_CSOK ..).toComplete⟩))

theorem generates : Generates := fun s sch k x h => of_env h (Q := fun C => ∃ o, keys.SecretKey.new sch k x = .ok o ∧
    match o with
    | none => (block 128 k).getLsbD 0 ∧ (block 128 k).getLsbD 1
    | some sk => sk.k = k ∧ sk.public.scheme = sch ∧ sk.public.x = x ∧ C.validKey (pkOf _ sk.public) (block _ k) ∧
      sk.secret = .ok k ∧ sk.public_key = .ok sk.public ∧ ∃ b, sk.public.to_bytes = .ok b ∧ b.val = x.val ++ sk.public.y.val)
    fun E hp _ _ => by
  obtain ⟨o, e, ho⟩ := spec_imp_exists (key_new_spec E sch hp.symm k x _ _ (enc_block k rfl) (enc_block x rfl))
  refine ⟨o, e, ?_⟩
  obtain _ | sk := o
  · simpa using ho
  obtain ⟨h1, h2, h3, h4⟩ := ho
  have hx : sk.public.x = x := Std.Array.ext _ _ (bits_injective (h4.x.trans (enc_block x rfl).symm))
  obtain ⟨b, eb, hb⟩ := spec_imp_exists (key_to_bytes_spec E h4)
  refine ⟨h2, h3, hx, ?_, h2 ▸ rfl, rfl, b, eb, bits_injective (by rw [hb, bits_append, ← h4.x, ← h4.y, hx])⟩
  have hy : block 128 sk.public.y = _ := (congrArg (ofBits 128) h4.y).trans (Faest.ofBits_toBits _)
  simp only [Ctx.validKey, pkOf, h1, hx, hy, Bool.not_false, Bool.true_and, beq_self_eq_true]

theorem signs : Signs := fun s sk msg rho h => of_env h (Q := fun C => C.validKey (pkOf _ sk.public) (block _ sk.k) → ∃ σ,
    Gives (signer C sk.public.scheme.variant (block _ sk.k) (pkOf _ sk.public) (bits msg.val) (block _ rho)) σ ∧
    Returns (scheme.SecretKey.sign_with sk msg rho) σ) fun E hp hx ⟨_, hcs⟩ valid =>
  ⟨_, gives_signer E hx .., sign_spec E hcs (keyOf_pkOf E hp) (enc_block _ rfl) valid msg rho _ (enc_block _ rfl)⟩

theorem signsWithCoins : SignsWithCoins := fun s sk mu c h hv => of_env h
    (Q := fun C => C.validKey (pkOf _ sk.public) (block _ sk.k) → ∃ σ,
      Gives ((C.preSign (block _ sk.k) (pkOf _ sk.public) (c.root.val.setWidth _) (block _ c.iv_pre)).bind
        (C.finish · (block _ mu))) σ ∧ Returns (scheme.SecretKey.sign_with_coins sk mu c) σ) fun E hp _ ⟨_, hcs⟩ valid => by
  have := sign_coins_spec E hcs (keyOf_pkOf E hp) (enc_block _ rfl) valid mu _ (enc_block _ rfl) c _ (enc_block _ rfl)
  rw [hv, ← BitVec.setWidth_eq c.root.val] at this
  exact ⟨_, gives_finish E .., this⟩

theorem signaturesVerify : SignaturesVerify := by
  intro s sch k x sk msg rho b h e1 e2
  obtain ⟨_, e, ho⟩ := generates s sch k x h
  obtain rfl : some sk = _ := by simpa using e1.symm.trans e
  obtain ⟨rfl, rfl, -, valid, -⟩ := ho
  obtain ⟨σ, hσ, hr⟩ := signs s sk msg rho h valid
  obtain _ | σ := σ
  · simpa using e2.symm.trans hr
  obtain ⟨_, e3, hb⟩ := hr
  obtain rfl : b = _ := by simpa using e2.symm.trans e3
  have good := gives_correct s _ valid hσ
  rw [← hb, ← Lift.deref_val] at good
  revert good
  refine of_env h (Q := fun C => Gives (verifier C sk.public.scheme.variant (pkOf _ sk.public) (bits msg.val) (bits b.deref.val)) true →
    verify.PublicKey.verify sk.public msg b.deref = .ok true) fun E hp _ _ good => ?_
  obtain ⟨_, e', rfl⟩ := spec_imp_exists (verify_spec E (keyOf_pkOf E hp) msg b.deref)
  rw [e', (gives_verifier E ..).unique good]

end FaestRefine
