import Refine.StatelessKeygen.Proof.Identity
import Refine.Stateless.Proof.Bodies
import Refine.Mldsa.Main
import Refine.Mldsa.Witness
/-! # The crate's own outside calls meet the laws -/
noncomputable section
namespace Refine.StatelessKeygen
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust Classical
open Refine.Stateless (ascii)
open Refine.Mldsa nunatak_stateless_identity

theorem context_bytes : bytes ext.CONTEXT.val = ascii "nunatak-stateless/keygen" := by unfold ext.CONTEXT; rfl
theorem sizes : (par .MlDsa65).skLen = 4032 ∧ (par .MlDsa65).sigLen = 3309 := by
  obtain ⟨-, h, -⟩ := Fips204.Main.lengths
  simp only [Prod.mk.injEq] at h
  simp only [par]; omega
theorem identity_verify_body (k : Kem) (pk : Slice U8) (d : Std.Array U8 64#usize) (s : Slice U8) :
    ext.verify pk d s ⦃ r => r = (realCalls k).verify (bytes pk.val) (bytes d.val) (bytes s.val) ⦄ := by
  have n : ext.ID_SIG_LEN.val = 3309 := by unfold ext.ID_SIG_LEN; rfl
  unfold ext.verify
  dsimp only
  split
  · rename_i c
    have l : s.val.length = 3309 := by scalar_tac
    simp only [lift, bind_tc_ok]
    refine spec_mono (verify_spec _ _ _ _ _) fun r h => ?_
    rw [context_bytes, to_slice_val] at h
    simp only [realCalls, Verifies, bytes_length, l, true_and]
    exact Bool.eq_iff_iff.2 (h.trans decide_eq_true_iff.symm)
  · rename_i c
    have l : s.val.length ≠ 3309 := by scalar_tac
    exact (spec_ok _).2 (by simp [realCalls, Verifies, l])

theorem secret_hash_body (k : Kem) (sk : Slice U8) :
    ext.secret_hash sk ⦃ r => r.map (bytes ·.val) = (realCalls k).secretName (bytes sk.val) ⦄ := by
  unfold ext.secret_hash ext.public_of ext.identity_hash
  simp only [bind_assoc_eq]
  step with Identity.expand_spec sk as ⟨o, h1, h2⟩
  simp only [realCalls, publicOf, ← h1]
  rcases o with _ | ⟨pk, x⟩
  · simp only [bind_tc_ok]
    exact (spec_ok _).2 rfl
  · simp only [bind_assoc_eq, bind_tc_ok]
    step
    step as ⟨a, ea⟩
    simp [ea]
theorem same_body (a b : Slice U8) : code.same a b ⦃ r => r = true ↔ bytes a.val = bytes b.val ⦄ :=
  Refine.Stateless.code_same_spec a b
/-- The signature under the key that a secret gives. -/
def once (sk d : Bytes) : Option Bytes := (keysOf sk).bind fun x =>
  (Fips204.sign Fips204.ml65 Fips204.real used x.2 d (ascii "nunatak-stateless/keygen") (zeros 32)).join
theorem sign_once_body (sk : Slice U8) (d : Std.Array U8 64#usize) :
    ext.sign_once sk d ⦃ r => bytes r.val = (once (bytes sk.val) (bytes d.val)).getD [] ⦄ := by
  unfold ext.sign_once
  step with Identity.expand_spec sk as ⟨o, g1, g2⟩
  simp only [once, ← g1]
  rcases o with _ | ⟨pk, x⟩
  · exact (spec_ok _).2 rfl
  have ls : x.deref.val.length = 4032 := by rw [deref_val]; exact g2 _ rfl
  step as ⟨v, hv, lv⟩
  simp only [alloc.vec.Vec.deref_mut, lift, bind_tc_ok]
  obtain ⟨⟨b, s⟩, e, h1, -, h3⟩ := spec_imp_exists
    (sign_spec .MlDsa65 x.deref ext.CONTEXT d.to_slice (.repeat 32#usize 0#u8) v.slice)
  have z : bytes (Std.Array.repeat 32#usize 0#u8).val = zeros 32 := rfl
  have lv' : v.slice.val.length = 3309 := by
    have : ext.ID_SIG_LEN.val = 3309 := by unfold ext.ID_SIG_LEN; rfl
    exact lv.trans this
  simp only [context_bytes, z, to_slice_val, sizes.1, sizes.2, lv', ls, true_and] at h1 h3
  show (mldsa.sign.sign _ x.deref _ _ _ v.slice >>= _) ⦃ _ ⦄
  rw [e, bind_tc_ok]
  simp only [Std.uncurry_apply_pair]
  rw [deref_val] at h1 h3
  step
  simp only [Option.map_some, Option.bind_some]
  cases b
  · have n := Option.not_isSome_iff_eq_none.1 fun g => Bool.false_ne_true (h1.2 g)
    simp only [Bool.false_eq_true, if_false]
    step
    rw [show Fips204.ml65 = par .MlDsa65 from rfl, n]; rfl
  · rw [show Fips204.ml65 = par .MlDsa65 from rfl, h3 rfl]
    exact (spec_ok _).2 rfl
theorem identity_sign_body (k : Kem) (sk pk : Slice U8) (d : Std.Array U8 64#usize) : ext.sign sk pk d ⦃ r =>
    r.map (bytes ·.val) = (realCalls k).sign (bytes sk.val) (bytes pk.val) (bytes d.val) ∧ ∀ s ∈ r, s.val.length = 3309 ⦄ := by
  have e : (realCalls k).sign (bytes sk.val) (bytes pk.val) (bytes d.val) =
      (once (bytes sk.val) (bytes d.val)).filter (Verifies (bytes pk.val) (bytes d.val) ·) := by
    simp only [realCalls, once]; cases keysOf (bytes sk.val) <;> rfl
  rw [e]
  unfold ext.sign
  step with sign_once_body sk d as ⟨v, ev⟩
  step as ⟨s, es⟩
  subst es
  step with sign_once_body s d as ⟨w, ew⟩
  step with same_body v.deref w.deref as ⟨c, ec⟩
  obtain rfl : c = true := ec.2 (by rw [deref_val, deref_val, ev, ew])
  step
  simp only [if_true]
  step with identity_verify_body k pk d v.deref as ⟨c, ec⟩
  step as ⟨c', ec'⟩
  subst ec'
  simp only [realCalls, deref_val, ev] at ec
  cases c'
  · simp only [Bool.false_eq_true, if_false]
    step
    refine ⟨?_, nofun⟩
    cases g : once (bytes s.val) (bytes d.val) with
    | none => rfl
    | some y => rw [g, Option.getD_some] at ec; rw [Option.filter_some, ← ec]; rfl
  · have t := of_decide_eq_true ec.symm
    refine (spec_ok _).2 ⟨?_, fun _ h => by cases h; rw [← bytes_length, ev]; exact t.1⟩
    cases g : once (bytes s.val) (bytes d.val) with
    | none => rw [g] at t; cases t.1
    | some y => rw [g, Option.getD_some] at ec ev; rw [Option.filter_some, ← ec, Option.map_some, ev]; rfl

open Refine.Stateless.Body in
theorem joins : Joins := fun _ h X k K => @Laws.mk (made X) (realCalls k) ((spec_ok _).2 rules_val)
  (fun v p x hp hx => spec_mono (view_at_body v p x hp hx) fun _ e => e.trans (Nunatak.read_ofFn _ 64))
  (fun p x hp hx => spec_mono (view_at_body _ p x hp hx) fun _ e => e.trans (rules_val ▸ Nunatak.read_ofFn _ 64))
  prf_body derive_body mac_body coin_stream_body
  (fun k d v w => lasting_body X.toExt k d v w _ rfl (h.lasting _ _ _ _))
  (fun s _ _ v hs hv => Nunatak.hash_uniform_spec s hs v hv) ⟨fun k x _ => h.rand k x, fun x _ => h.coin x⟩
  K.key K.valid K.encaps K.decaps (fun pk _ => tr_spec pk) (secret_hash_body k) (identity_sign_body k) (identity_verify_body k)

end Refine.StatelessKeygen
