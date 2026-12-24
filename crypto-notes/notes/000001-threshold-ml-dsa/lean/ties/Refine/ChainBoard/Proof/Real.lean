import Refine.ChainBoard.Proof.Entries
import Refine.Seed.Witness.Bodies

/-! # The crates' own hashes and ML-DSA meet the premises -/

noncomputable section
namespace Refine.ChainBoard.Proof
open Spec Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Refine.Seed Refine.Seed.Witness Refine.Seed.Hash Refine.Mldsa
open Fips204.Keccak (spongeP)

namespace Real

@[step] theorem start_here (l x : Slice U8) (h : l.val ≠ []) (h2 : l.val.length < 2 ^ 61) :
    chain_prepared_hash.varve.hash.start l x ⦃ h => Took h 136 24 0x04 (cshakeHead [] (bytes l.val) ++ bytes x.val) ⦄ :=
  start_spec l x h h2
@[step] theorem bytes_here (N : Usize) (h : mldsa.keccak.Xof) {r n d M} (ht : Took h r n d M) :
    chain_prepared_hash.varve.hash.bytes N h ⦃ y => bytes y.val = first N.val (spongeP r n d M) ⦄ := bytes_spec N h ht

theorem head (b) : GivesBytes (chain_prepared_hash.hash.head b) (labelled "head" (bytes b.val)) := by
  unfold GivesBytes chain_prepared_hash.hash.head
  step*
  refine (‹bytes _ = first _ _›).trans (fc _ _ _ (by decide) ?_)
  subst_vars
  exact congrArg₂ (· ++ ·) (congrArg _ (by decide)) rfl

theorem bundle (b) : GivesBytes (chain_prepared_hash.hash.bundle b) (labelled "bundle" (bytes b.val)) := by
  unfold GivesBytes chain_prepared_hash.hash.bundle
  step*
  refine (‹bytes _ = first _ _›).trans (fc _ _ _ (by decide) ?_)
  subst_vars
  exact congrArg₂ (· ++ ·) (congrArg _ (by decide)) rfl

theorem signing (s) : GivesBytes (chain_prepared_hash.hash.signing s) (labelled "signing" (bytes s.val)) := by
  unfold GivesBytes chain_prepared_hash.hash.signing
  step*
  refine (‹bytes _ = first _ _›).trans (fc _ _ _ (by decide) ?_)
  subst_vars
  exact congrArg₂ (· ++ ·) (congrArg _ (by decide)) (by simp)

theorem secret (s) : GivesBytes (chain_prepared_hash.hash.secret s) (labelled "secret" (bytes s.val)) := by
  unfold GivesBytes chain_prepared_hash.hash.secret
  step*
  refine (‹bytes _ = first _ _›).trans (fc _ _ _ (by decide) ?_)
  subst_vars
  exact congrArg₂ (· ++ ·) (congrArg _ (by decide)) (by simp)

theorem calls_met (kem : varve_keys.Ext) : ∃ H, @CallsAre (ChainBoard.running kem).toVarveKeys H := by
  obtain ⟨-, -, ⟨-, e2, e3, -⟩, ⟨-, -, -, t4, t5, t6, t7⟩, ⟨-, -, -, -, -, b6⟩, -⟩ := Hash.claim
  have hs := signs_run kem
  let _ := Witness.running kem
  refine ⟨{ calls.toSession.toCalls, calls.toSession.toDigests with
    shown := fun t k => read (varve_keys.hash.shown (da t) (da k)) dig 0 },
    ⟨?_, ?_, fun k c m r h => ?_, fun k c m s h => ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  all_goals intros
  all_goals simp only [calls, sl_eq, da_eq, ka_eq, num_eq, if_true, *]
  · exact reads (e2 _) _ _
  · exact reads (e3 ..) _ _
  · exact reads (hs.sign _ _ _ _ ‹_›) _ _
  · exact reads (hs.verify _ _ _ _ ‹_›) id _
  · exact reads (t6 ..) _ _
  · exact reads (t5 ..) _ _
  · exact reads (t7 ..) _ _
  · exact reads (t4 _) _ _
  · exact reads (b6 ..) _ _

theorem own_met (kem : varve_keys.Ext) : ∃ O, @OwnAre (ChainBoard.running kem) O := by
  refine ⟨⟨fun b => read (chain_prepared_hash.hash.head (sl b)) dig 0,
    fun b => read (chain_prepared_hash.hash.bundle (sl b)) dig 0,
    fun s => read (chain_prepared_hash.hash.signing (ka s)) key 0,
    fun s => read (chain_prepared_hash.hash.secret (ka s)) Session.wide 0⟩, fun b => ?_, fun b => ?_, fun s => ?_, fun s => ?_⟩
  all_goals simp only [sl_eq, ka_eq]
  · exact reads (head b) _ _
  · exact reads (bundle b) _ _
  · exact reads (signing s) _ _
  · exact reads (secret s) _ _

theorem stock (kem : varve_keys.Ext) {H} (hH : @CallsAre (ChainBoard.running kem).toVarveKeys H) : Stock H := by
  intro k pk hk c m s
  obtain ⟨y, e, hy⟩ := spec_imp_exists (hH.1.2.2.2 k c m s ⟨pk, hk⟩)
  have := (Refine.Mldsa.refines.2.2.2.2.2.1 k pk hk).1 c m s
  rw [show mldsa.verify.PublicKey.verify k c m s = ok y from e, spec_ok] at this
  rw [← hy]; exact this

theorem got {α : Type} {x : Result α} {P : α → Prop} {a} (h : x ⦃ P ⦄) (e : x = ok a) : P a := (spec_ok a).1 (e ▸ h)

theorem passes [chain_prepared.Ext] {H} (hH : CallsAre H) (hs : SignReturns) : Passes := by
  intro _ seed sk pk k st id e coins e' hst h1 h2 h3 h4 h5
  obtain ⟨ok', v, ev, pass⟩ := got (hs.lasting seed) h1 _ rfl
  obtain rfl : v = k := (Option.some.inj (got (P := (· = some v)) (ev ▸ ret rfl) h2)).symm
  subst h3
  have made := got (sign_spec hH.1 e st id coins ok') h5
  obtain ⟨x, hx⟩ : ∃ x, (entry e).place = some x := by
    rcases hp : (entry e).place with _ | x
    · simp [hp] at made
    · exact ⟨x, rfl⟩
  obtain ⟨o, -, ho⟩ := spec_imp_exists (signed_spec e st)
  rw [hx] at ho
  obtain ⟨⟨j, m⟩, -, ho⟩ := Option.map_eq_some_iff.1 ho
  have em : nats (alloc.vec.Vec.deref m).val = message st (entry e) := by rw [deref_val]; exact (Prod.mk.inj ho).2
  obtain ⟨r, er, hr⟩ := spec_imp_exists (hH.1.2.2.1 id.signing chain_prepared.board.CONTEXT (alloc.vec.Vec.deref m) coins ok')
  rw [context_nats, em] at hr
  simp only [hx, Option.isSome_some, if_true, Option.map_some, ← hr] at made
  rcases r with _ | σ
  · cases made
  obtain ⟨len, ver⟩ := pass _ _ _ _ er
  have good := got (hH.1.2.2.2 v _ _ _ (got (hs.lastingKey _) h2 _ rfl).2) ver
  rw [context_nats, em] at good
  have made : entry e' = (entry e).under (nats σ.val) := Option.some.inj made
  have len : (nats σ.val).length = 3309 := by rw [nats_length]; exact len
  have key := h4 x hx
  obtain ⟨b, eb, hb⟩ := spec_imp_exists (authentic_spec hH hst e')
  refine ⟨eb.trans (congrArg ok (hb.2 ?_)), ?_⟩
  · show ∀ y ∈ (entry e').place, Log.signedBy _ _ _ _ _ _ = true
    have e1 : (entry e').place = some x := by rw [made, ← hx]; cases entry e <;> rfl
    have e2 : message st (entry e') = message st (entry e) := by rw [made]; cases entry e <;> rfl
    have e3 : (entry e').sig = nats σ.val := by rw [made]; cases entry e <;> rfl
    rw [e1, e2, e3]
    rintro _ ⟨⟩
    rw [Log.signedBy, key]
    exact good.symm
  · rw [made]
    revert hx
    cases entry e <;> first | exact fun _ => len | exact nofun

theorem apart : ((labels ++ ["head", "bundle", "signing", "secret"].map ChainBoard.label).map (cshakeHead [])).Nodup := by
  rewrite [show cshakeHead = fun N S => Fips204.Keccak.bytepad (Fips204.Keccak.encodeString N ++ Fips204.Keccak.encodeString S) 136 from rfl,
    Fips204.Keccak.bytepad_fun, Fips204.Keccak.encodeString_fun, Fips204.Keccak.leftEncode_fun]
  decide +kernel

end Real

theorem real : Real := by
  refine ⟨fun kem => ?_, Real.apart, Real.head, Real.bundle, Real.signing, Real.secret⟩
  obtain ⟨H, hH⟩ := Real.calls_met kem
  obtain ⟨-, ⟨-, -, -, d4, -⟩, -⟩ := Hash.claim
  refine ⟨⟨H, hH, Real.stock kem hH⟩, Real.own_met kem, @Real.passes (ChainBoard.running kem) H hH (signs_run kem),
    fun x y => ends (d4 x y), fun b => ?_⟩
  show varve_sign.ext.lasting_key b ⦃ _ ⦄
  rw [lasting_eq]
  split
  · exact spec_mono (Refine.Mldsa.refines.2.2.2.1 .MlDsa65 b).1 fun _ h k hk =>
      ⟨lengths.1 ▸ (h.1.1 (by rw [hk]; rfl)).1, h.2 k hk⟩
  · exact (spec_ok none).2 (by simp)

end Refine.ChainBoard.Proof
