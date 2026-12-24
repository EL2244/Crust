import Refine.Ogive.Statement.Bodies
import Refine.AllLive.Proof.Bodies
import Refine.Nunatak.Proof.BodiesCoins
import Refine.Rime.Proof.Bodies
import Refine.Rime.Proof.Frame
import Refine.Rime.Witness.Outside
/-! # The translated bodies meet the laws on outside calls -/
noncomputable section
namespace Refine.Ogive
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust
open Common hiding fixed
open Refine.Mldsa

namespace Body
variable [ogive_hash.Ext]
set_option linter.unusedSectionVars false
theorem new_body (form tag : Slice U8) (h : form.length + tag.length ≤ 64) : ogive_hash.frame.Framed.new form tag ⦃ f =>
    Took f.sponge 136 24 0x1F (bytes form.val ++ bytes tag.val ++ zeros (64 - (form.length + tag.length))) ⦄ := by
  simp only [Slice.length] at h
  unfold ogive_hash.frame.Framed.new
  step*
  · scalar_tac
  have l1 : s1.val.length = form.val.length := by rw [s1_post]
  have e : (index_mut_back1 s3).val = form.val ++ tag.val ++ List.replicate (64 - form.val.length - tag.val.length) 0#u8 := by
    rw [s2_post2, s_post2, s1_post, s3_post]
    simpa using @Rime.Tie.two_parts ⟨.plain, false, false⟩ _ 0#u8 form.val tag.val 64 h
  rw [s4_post, to_slice_val, e, List.nil_append, bytes_append, bytes_append, Nat.sub_sub] at x1_post
  simpa [zeros, bytes, byte] using x1_post
theorem part_body (f : ogive_hash.frame.Framed) {M} (h : Took f.sponge 136 24 0x1F M) (x : Slice U8) :
    ogive_hash.frame.Framed.part f x ⦃ g => Took g.sponge 136 24 0x1F (M ++ le 8 x.length ++ bytes x.val) ⦄ := by
  unfold ogive_hash.frame.Framed.part
  simp only [lift, bind_tc_ok]
  step with absorb_spec _ _ h as ⟨y, hy⟩
  step with absorb_spec _ _ hy as ⟨z, hz⟩
  rwa [to_slice_val, u64_to_le, usize_cast_u64] at hz
theorem open_body (f : ogive_hash.frame.Framed) {M} (h : Took f.sponge 136 24 0x1F M) :
    ogive_hash.frame.Framed.open f ⦃ s => Gives s (Fips204.Keccak.shake256 M) 0 ⦄ := by
  unfold ogive_hash.frame.Framed.open
  exact spec_mono (finish_spec _ h) fun s hs => by rwa [shake256_eq] at hs
end Body

theorem same_ok {α : Type} {a b : α} (h : (ok a : Result α) = ok b) : a = b :=
  (spec_ok (p := fun r => a = r) b).1 (h ▸ (spec_ok (p := fun r => a = r) a).2 rfl)
theorem fed_took (X : ogive.Ext) {f M} (h : @Fed (translated X) f M) : Took f.sponge 136 24 0x1F M := by
  have : ogive_hash.Ext := @ogive_hash.Ext.mk X.toAllLive X.toNunatak X.toRime
  induction h with
  | new form tag f hl e =>
    obtain ⟨g, eg, hg⟩ := spec_imp_exists (Body.new_body form tag hl)
    have e' : (do let f ← ogive_hash.frame.Framed.new form tag; ok (⟨f.sponge⟩ : ogive.frame.Framed)) = ok f := e
    rw [eg, bind_tc_ok] at e'
    exact same_ok e' ▸ hg
  | part f M x f' _ e ih =>
    obtain ⟨g, eg, hg⟩ := spec_imp_exists (Body.part_body ⟨f.sponge⟩ ih x)
    have e' : (do let f ← ogive_hash.frame.Framed.part ⟨f.sponge⟩ x; ok (⟨f.sponge⟩ : ogive.frame.Framed)) = ok f' := e
    rw [eg, bind_tc_ok] at e'
    exact same_ok e' ▸ hg
theorem four_words (x : Stream) (m : ℕ) : Nunatak.wordsAt x (32 * m) = fourWords x m := by
  rw [Nunatak.wordsAt_eq]; simp [fourWords, upTo, List.range_succ]
/-- Rime's laws, from the law on ML-KEM alone. -/
theorem rime_bodies (X : rime.Ext) {κ} (h : @Kem X κ) : Rime.Tie.Computes (X := Rime.Tie.hashed (Rime.Tie.keyed X)) κ.stock
    (⟨Fips204.Keccak.shake256, Fips204.Keccak.shake128⟩ : Rime.Tie.Oracles κ.stock idle) := by
  let O : Rime.Tie.Oracles κ idle := ⟨Fips204.Keccak.shake256, Fips204.Keccak.shake128⟩
  let Z := Rime.Tie.Witness.outside κ O
  have z := Rime.Tie.Witness.outside_computes κ O
  let Y : rime.Ext := { X with
    hash_shake256 := Z.hash_shake256, hash_shake128 := Z.hash_shake128, hash_f := Z.hash_f, ext_identity := Z.ext_identity,
    ext_sign := Z.ext_sign, ext_verify := Z.ext_verify, ext_verify_stock := Z.ext_verify_stock }
  have y : Rime.Tie.Computes (X := Y) κ O :=
    by
    obtain ⟨a, b, c, d, e, f, g, -⟩ := z
    obtain ⟨i, j, k, l⟩ := h
    exact @Rime.Tie.Computes.mk Y _ _ _ _ a b c d e f g i j k l
  exact (Rime.Tie.bodies_meet _ _ _ _ (Rime.Tie.bodies_meet Y κ idle O y).1).2
theorem bodies_compute : Bodies := fun X κ h => by
  have : ogive_hash.Ext := @ogive_hash.Ext.mk X.toAllLive X.toNunatak X.toRime
  have : all_live_hash.Ext := {}
  refine @Computes.mk (translated X) _ (fun form tag hl => ?_) (fun f M x hf => ?_) (fun f M hf => Body.open_body ⟨f.sponge⟩ (fed_took X hf))
    (rime_bodies _ h) (fun a b => AllLive.Tie.Body.h_body a b) (fun s x m hs hm => ?_) (fun a b n _ => ?_)
  · exact spec_bind (Body.new_body form tag hl) fun _ _ => (spec_ok _).2 trivial
  · exact spec_bind (Body.part_body ⟨f.sponge⟩ (fed_took X hf) x) fun _ _ => (spec_ok _).2 trivial
  · refine spec_mono ((Nunatak.coin_words_spec s hs).1 m (by simpa [Nunatak.WordPoint, FirstPoint] using hm)) fun r hr => ?_
    rw [← four_words, ← Nat.zero_add (32 * m)]; exact hr.1
  · refine spec_mono (Nunatak.coins.oracleWords a b n) fun r hr => ?_
    rw [hr]; exact List.map_congr_left fun k _ => four_words _ k
end Refine.Ogive
