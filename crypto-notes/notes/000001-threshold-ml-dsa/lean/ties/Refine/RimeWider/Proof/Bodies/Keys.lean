import Refine.RimeWider.Proof.Bodies.Base
/-! # The hashes of key generation and of the dealer -/
noncomputable section
namespace Refine.RimeWider.Body
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Fips204 Rust rime_wider_hash
open Refine.Mldsa (Took cshakeHead labelled_spec with_spec finish_spec squeeze_spec digest64_spec labelled_eq)
open AllLive.Tie (first blocks)
open Rime (ascii)
set_option linter.unusedSimpArgs false
variable {φ : Fns}

theorem subSeed_body (s) (x) :
    InArray φ.standard (hash.sub_seed s x) "sub-seed" [bytes s.val, bytes x.val] := by
  unfold InArray hash.sub_seed
  simp only [lift, bind_tc_ok, wipe.Wiped.new, full_mut]
  refine spec_bind (start "sub-seed" _ (by decide) (by decide)) fun _ h => ?_
  refine spec_bind (more h _ (whole _)) fun _ h => ?_
  refine spec_bind (more h _ rfl) fun _ h => ?_
  exact fill h _ (by simp)
theorem subSeed64_body (s) (x) :
    InArray φ.standard (hash.sub_seed64 s x) "sub-seed-64" [bytes s.val, bytes x.val] := by
  unfold InArray hash.sub_seed64
  simp only [lift, bind_tc_ok, wipe.Wiped.new, full_mut]
  refine spec_bind (start "sub-seed-64" _ (by decide) (by decide)) fun _ h => ?_
  refine spec_bind (more h _ (whole _)) fun _ h => ?_
  refine spec_bind (more h _ rfl) fun _ h => ?_
  exact fill h _ (by simp)
theorem description_body (x) :
    InArray φ.standard (labels.description x) "description-for-pads" [bytes x.val] := by
  unfold InArray labels.description
  simp only [lift, bind_tc_ok, wipe.Wiped.new, full_mut]
  refine spec_bind (start "description-for-pads" _ (by decide) (by decide)) fun _ h => ?_
  refine spec_bind (more h _ rfl) fun _ h => ?_
  exact digest h
theorem run_body (s) (did) (fresh) :
    InArray φ.standard (hash.run s did fresh) "run" [bytes s.val, bytes did.val, bytes fresh.val] := by
  unfold InArray hash.run
  simp only [lift, bind_tc_ok, wipe.Wiped.new, full_mut]
  refine spec_bind (start "run" _ (by decide) (by decide)) fun _ h => ?_
  refine spec_bind (more h _ (whole _)) fun _ h => ?_
  refine spec_bind (more h _ (whole _)) fun _ h => ?_
  refine spec_bind (more h _ (whole _)) fun _ h => ?_
  exact fill h _ (by simp)
theorem draw_body (run) (title) (x) (n) :
    InBytes φ.standard (hash.draw run title x n) n "draw" [bytes run.val, bytes title.val, le 8 x.val] := by
  intro _; unfold hash.draw
  simp only [lift, bind_tc_ok, wipe.Wiped.new, full_mut]
  refine spec_bind (start "draw" _ (by decide) (by decide)) fun _ h => ?_
  refine spec_bind (more h _ (whole _)) fun _ h => ?_
  refine spec_bind (more h _ rfl) fun _ h => ?_
  refine spec_bind (more h _ (word8 _)) fun _ h => ?_
  exact read_body h _
theorem entry_body (did) (vw) (r) (j) (x) :
    InArray φ.standard (labels.entry did vw r j x) "entry" [bytes did.val, bytes vw.val, le 1 r.val, le 2 j.val, bytes x.val] := by
  unfold InArray labels.entry
  simp only [lift, bind_tc_ok, wipe.Wiped.new, full_mut]
  refine spec_bind (start "entry" _ (by decide) (by decide)) fun _ h => ?_
  refine spec_bind (more h _ (whole _)) fun _ h => ?_
  refine spec_bind (more h _ (whole _)) fun _ h => ?_
  refine spec_bind (more h _ (word1 _)) fun _ h => ?_
  refine spec_bind (more h _ (word2 _)) fun _ h => ?_
  refine spec_bind (more h _ rfl) fun _ h => ?_
  exact digest h
theorem view_body (vw) (r) (x) :
    InArray φ.standard (labels.view vw r x) "view" [bytes vw.val, le 1 r.val, bytes x.val] := by
  unfold InArray labels.view
  simp only [lift, bind_tc_ok, wipe.Wiped.new, full_mut]
  refine spec_bind (start "view" _ (by decide) (by decide)) fun _ h => ?_
  refine spec_bind (more h _ (whole _)) fun _ h => ?_
  refine spec_bind (more h _ (word1 _)) fun _ h => ?_
  refine spec_bind (more h _ rfl) fun _ h => ?_
  exact digest h
theorem coin_body (did) (j) (cts) (x) :
    InArray φ.standard (hash.coin_commitment did j cts x) "coin-commitment" [bytes did.val, le 2 j.val, bytes cts.val, bytes x.val] := by
  unfold InArray hash.coin_commitment
  simp only [lift, bind_tc_ok, wipe.Wiped.new, full_mut]
  refine spec_bind (start "coin-commitment" _ (by decide) (by decide)) fun _ h => ?_
  refine spec_bind (more h _ (whole _)) fun _ h => ?_
  refine spec_bind (more h _ (word2 _)) fun _ h => ?_
  refine spec_bind (more h _ rfl) fun _ h => ?_
  refine spec_bind (more h _ rfl) fun _ h => ?_
  exact digest h
theorem pair_body (did) (vw) (i) (j) (low) (high) :
    InArray φ.standard (labels.pair did vw i j low high) "pair" [bytes did.val, bytes vw.val, le 2 i.val, le 2 j.val, bytes low.val, bytes high.val] := by
  unfold InArray labels.pair
  simp only [lift, bind_tc_ok, wipe.Wiped.new, full_mut]
  refine spec_bind (start "pair" _ (by decide) (by decide)) fun _ h => ?_
  refine spec_bind (more h _ (whole _)) fun _ h => ?_
  refine spec_bind (more h _ (whole _)) fun _ h => ?_
  refine spec_bind (more h _ (word2 _)) fun _ h => ?_
  refine spec_bind (more h _ (word2 _)) fun _ h => ?_
  refine spec_bind (more h _ (whole _)) fun _ h => ?_
  refine spec_bind (more h _ (whole _)) fun _ h => ?_
  exact fill h _ (by simp)
theorem sealing_body (k) (m) :
    InArray φ.standard (hash.seal k m) "seal" [bytes k.val, le 8 m.val] := by
  unfold InArray hash.seal
  simp only [lift, bind_tc_ok, wipe.Wiped.new, full_mut]
  refine spec_bind (start "seal" _ (by decide) (by decide)) fun _ h => ?_
  refine spec_bind (more h _ (whole _)) fun _ h => ?_
  refine spec_bind (more h _ (size8 _)) fun _ h => ?_
  exact fill h _ (by simp)
theorem seedDigest_body (did) (vw) (m) (x) :
    InArray φ.standard (labels.seed_digest did vw m x) "seed-digest" [bytes did.val, bytes vw.val, le 8 m.val, bytes x.val] := by
  unfold InArray labels.seed_digest
  simp only [lift, bind_tc_ok, wipe.Wiped.new, full_mut]
  refine spec_bind (start "seed-digest" _ (by decide) (by decide)) fun _ h => ?_
  refine spec_bind (more h _ (whole _)) fun _ h => ?_
  refine spec_bind (more h _ (whole _)) fun _ h => ?_
  refine spec_bind (more h _ (size8 _)) fun _ h => ?_
  refine spec_bind (more h _ rfl) fun _ h => ?_
  exact digest h
theorem keygenMask_body (k) (salt) (n) :
    InBytes φ.standard (hash.keygen_mask k salt n) n "keygen-mask" [bytes k.val, bytes salt.val] := by
  intro _; unfold hash.keygen_mask
  simp only [lift, bind_tc_ok, wipe.Wiped.new, full_mut]
  refine spec_bind (start "keygen-mask" _ (by decide) (by decide)) fun _ h => ?_
  refine spec_bind (more h _ (whole _)) fun _ h => ?_
  refine spec_bind (more h _ (whole _)) fun _ h => ?_
  exact read_body h _
theorem contribution_body (did) (vw) (j) (x) :
    InArray φ.standard (hash.contribution did vw j x) "contribution" [bytes did.val, bytes vw.val, le 2 j.val, bytes x.val] := by
  unfold InArray hash.contribution
  simp only [lift, bind_tc_ok, wipe.Wiped.new, full_mut]
  refine spec_bind (start "contribution" _ (by decide) (by decide)) fun _ h => ?_
  refine spec_bind (more h _ (whole _)) fun _ h => ?_
  refine spec_bind (more h _ (whole _)) fun _ h => ?_
  refine spec_bind (more h _ (word2 _)) fun _ h => ?_
  refine spec_bind (more h _ rfl) fun _ h => ?_
  exact digest h
theorem drawOn_body (run) (title) (x) :
    InArray φ.standard (labels.draw_on run title x) "draw" [bytes run.val, bytes title.val, bytes x.val] := by
  unfold InArray labels.draw_on
  simp only [lift, bind_tc_ok, wipe.Wiped.new, full_mut]
  refine spec_bind (start "draw" _ (by decide) (by decide)) fun _ h => ?_
  refine spec_bind (more h _ (whole _)) fun _ h => ?_
  refine spec_bind (more h _ rfl) fun _ h => ?_
  refine spec_bind (more h _ (whole _)) fun _ h => ?_
  exact fill h _ (by simp)
theorem contributionPad_body (did) (vw) (j) (sd) (n) : InBytes φ.standard (labels.contribution_pad did vw j sd n) n
    "contribution-pad" [bytes did.val, bytes vw.val, le 2 j.val, bytes sd.val] := by
  intro _; unfold labels.contribution_pad
  simp only [lift, bind_tc_ok, wipe.Wiped.new, alloc.vec.Vec.deref_mut]
  refine spec_bind (start "contribution-pad" _ (by decide) (by decide)) fun _ h => ?_
  refine spec_bind (more h _ (whole _)) fun _ h => ?_
  refine spec_bind (more h _ (whole _)) fun _ h => ?_
  refine spec_bind (more h _ (word2 _)) fun _ h => ?_
  step as ⟨v, hv, hv'⟩
  refine spec_bind (more h _ rfl) fun _ h => ?_
  refine spec_bind (finish (φ := φ) h) fun t ht => spec_bind (squeeze_spec t _ ht) fun ⟨_, u⟩ ⟨e1, e2, _⟩ => (spec_ok _).2 ?_
  have lv : v.slice.val.length = n.val := hv'
  show bytes u.val = _
  rw [e2, lv]; rfl
theorem opening_body (x) :
    InArray φ.standard (labels.opening x) "opening" [bytes x.val] := by
  unfold InArray labels.opening
  simp only [lift, bind_tc_ok, wipe.Wiped.new, full_mut]
  refine spec_bind (start "opening" _ (by decide) (by decide)) fun _ h => ?_
  refine spec_bind (more h _ rfl) fun _ h => ?_
  exact digest h
theorem kid_body (did) (vw) (rho) (gid) :
    InArray φ.standard (labels.key_identifier did vw rho gid) "key-identifier" [bytes did.val, bytes vw.val, bytes rho.val, bytes gid.val] := by
  unfold InArray labels.key_identifier
  simp only [lift, bind_tc_ok, wipe.Wiped.new, full_mut]
  refine spec_bind (start "key-identifier" _ (by decide) (by decide)) fun _ h => ?_
  refine spec_bind (more h _ (whole _)) fun _ h => ?_
  refine spec_bind (more h _ (whole _)) fun _ h => ?_
  refine spec_bind (more h _ (whole _)) fun _ h => ?_
  refine spec_bind (more h _ (whole _)) fun _ h => ?_
  exact digest h
theorem enrolments_body (x) :
    InArray φ.standard (labels.enrolments x) "enrolments" [bytes x.val] := by
  unfold InArray labels.enrolments
  simp only [lift, bind_tc_ok, wipe.Wiped.new, full_mut]
  refine spec_bind (start "enrolments" _ (by decide) (by decide)) fun _ h => ?_
  refine spec_bind (more h _ rfl) fun _ h => ?_
  exact digest h
theorem dealKey_body (s) (row) (origin) :
    InArray φ.standard (hash.deal_key s row origin) "deal-key" [bytes s.val, bytes row.val, bytes origin.val] := by
  unfold InArray hash.deal_key
  simp only [lift, bind_tc_ok, wipe.Wiped.new, full_mut]
  refine spec_bind (start "deal-key" _ (by decide) (by decide)) fun _ h => ?_
  refine spec_bind (more h _ (whole _)) fun _ h => ?_
  refine spec_bind (more h _ (whole _)) fun _ h => ?_
  refine spec_bind (more h _ (whole _)) fun _ h => ?_
  exact fill h _ (by simp)
theorem deal_body (dk) (purpose) (x) (n) :
    InBytes φ.standard (hash.deal dk purpose x n) n "deal" [bytes dk.val, le 1 purpose.val, le 8 x.val] := by
  intro _; unfold hash.deal
  simp only [lift, bind_tc_ok, wipe.Wiped.new, full_mut]
  refine spec_bind (start "deal" _ (by decide) (by decide)) fun _ h => ?_
  refine spec_bind (more h _ (whole _)) fun _ h => ?_
  refine spec_bind (more h _ (word1 _)) fun _ h => ?_
  refine spec_bind (more h _ (word8 _)) fun _ h => ?_
  exact read_body h _
theorem seedsTag_body (head) (i) (x) :
    InArray φ.standard (hash.seeds_tag head i x) "seeds" [bytes head.val, le 2 i.val, bytes x.val] := by
  unfold InArray hash.seeds_tag
  simp only [lift, bind_tc_ok, wipe.Wiped.new, full_mut]
  refine spec_bind (start "seeds" _ (by decide) (by decide)) fun _ h => ?_
  refine spec_bind (more h _ (whole _)) fun _ h => ?_
  refine spec_bind (more h _ (word2 _)) fun _ h => ?_
  refine spec_bind (more h _ rfl) fun _ h => ?_
  exact digest h
theorem parcelPad_body (ss) (n) :
    InBytes φ.standard (hash.parcel_pad ss n) n "parcel-pad" [bytes ss.val] := by
  intro _; unfold hash.parcel_pad
  simp only [lift, bind_tc_ok, wipe.Wiped.new, full_mut]
  refine spec_bind (start "parcel-pad" _ (by decide) (by decide)) fun _ h => ?_
  refine spec_bind (more h _ (whole _)) fun _ h => ?_
  exact read_body h _
theorem parcel_body (x) :
    InArray φ.standard (hash.parcel_digest x) "parcel" [bytes x.val] := by
  unfold InArray hash.parcel_digest
  simp only [lift, bind_tc_ok, wipe.Wiped.new, full_mut]
  refine spec_bind (start "parcel" _ (by decide) (by decide)) fun _ h => ?_
  refine spec_bind (more h _ rfl) fun _ h => ?_
  exact digest h
theorem recordTag_body (k) (i) (gid) :
    InArray φ.standard (labels.record_tag k i gid) "record-tag" [bytes k.val, le 2 i.val, bytes gid.val] := by
  unfold InArray labels.record_tag
  simp only [lift, bind_tc_ok]
  refine spec_bind (start "record-tag" _ (by decide) (by decide)) fun _ h => ?_
  refine spec_bind (more h _ (whole _)) fun _ h => ?_
  refine spec_bind (more h _ (word2 _)) fun _ h => ?_
  refine spec_bind (more h _ (whole _)) fun _ h => ?_
  exact spec_mono (Refine.Mldsa.digest32_spec _ h) fun a e => by rw [e, flow_eq (φ := φ)]; rfl
end Refine.RimeWider.Body
