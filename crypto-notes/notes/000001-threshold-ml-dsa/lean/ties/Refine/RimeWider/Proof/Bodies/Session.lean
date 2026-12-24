import Refine.RimeWider.Proof.Bodies.Base
/-! # The hashes of records, pieces and sessions -/
noncomputable section
namespace Refine.RimeWider.Body
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Fips204 Rust rime_wider_hash
open Refine.Mldsa (Took cshakeHead labelled_spec with_spec finish_spec squeeze_spec digest64_spec labelled_eq)
open AllLive.Tie (first blocks)
open Rime (ascii)
set_option linter.unusedSimpArgs false
variable {φ : Fns}

theorem row_body (x) :
    InArray φ.standard (labels.row x) "row" [bytes x.val] := by
  unfold InArray labels.row
  simp only [lift, bind_tc_ok, wipe.Wiped.new, full_mut]
  refine spec_bind (start "row" _ (by decide) (by decide)) fun _ h => ?_
  refine spec_bind (more h _ rfl) fun _ h => ?_
  exact digest h
theorem head_body (x) :
    InArray φ.standard (hash.head x) "head" [bytes x.val] := by
  unfold InArray hash.head
  simp only [lift, bind_tc_ok, wipe.Wiped.new, full_mut]
  refine spec_bind (start "head" _ (by decide) (by decide)) fun _ h => ?_
  refine spec_bind (more h _ rfl) fun _ h => ?_
  exact digest h
theorem group_body (x) :
    InArray φ.standard (hash.group x) "group" [bytes x.val] := by
  unfold InArray hash.group
  simp only [lift, bind_tc_ok, wipe.Wiped.new, full_mut]
  refine spec_bind (start "group" _ (by decide) (by decide)) fun _ h => ?_
  refine spec_bind (more h _ rfl) fun _ h => ?_
  exact digest h
theorem piece_body (x) (salt) (m) (n) :
    InBlocks φ.standard (hash.piece x salt m n) n "piece" [bytes x.val, bytes salt.val, le 8 m.val] := by
  intro _; unfold hash.piece
  simp only [lift, bind_tc_ok, wipe.Wiped.new, full_mut]
  refine spec_bind (start "piece" _ (by decide) (by decide)) fun _ h => ?_
  refine spec_bind (more h _ rfl) fun _ h => ?_
  refine spec_bind (more h _ (whole _)) fun _ h => ?_
  refine spec_bind (more h _ (size8 _)) fun _ h => ?_
  exact blocks_body h _
theorem groupKey_body (G) (x) :
    InArray φ.standard (hash.group_key G x) "group-key" [le 8 G.val, bytes x.val] := by
  unfold InArray hash.group_key
  simp only [lift, bind_tc_ok, wipe.Wiped.new, full_mut]
  refine spec_bind (start "group-key" _ (by decide) (by decide)) fun _ h => ?_
  refine spec_bind (more h _ (word8 _)) fun _ h => ?_
  refine spec_bind (more h _ rfl) fun _ h => ?_
  exact fill h _ (by simp)
theorem noise_body (k) (salt) (m) (n) :
    InBlocks φ.standard (hash.noise k salt m n) n "noise" [bytes k.val, bytes salt.val, le 8 m.val] := by
  intro _; unfold hash.noise
  simp only [lift, bind_tc_ok, wipe.Wiped.new, full_mut]
  refine spec_bind (start "noise" _ (by decide) (by decide)) fun _ h => ?_
  refine spec_bind (more h _ (whole _)) fun _ h => ?_
  refine spec_bind (more h _ (whole _)) fun _ h => ?_
  refine spec_bind (more h _ (word8 _)) fun _ h => ?_
  exact blocks_body h _
theorem ownKey_body (i) (x) :
    InArray φ.standard (hash.own_key i x) "own-key" [le 2 i.val, bytes x.val] := by
  unfold InArray hash.own_key
  simp only [lift, bind_tc_ok, wipe.Wiped.new, full_mut]
  refine spec_bind (start "own-key" _ (by decide) (by decide)) fun _ h => ?_
  refine spec_bind (more h _ (word2 _)) fun _ h => ?_
  refine spec_bind (more h _ rfl) fun _ h => ?_
  exact fill h _ (by simp)
theorem token_body (gid) (i) (k) (fresh) :
    InArray φ.standard (hash.token gid i k fresh) "token" [bytes gid.val, le 2 i.val, bytes k.val, bytes fresh.val] := by
  unfold InArray hash.token
  simp only [lift, bind_tc_ok, wipe.Wiped.new, full_mut]
  refine spec_bind (start "token" _ (by decide) (by decide)) fun _ h => ?_
  refine spec_bind (more h _ (whole _)) fun _ h => ?_
  refine spec_bind (more h _ (word2 _)) fun _ h => ?_
  refine spec_bind (more h _ (whole _)) fun _ h => ?_
  refine spec_bind (more h _ (whole _)) fun _ h => ?_
  exact fill h _ (by simp)
theorem nonce_body (tk) (k) (n) :
    InBlocks φ.standard (hash.nonce tk k n) n "nonce" [bytes tk.val, le 2 k.val] := by
  intro _; unfold hash.nonce
  simp only [lift, bind_tc_ok, wipe.Wiped.new, full_mut]
  refine spec_bind (start "nonce" _ (by decide) (by decide)) fun _ h => ?_
  refine spec_bind (more h _ (whole _)) fun _ h => ?_
  refine spec_bind (more h _ (word2 _)) fun _ h => ?_
  exact blocks_body h _
theorem seed_body (tk) :
    InArray φ.standard (hash.seed tk) "seed" [bytes tk.val] := by
  unfold InArray hash.seed
  simp only [lift, bind_tc_ok, wipe.Wiped.new, full_mut]
  refine spec_bind (start "seed" _ (by decide) (by decide)) fun _ h => ?_
  refine spec_bind (more h _ (whole _)) fun _ h => ?_
  exact fill h _ (by simp)
theorem commit_body (gid) (i) (sd) :
    InArray φ.standard (hash.commit gid i sd) "commit" [bytes gid.val, le 2 i.val, bytes sd.val] := by
  unfold InArray hash.commit
  simp only [lift, bind_tc_ok, wipe.Wiped.new, full_mut]
  refine spec_bind (start "commit" _ (by decide) (by decide)) fun _ h => ?_
  refine spec_bind (more h _ (whole _)) fun _ h => ?_
  refine spec_bind (more h _ (word2 _)) fun _ h => ?_
  refine spec_bind (more h _ rfl) fun _ h => ?_
  exact digest h
theorem session_body (gid) (mu) (S) (digests) (sum) :
    InArray φ.standard (hash.session gid mu S digests sum) "session" [bytes gid.val, bytes mu.val, le 8 S.val, bytes digests.val, bytes sum.val] := by
  unfold InArray hash.session
  simp only [lift, bind_tc_ok, wipe.Wiped.new, full_mut]
  refine spec_bind (start "session" _ (by decide) (by decide)) fun _ h => ?_
  refine spec_bind (more h _ (whole _)) fun _ h => ?_
  refine spec_bind (more h _ (whole _)) fun _ h => ?_
  refine spec_bind (more h _ (word8 _)) fun _ h => ?_
  refine spec_bind (more h _ rfl) fun _ h => ?_
  refine spec_bind (more h _ rfl) fun _ h => ?_
  exact digest h
theorem label_body (ssid) (x) :
    InArray φ.standard (hash.label ssid x) "label" [bytes ssid.val, bytes x.val] := by
  unfold InArray hash.label
  simp only [lift, bind_tc_ok, wipe.Wiped.new, full_mut]
  refine spec_bind (start "label" _ (by decide) (by decide)) fun _ h => ?_
  refine spec_bind (more h _ (whole _)) fun _ h => ?_
  refine spec_bind (more h _ rfl) fun _ h => ?_
  exact digest h
theorem pad_body (tk) (lb) (d) (n) :
    InBlocks φ.standard (hash.pad tk lb d n) n "score-pad" [bytes tk.val, bytes lb.val, le 2 d.val] := by
  intro _; unfold hash.pad
  simp only [lift, bind_tc_ok, wipe.Wiped.new, full_mut]
  refine spec_bind (start "score-pad" _ (by decide) (by decide)) fun _ h => ?_
  refine spec_bind (more h _ (whole _)) fun _ h => ?_
  refine spec_bind (more h _ (whole _)) fun _ h => ?_
  refine spec_bind (more h _ (word2 _)) fun _ h => ?_
  exact blocks_body h _
theorem coins_body (tk) (lb) (n) :
    InBytes φ.standard (hash.coins tk lb n) n "coin" [bytes tk.val, bytes lb.val] := by
  intro _; unfold hash.coins
  simp only [lift, bind_tc_ok, wipe.Wiped.new, full_mut]
  refine spec_bind (start "coin" _ (by decide) (by decide)) fun _ h => ?_
  refine spec_bind (more h _ (whole _)) fun _ h => ?_
  refine spec_bind (more h _ (whole _)) fun _ h => ?_
  exact read_body h _
theorem mask_body (key) (lb) (k) (n) :
    InBytes φ.standard (hash.mask key lb k n) n "mask" [bytes key.val, bytes lb.val, le 2 k.val] := by
  intro _; unfold hash.mask
  simp only [lift, bind_tc_ok, wipe.Wiped.new, full_mut]
  refine spec_bind (start "mask" _ (by decide) (by decide)) fun _ h => ?_
  refine spec_bind (more h _ rfl) fun _ h => ?_
  refine spec_bind (more h _ (whole _)) fun _ h => ?_
  refine spec_bind (more h _ (word2 _)) fun _ h => ?_
  exact read_body h _
end Refine.RimeWider.Body
