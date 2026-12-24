import Refine.RimeEarned.Witness.Session.Group
import Refine.RimeEarned.Witness.Plain.Late
/-! # Functions under which the digest of a filed request is its first byte -/
noncomputable section
namespace Refine.RimeEarned.Hosted
open Classical Finset Fips204 Rust RimeCapped Plain
open Rime (ascii)
set_option maxRecDepth 100000
variable {φ : Fns}
def alter (φ : Fns) : Fns := { φ with labelled := fun l x => if l = ascii "rime-earned/filed" then (fun _ => x.getD 8 0) else φ.labelled l x }
theorem hH {tag : String} (h : tag ∈ ["seeds", "low", "high", "echo", "wait", "file", "token", "draw", "view", "view2", "view3", "order", "pick", "tag", "mask"]) (l n) :
    (alter φ).H tag l n = φ.H tag l n := by
  have : ∀ t ∈ ["seeds", "low", "high", "echo", "wait", "file", "token", "draw", "view", "view2", "view3", "order", "pick", "tag", "mask"],
    ascii ("rime-earned/" ++ t) ≠ ascii "rime-earned/filed" := by decide +kernel
  simp only [Fns.H, alter, this tag h, if_false]
theorem e_block : (alter φ).toFns.block = φ.toFns.block := by funext a b c d; unfold RimeCapped.Fns.block; rfl
theorem e_shake : (alter φ).shake = φ.shake := rfl
theorem e_stream : (alter φ).stream = φ.stream := by funext a b c d e f; simp only [Fns.stream, hH (tag := "draw") (by simp)]
theorem e_ball : (alter φ).ball = φ.ball := by funext a b; simp only [Fns.ball, e_shake]
theorem e_short : short (alter φ) = short φ := by funext a b; simp only [short, e_ball]
theorem e_fit : fit (alter φ) = fit φ := by funext a b; simp only [fit, e_short]
theorem e_draw : draw (alter φ) = draw φ := by funext a b c d e; simp only [draw, e_stream]
theorem e_nonce : nonce (alter φ) = nonce φ := by funext a b c d; simp only [nonce, e_draw]
theorem e_finer : finer (alter φ) = finer φ := by funext a b c d e; simp only [finer, e_stream]
theorem e_echo : echo (alter φ) = echo φ := by funext a b; simp only [echo, hH (tag := "echo") (by simp)]
theorem e_wait : wait (alter φ) = wait φ := by funext a; simp only [wait, hH (tag := "wait") (by simp)]
theorem e_low : Group.low (alter φ) = Group.low φ := by funext a b c; simp only [Group.low, hH (tag := "low") (by simp)]
theorem e_high : Group.high (alter φ) = Group.high φ := by funext a b c; simp only [Group.high, hH (tag := "high") (by simp)]
theorem e_unp : Group.unpadded (alter φ) = Group.unpadded φ := by funext a b c d e; simp only [Group.unpadded, e_low]
theorem e_highs : Group.highs (alter φ) = Group.highs φ := by funext a b c d; simp only [Group.highs, e_high]
theorem e_view : Group.view (alter φ) = Group.view φ := by funext a b c d e; simp only [Group.view, hH (tag := "view") (by simp)]
theorem e_view2 : Group.view₂ (alter φ) = Group.view₂ φ := by funext a b c d e; simp only [Group.view₂, hH (tag := "view2") (by simp)]
theorem e_view3 : Group.view₃ (alter φ) = Group.view₃ φ := by funext a b c d e; simp only [Group.view₃, hH (tag := "view3") (by simp)]
theorem e_places : Group.places (alter φ) = Group.places φ := by funext a b c d e f; simp only [Group.places, hH (tag := "order") (by simp)]
theorem e_pick : Group.pick (alter φ) = Group.pick φ := by funext a b c d e; simp only [Group.pick, e_fit, e_shake]
theorem e_picks : Group.picks (alter φ) = Group.picks φ := by funext a b c d e f g h i j; simp only [Group.picks, e_pick, hH (tag := "pick") (by simp)]
theorem e_mu : Group.mu (alter φ) = Group.mu φ := by funext a b c; simp only [Group.mu, e_shake]
theorem e_tag : Signer.tag (alter φ) = Signer.tag φ := by funext a b c d; simp only [Signer.tag, e_block, hH (tag := "tag") (by simp)]
theorem e_tags : Signer.tags (alter φ) = Signer.tags φ := by funext a b c; simp only [Signer.tags, e_tag]
theorem e_exp : Signer.expects (alter φ) = Signer.expects φ := by funext a b c; simp only [Signer.expects, e_tag]
theorem e_values : Signer.values (alter φ) = Signer.values φ := by funext a b c d; simp only [Signer.values, e_block]
theorem e_mask : Signer.mask (alter φ) = Signer.mask φ := by funext a b c; simp only [Signer.mask, e_values]
theorem e_masked : Signer.masked (alter φ) = Signer.masked φ := by funext a b c d e f; simp only [Signer.masked, e_mask, hH (tag := "mask") (by simp)]
theorem e_resp : Signer.responses (alter φ) = Signer.responses φ := by funext a b c d e; simp only [Signer.responses, e_masked]
theorem e_commit : commit (alter φ) = commit φ := by
  funext a b c d; simp only [commit, e_block, e_nonce, e_low, e_high, e_echo, hH (tag := "token") (by simp), hH (tag := "seeds") (by simp)]
theorem e_open : Committed.open (alter φ) = Committed.open φ := by funext a b c d e f; simp only [Committed.open, e_view, e_echo]
theorem e_refine : Opened.refine (alter φ) = Opened.refine φ := by
  funext a b c d e; simp only [Opened.refine, e_unp, e_places, e_finer, e_view2, e_echo]
theorem e_reveal : Refined.reveal (alter φ) = Refined.reveal φ := by
  funext a b c d e f g; simp only [Refined.reveal, e_mu, e_view3, e_echo, e_tags]
theorem e_sign : Revealed.sign (alter φ) = Revealed.sign φ := by
  funext a b c d; simp only [Revealed.sign, e_highs, e_exp, e_picks, e_stream, e_echo]
theorem e_respond : Flagged.respond (alter φ) = Flagged.respond φ := by
  funext a b c d; simp only [Flagged.respond, e_wait, e_resp, e_echo]
theorem e_install : install (alter φ) = install φ := by funext a b; simp only [install, hH (tag := "file") (by simp)]
theorem filed (g : Group) (k : ℕ) (hk : k < 6) : (alter φ).H "filed" [ask g k] = List.replicate 64 (Fin.ofNat 256 (k + 1)) := by
  have e : (framed [ask g k]).getD 8 0 = Fin.ofNat 256 (k + 1) := by
    have : framed [ask g k] = le 8 (ask g k).length ++ (le 1 (k + 1) ++ (Z 64 ++ Z 8 ++ body g k)) := by
      simp [framed, ask]
    rw [this, List.getD_append_right _ _ _ _ (by simp), show 8 - (le 8 (ask g k).length).length = 0 by simp]
    interval_cases k <;> rfl
  simp only [Fns.H, alter, show ascii ("rime-earned/" ++ "filed") = ascii "rime-earned/filed" by decide +kernel, if_true, e, first]
  simp [List.eq_replicate_iff]
end Refine.RimeEarned.Hosted
