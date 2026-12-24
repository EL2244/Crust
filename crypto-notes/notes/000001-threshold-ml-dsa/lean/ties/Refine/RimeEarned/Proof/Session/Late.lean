import Refine.RimeEarned.Proof.Session.Late.Sign
import Refine.RimeEarned.Proof.Session.Late.Respond
/-! # Sign and Respond -/
noncomputable section
namespace Refine.RimeEarned
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Rust rime_earned rime_earned.capped RimeCapped Fips204 Finset
open Refine.Mldsa (Poly SignedPoly Red AllRed rq ri si vq IsMatrix)
open Rime (ascii xorBytes)
set_option linter.unusedSectionVars false
variable [rime_earned.Ext] {φ : Fns} {x : params.Row} {ρ : Row} {gx : group.Group} {g : Group}
variable {y : process.Process} {p : Process}
open Late
theorem sign_spec (C : Laws φ) (hy : IsProcess y p) (account) {u d} (b : Slice U8) (hu : IsRevealed u d) (hf : Fit p d.owner) :
    session.Revealed.sign u y account b ⦃ (Ends IsFlagged u · (d.sign φ p (bytes account.val) (bytes b.val)).1) ⦄ := by
  have hs := stranger_iff hu.1.owner account
  unfold session.Revealed.sign
  rw [array_ne, bind_tc_ok]
  split
  · next h =>
    unfold Revealed.sign Name.runs
    rw [if_pos (hs.1 (of_decide_eq_true h))]
    exact (spec_ok _).2 rfl
  next h =>
  have e : bytes account.val = d.owner.account := not_not.1 fun c => h (decide_eq_true (hs.2 c))
  refine spec_bind (sign_step_spec C hy d.owner.account b hu hf) fun r ⟨s, es, hr⟩ => ?_
  rw [e, es]
  exact ended_spec u _ hr
theorem respond_spec (C : Laws φ) (hy : IsProcess y p) (account) {u d} (b : Slice U8) (hu : IsFlagged u d) (hf : Fit p d.owner)
    (hb : b.length < 2 ^ 31) : session.Flagged.respond u y account b ⦃ r y' =>
      let s := d.respond φ p (bytes account.val) (bytes b.val); Ends IsFlagged u r s.1 ∧ IsProcess y' s.2 ⦄ := by
  have hs := stranger_iff hu.owner account
  unfold session.Flagged.respond
  rw [array_ne, bind_tc_ok, respond_eq]
  split
  · next h =>
    have c := hs.1 (of_decide_eq_true h)
    unfold Name.runs
    rw [if_neg fun k => c k.1, if_pos c]
    exact (spec_ok _).2 ⟨rfl, hy⟩
  next h =>
  have e : bytes account.val = d.owner.account := not_not.1 fun c => h (decide_eq_true (hs.2 c))
  refine spec_bind (asked_spec b) fun n hn => ?_
  refine spec_bind (covers_spec hy u.name.gid u.name.account n) fun c hc => ?_
  rw [hu.owner.2.2.1, hu.owner.2.2.2.1, hn] at hc
  rw [e]
  split
  · next k =>
    rw [if_neg fun l => l.2 (hc.1 k)]
    refine spec_bind (respond_step_spec C hy b hu hf (hc.1 k)) fun ⟨r, y'⟩ ⟨h1, h2⟩ => ?_
    refine spec_bind (ended_spec (p := p) u d.owner h1) fun r' h3 => ?_
    exact (spec_ok _).2 ⟨h3, h2⟩
  · next k =>
    rw [if_pos ⟨rfl, fun l => k (hc.2 l)⟩]
    refine spec_bind (wait_spec C b hb.le) fun w hw => ?_
    simp only [lift, bind_tc_ok]
    step as ⟨v, hv⟩
    exact ⟨⟨rfl, by rw [Same, ← hw, hv, Array.val_to_slice]⟩, hy⟩
end Refine.RimeEarned
