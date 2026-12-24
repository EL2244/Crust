import Refine.MoulinMajorityFull.Proof.BatchChecked
import Refine.MoulinMajorityFull.Proof.BatchCheckedSeeds
import Refine.MoulinMajorityFull.Proof.BatchNew
import Refine.MoulinMajorityFull.Proof.DealTakeFinal
import Refine.MoulinMajorityFull.Proof.GreetCaps
import Refine.MoulinMajorityFull.Proof.KeyOpenAt
import Refine.MoulinMajorityFull.Proof.KeyRunBase
import Refine.MoulinMajorityFull.Proof.KeyShareCommittee
import Refine.MoulinMajorityFull.Proof.OnlinePure
import Refine.MoulinMajorityFull.Proof.OpenFit
import Refine.MoulinMajorityFull.Proof.OpenSpecEntry
import Refine.MoulinMajorityFull.Proof.PackedDealForm
import Refine.MoulinMajorityFull.Proof.PackedShapeCommitted
import Refine.MoulinMajorityFull.Proof.QuorumOf
import MoulinMajority.Proof.PostPlan
open Refine.MoulinMajorityFull.Online MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull.Batch
open Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_majority_full Shared.Games Moulin.Proof MoulinMajority
open Classical
open Refine.MoulinMajorityFull.Audit (Tab IsP IsQ)
variable [X : MoulinMajority.Rust.Ext] {G : Setup}

omit X in
theorem linkIs_committed_congr {x : link.Link} {H K : Here G} (h : LinkIs x H .committed) (et : K.l.task = H.l.task)
    (es : K.l.party = H.l.party) (eb : K.bare = H.bare) (ek : K.keys = H.keys) (en : K.l.n = H.l.n)
    (er : K.l.sid = H.l.sid) (ed : K.l.digest = H.l.digest) (est : K.l.start = H.l.start) : LinkIs x K .committed := by
  refine ⟨by rw [et]; exact h.group, by rw [et, es]; exact h.place, fun hb p j hp hj hk => ?_, fun hn => by rw [er]; exact h.sid (en ▸ hn),
    fun hn => by rw [ed]; exact h.digest (en ▸ hn), by rw [est, en]; exact h.round, fun e => absurd rfl e, h.erased,
    fun e => absurd e (by decide), fun e => absurd e (by decide), by rw [h.mode]; simp [modeOf, eb], fun e => absurd e (by decide)⟩
  rw [ek]; exact h.keys (eb ▸ hb) p j (by rw [← et]; exact hp) (by rw [← es]; exact hj) (by rw [← ek]; exact hk)

omit X in
theorem pointsIs_congr {tr : signing.Attempt} {τ : ℕ} {o o' : OutputShares} (h : ∀ x, x ≠ .key → x ≠ .pad → o' x = o x)
    (p : PointsIs tr τ o) : PointsIs tr τ o' := by
  have hnx : o' (.nonce τ) = o (.nonce τ) := h _ (by simp) (by simp)
  have hu : o' (.cross τ) = o (.cross τ) := h _ (by simp) (by simp)
  have hc : o' (.noise τ) = o (.noise τ) := h _ (by simp) (by simp)
  refine ⟨?_, ?_, ?_⟩
  · have e : Gate.gateOf τ o' = Gate.gateOf τ o := by funext n; simp only [Gate.gateOf, hnx, hu]
    rw [e]; exact p.gate
  · rw [hc]; exact p.coin
  · rw [hnx]; exact p.mq

omit X in
theorem party_split (t : MoulinMajority.Task G) (i : Party G) (h : t.receivers = ∅) (hk : t.slots = 0) : t.plan.party t i =
    (checkedPiece t i >>= fun p => exchange { echo := t.parties, step := .commit } >>= fun _ => pure (keptOf t p.1 p.2)) := by
  rw [party_eq t i h hk]
  unfold checkedPiece
  simp only [PartySteps.st_bind_assoc, st_pure_bind]

omit X in
theorem not_helper {c : quorum.Quorum} {t : MoulinMajority.Task G} (h : QuorumIs c t) (hs : Small t) (hk : t.slots = 0) (p : Usize) :
    c.is_helper p ⦃ b => b = false ⦄ :=
  spec_mono (quorum_is_helper_spec h hs p) fun b hb => by
    rw [hb, signers_of_zero hk, decide_eq_false_iff_not, Task.partyList, Finset.length_sort]; omega

end Refine.MoulinMajorityFull.Batch
