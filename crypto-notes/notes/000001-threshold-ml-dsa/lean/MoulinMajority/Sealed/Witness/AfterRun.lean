import MoulinMajority.Sealed.Witness.Signs
/-! # A control: the goal is reached after a whole run

At a constant hash the signature of the network's run also counts as a forgery on some message, after all parties have approved a
request. So an approval of one message does not excuse each message. That the approvals stand in the log is read in `network`. This tests the goal and not the layer. -/
noncomputable section
namespace MoulinMajority.Sealed
open Common Common.Threshold
open MoulinMajority.Sessions (types)
open Shared.Games Moulin.Proof

/-- The run ends with a valid signature on the approved message within the budget, and the same signature counts as a forgery on some
message at each level. -/
def WinsAfterRun : Prop := ∃ (G : Setup) (D : Form G Unit) (dec : _) (o : _) (key : KeyInfo) (N : ℕ) (extra : _) (r : Request (types G Unit))
  (msg : _), G.Ok ∧ G.corrupt = ∅ ∧ Law.Calls Sessions.startsBatch D.driver 0 ∧
  ∃ y ∈ (fixed o ((model D).play G.corrupt fun _ => network D dec key 4 N extra r none)).support, Signed D o key r y ∧
    ∃ σ ∈ y.1, ∀ level, fixed o ((model D).unapproved level ⟨r.share, msg, σ⟩ y.2) = .pure True
theorem winsAfterRun : WinsAfterRun := by
  obtain ⟨F, dec, T, key, N, z, q, -, h⟩ := Seen.whole_run
  obtain ⟨σ, cc, m, s, ⟨msg, u⟩, -⟩ := h (fun x => x.law.support_nonempty.some) none nofun
  exact ⟨_, F, dec, _, key, N, _, z, msg, MoulinMajority.Witness.trio_ok 1, rfl, q, _, m, s, σ, rfl, u⟩
end MoulinMajority.Sealed
