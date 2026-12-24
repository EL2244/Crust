-- Counterpart under static corruption: `MoulinHelped.Proof.Soundness.FamCases`.
import MoulinHelped.Adaptive.Static.Proof.Soundness.FamMoves
import MoulinHelped.Adaptive.Static.Proof.Soundness.HelpReply
import MoulinHelped.Adaptive.Static.Proof.Soundness.Stays
open MoulinMajority MoulinMajority.Check
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
namespace MoulinHelped.Adaptive
open Classical Finset
variable {G : Setup} {ρ : Task G → Plan} {U : Above G} {aim : Aim G} {I : SessionId G} {v : ℕ} {X : Type}
  [AddCommGroup X] {D : X → Table G}

theorem Stop.stepOk_dead (keeps : Keeps) (hG : G.Ok) (hρ : Fitting ρ) {N : ℕ} (w : World G) (s : U.σ) (x : Move G)
    (hw : Stop.InFamily ρ I v D w) (hd : w.DeadAt I) : Stop.StepOk ρ aim I v D N w s x := by
  refine .inr (.inl fun δ r hr => .inl ?_)
  exact Stop.dead_grow (grows_move hG hρ (hw.2.1 δ) ((keeps G ρ hG hρ).2.2 U _ x _ r hr)) hd
def Stop.Comes (ρ : Task G → Plan) (w : World G) (I : SessionId G) (v : ℕ) (a : PrepRun G) (r : Broadcast G) (p : Private G) : Prop :=
  (∃ f, a.take w.tags (fun j => a.transcript.past.length = 2 ∧ w.KeysDiffer a j) r p = some (.inr f)) ∧ a.party ∈ I.1.listers ∧
    ∃ y ∈ Stop.heard ρ { a with transcript := ⟨a.transcript.task, r :: a.transcript.past⟩ }, Stop.place v ≤ y.2.length
theorem Stop.stepOk_reply_none {N : ℕ} (w : World G) (s : U.σ) (c : ℕ) (r : Broadcast G) (p : Private G)
    (hw : Stop.InFamily ρ I v D w) (hc : w.runs[c]? = none) : Stop.StepOk ρ aim I v D N w s (.reply c r p) := by
  exact Stop.reply_none_help w s c r p hw hc
theorem Stop.stepOk_reply_off (keeps : Keeps) (hG : G.Ok) (hρ : Fitting ρ) {N : ℕ} (w : World G) (s : U.σ) (c : ℕ)
    (r : Broadcast G) (p : Private G) (a : PrepRun G) (hw : Stop.InFamily ρ I v D w) (hc : w.runs[c]? = some a)
    (hr : (⟨a.transcript.task, r :: a.transcript.past⟩ : Transcript G).sid ≠ some I) : Stop.StepOk ρ aim I v D N w s (.reply c r p) := by
  exact Stop.reply_off_help keeps hG hρ w s c r p a hw hc hr
def Stop.ReplyBlindP : Prop := ∀ (G : Setup) (ρ : Task G → Plan) (U : Above G) (aim : Aim G) (I : SessionId G) (v : ℕ)
  (shift : Vals →ₗ[Twin] Table G), G.Ok → Fitting ρ → I.1.Ok → I.1.slots = 0 → v < 3 → Stop.ShiftOk I.1 false shift → I.1.receivers = ∅ →
  ∀ (w : World G) (s : U.σ) (c : ℕ) (r : Broadcast G) (p : Private G) (a : PrepRun G),
    Stop.InFamily ρ I v (fun δ : Kp => shift (Stop.spike (ρ I.1) v (δ, 0))) w → w.runs[c]? = some a →
    (⟨a.transcript.task, r :: a.transcript.past⟩ : Transcript G).sid = some I → ¬ w.DeadAt I → ¬ Stop.Comes ρ w I v a r p →
    Stop.StepOk ρ aim I v (fun δ : Kp => shift (Stop.spike (ρ I.1) v (δ, 0))) (Stop.roots (ρ I.1) v) w s (.reply c r p)
def Stop.ReplyFirstP : Prop := ∀ (G : Setup) (ρ : Task G → Plan) (U : Above G) (aim : Aim G) (I : SessionId G) (v : ℕ)
  (shift : Vals →ₗ[Twin] Table G), G.Ok → Fitting ρ → I.1.Ok → I.1.slots = 0 → v < 3 → Stop.ShiftOk I.1 false shift → I.1.receivers = ∅ →
  ∀ (w : World G) (s : U.σ) (c : ℕ) (r : Broadcast G) (p : Private G) (a : PrepRun G),
    Stop.InFamily ρ I v (fun δ : Kp => shift (Stop.spike (ρ I.1) v (δ, 0))) w → w.runs[c]? = some a →
    (⟨a.transcript.task, r :: a.transcript.past⟩ : Transcript G).sid = some I → ¬ w.DeadAt I → Stop.Comes ρ w I v a r p →
    Stop.StepOk ρ aim I v (fun δ : Kp => shift (Stop.spike (ρ I.1) v (δ, 0))) (Stop.roots (ρ I.1) v) w s (.reply c r p)
def Stop.ReplyBlindQ : Prop := ∀ (G : Setup) (ρ : Task G → Plan) (U : Above G) (aim : Aim G) (I : SessionId G)
  (shift : Vals →ₗ[Twin] Table G), G.Ok → Fitting ρ → I.1.Ok → I.1.slots = 0 → Stop.ShiftOk I.1 false shift → I.1.receivers = ∅ →
  ∀ (w : World G) (s : U.σ) (c : ℕ) (r : Broadcast G) (p : Private G) (a : PrepRun G),
    Stop.InFamily ρ I 3 (fun δ : Kq => shift (Stop.spike (ρ I.1) 3 (0, δ))) w → w.runs[c]? = some a →
    (⟨a.transcript.task, r :: a.transcript.past⟩ : Transcript G).sid = some I → ¬ w.DeadAt I → ¬ Stop.Comes ρ w I 3 a r p →
    Stop.StepOk ρ aim I 3 (fun δ : Kq => shift (Stop.spike (ρ I.1) 3 (0, δ))) (Stop.roots (ρ I.1) 3) w s (.reply c r p)
def Stop.ReplyFirstQ : Prop := ∀ (G : Setup) (ρ : Task G → Plan) (U : Above G) (aim : Aim G) (I : SessionId G)
  (shift : Vals →ₗ[Twin] Table G), G.Ok → Fitting ρ → I.1.Ok → I.1.slots = 0 → Stop.ShiftOk I.1 false shift → I.1.receivers = ∅ →
  ∀ (w : World G) (s : U.σ) (c : ℕ) (r : Broadcast G) (p : Private G) (a : PrepRun G),
    Stop.InFamily ρ I 3 (fun δ : Kq => shift (Stop.spike (ρ I.1) 3 (0, δ))) w → w.runs[c]? = some a →
    (⟨a.transcript.task, r :: a.transcript.past⟩ : Transcript G).sid = some I → ¬ w.DeadAt I → Stop.Comes ρ w I 3 a r p →
    Stop.StepOk ρ aim I 3 (fun δ : Kq => shift (Stop.spike (ρ I.1) 3 (0, δ))) (Stop.roots (ρ I.1) 3) w s (.reply c r p)
theorem Stop.repliesP_of (keeps : Keeps) (blind : Stop.ReplyBlindP) (first : Stop.ReplyFirstP) : Stop.RepliesP := by
  intro G ρ U aim I v shift hG hρ hI hk0 hv hs hn w s c r p hw
  rcases hc : w.runs[c]? with _ | a
  · exact Stop.stepOk_reply_none w s c r p hw hc
  by_cases hr : (⟨a.transcript.task, r :: a.transcript.past⟩ : Transcript G).sid = some I
  · by_cases hd : w.DeadAt I
    · exact Stop.stepOk_dead keeps hG hρ w s _ hw hd
    by_cases hco : Stop.Comes ρ w I v a r p
    · exact first G ρ U aim I v shift hG hρ hI hk0 hv hs hn w s c r p a hw hc hr hd hco
    · exact blind G ρ U aim I v shift hG hρ hI hk0 hv hs hn w s c r p a hw hc hr hd hco
  · exact Stop.stepOk_reply_off keeps hG hρ w s c r p a hw hc hr
theorem Stop.repliesQ_of (keeps : Keeps) (blind : Stop.ReplyBlindQ) (first : Stop.ReplyFirstQ) : Stop.RepliesQ := by
  intro G ρ U aim I shift hG hρ hI hk0 hs hn w s c r p hw
  rcases hc : w.runs[c]? with _ | a
  · exact Stop.stepOk_reply_none w s c r p hw hc
  by_cases hr : (⟨a.transcript.task, r :: a.transcript.past⟩ : Transcript G).sid = some I
  · by_cases hd : w.DeadAt I
    · exact Stop.stepOk_dead keeps hG hρ w s _ hw hd
    by_cases hco : Stop.Comes ρ w I 3 a r p
    · exact first G ρ U aim I shift hG hρ hI hk0 hs hn w s c r p a hw hc hr hd hco
    · exact blind G ρ U aim I shift hG hρ hI hk0 hs hn w s c r p a hw hc hr hd hco
  · exact Stop.stepOk_reply_off keeps hG hρ w s c r p a hw hc hr
end MoulinHelped.Adaptive
