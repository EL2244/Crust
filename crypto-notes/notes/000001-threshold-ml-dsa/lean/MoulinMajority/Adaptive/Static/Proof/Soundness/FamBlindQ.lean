-- Counterpart under static corruption: `MoulinMajority.Proof.Soundness.FamBlindQ`.
import MoulinMajority.Adaptive.Static.Proof.Soundness.HelpBlind
open Common
noncomputable section
variable [MoulinMajority.Adaptive.Bad]
namespace MoulinMajority.Adaptive
open Classical Finset Shared.Games Moulin.Proof
variable {G : Setup} {ρ : Task G → Plan}

def Stop.BlindFlyQ : Prop := ∀ (G : Setup) (ρ : Task G → Plan) (I : SessionId G) (shift : Vals →ₗ[Twin] Table G),
  G.Ok → Fitting ρ → I.1.Ok → I.1.slots = 0 → Stop.ShiftOk I.1 false shift → I.1.receivers = ∅ →
  ∀ (w : World G) (c : ℕ) (r : Broadcast G) (p : Private G) (a : PrepRun G) (s : Outgoing G (PartyState G))
    (k : Broadcast G → (Party G → Vals) → PreCommit G (PrepResult G)) (u : ℕ → Pair) (δ : Kq),
    Stop.InFamily ρ I 3 (fun δ : Kq => shift (Stop.spike (ρ I.1) 3 (0, δ))) w → w.runs[c]? = some a →
    (⟨a.transcript.task, r :: a.transcript.past⟩ : Transcript G).sid = some I → ¬ w.DeadAt I → ¬ Stop.Comes ρ w I 3 a r p →
    a.take w.tags (fun j => a.transcript.past.length = 2 ∧ w.KeysDiffer a j) r p = some (.inr (.send s k)) →
    (∀ j ∈ a.transcript.task.parties \ G.corrupt, j ≠ a.party → (MoulinMajority.Adaptive.heard a r p a.own.2).own.1.named j = none) →
    s.body ((w.bump I (shift (Stop.spike (ρ I.1) 3 (0, δ)))).own (MoulinMajority.Adaptive.heard a r p u)) = s.body (w.own (MoulinMajority.Adaptive.heard a r p u))
def Stop.BlindDoneQ : Prop := ∀ (G : Setup) (ρ : Task G → Plan) (I : SessionId G) (D : Kq → Table G),
  G.Ok → Fitting ρ → I.1.slots = 0 → I.1.receivers = ∅ → ∀ (w : World G) (c : ℕ) (r : Broadcast G) (p : Private G) (a : PrepRun G) (κ : PrepResult G),
    Stop.InFamily ρ I 3 D w → w.runs[c]? = some a → (⟨a.transcript.task, r :: a.transcript.past⟩ : Transcript G).sid = some I →
    ¬ w.DeadAt I → ¬ Stop.Comes ρ w I 3 a r p →
    a.take w.tags (fun j => a.transcript.past.length = 2 ∧ w.KeysDiffer a j) r p ≠ some (.inr (.done κ))

theorem Stop.replyBlindQ_help (keeps : Keeps) (fly : Stop.BlindFlyQ) (done : Stop.BlindDoneQ) : Stop.ReplyBlindQ :=
  fun G ρ _ _ I shift hG hρ hI hk0 hsh hn w s c r p a hw hc hrid hdead hcome => Stop.reply_blind keeps hG hρ hn s hw hc hrid hcome
    (fun s' k u δ => fly G ρ I shift hG hρ hI hk0 hsh hn w c r p a s' k u δ hw hc hrid hdead hcome)
    fun κ => done G ρ I _ hG hρ hk0 hn w c r p a κ hw hc hrid hdead hcome

theorem Stop.blindDoneQ_of (done : Stop.BlindDone) : Stop.BlindDoneQ := by
  intro G ρ I D hG hρ hk0 hn w c r p a κ hw hc hrid hdead hcome
  have hl : ∀ b, ¬ w.Lister ρ I 0 b := fun b hb =>
    hw.2.2.2 b ⟨hb.1, hb.2.1, hb.2.2.1, hb.2.2.2.1, hb.2.2.2.2.1, by simpa [Stop.place] using hb.2.2.2.2.2⟩
  refine done G ρ I 0 (fun _ => 0) hG hρ hk0 hn w c r p a κ ⟨hw.1, fun _ => ?_, hw.2.2.1, hl⟩ hc hrid hdead
    fun h => hcome ⟨h.1, h.2.1, by simpa [Stop.place] using h.2.2⟩
  rw [World.bump_zero]
  exact hw.1
end MoulinMajority.Adaptive
