import ExactSeeds.SlotBatch.Statement.Claims
import ExactSeeds.SlotRuns.Proof.TopReduces
/-! # From the game with ideal batches down to the stock signer and to FIPS 204 as written -/
noncomputable section
namespace ExactSeeds.SlotBatch.Joined.Proof
open Classical Finset Function Common

theorem unforgeable_of (hr : Reduces) (hc : Counted) (hu : SlotRuns.Unforgeable) (hb : Protocol.Bounded) (ha : Online.Asks) :
    Unforgeable := by
  intro H E Γ G J h C Q L k B n ε fits small W S B'
  have u := hu H E Γ G (rule J h) C Q L k (toShares J h W B) n.runs fits.runs (fun pk => hc W Γ G J h _ _ _ n (fits.keeps pk)) small
  have r (strong : Bool) := hr H E Γ G J h C Q k strong B n ε fits
  refine ⟨((r false).trans (add_le_add u.1 le_rfl)).trans_eq ?_, ((r true).trans (add_le_add u.2 le_rfl)).trans_eq ?_,
    ha W S L Q _ (hb W Γ _ C Q _)⟩
  · exact (add_comm _ _).trans (add_assoc _ _ _).symm
  · exact (add_comm _ _).trans (add_assoc _ _ _).symm

theorem asWritten_of (hr : Reduces) (hc : Counted) (hs : SlotRuns.Reduces) (hp : Protocol.Reduces) (hb : Protocol.Bounded)
    (hw : Further.AsWritten) : AsWritten := by
  intro X b Γ G J h C strong Q L M k B n ε pre solver fits small tries ball W S F derived hidden
  have w := hw X b S strong Q L M (toOnline J h W C Q B) pre solver (hb W Γ _ C Q _) small tries ball
  have s := hs _ _ Γ G (rule J h) C Q k strong (toShares J h W B) n.runs fits.runs fun pk => hc W Γ G J h _ _ _ n (fits.keeps pk)
  have p := hp _ _ Γ (rule J h) C Q strong (G.toValues (rule J h) W C (toShares J h W B)) fits.runs.profile
    (SlotRuns.Proof.card_le fits.runs)
  refine ⟨((hr _ _ Γ G J h C Q k strong B n ε fits).trans
    (add_le_add (s.trans (add_le_add (p.trans w.1) le_rfl)) le_rfl)).trans_eq ?_, w.2⟩
  exact (add_comm _ _).trans ((congrArg _ (add_comm _ _)).trans (add_assoc _ _ _).symm)
end ExactSeeds.SlotBatch.Joined.Proof
