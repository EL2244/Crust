import ExactSeeds.SlotSpecified.Statement.Game
import ExactSeeds.SlotBatch.Statement.Votes
/-! # The whole protocol on slots, on the engine as specified: the game on approvals

This is the game of `Statement.Game` with the test of `SlotBatch.Statement.Votes` at its end. -/
noncomputable section
namespace ExactSeeds.SlotBatch.Joined.Specified
open Classical Finset Function Common Suite
open SlotRuns (Engine)
open SeedEngine.Specified (Joint Dealing above dealtFresh)
open SeedEngine.Setup.Setting (Serves Wire Hedging Derive reorder hedged)

variable {Γ : Profile} {G : Engine Γ} {S : Suite Γ G} {Z : Paging S} {P : SeedEngine.Setup.Setting} {B : Type} {RB : B → Type}
  (H : Bytes → Out) (C : Finset G.H) (cap k : ℕ)
/-- The forger wins on a message that fewer than `k` honest holders have approved under the key. -/
def outvoting (A : Attacker Z P RB) : Joint Z.top P B RB Prop := do
  let ((kid, msg, σ), m, w) ← A.serve (parties call C fun kid key x (w : (kid : S.Kid) → Store Z kid) =>
      (fun y => (y.1, update w kid y.2)) <$> onStore Z H C kid (streamed kid) key x (w kid))
    (⟨0, fun _ => [], fun _ _ => none⟩, Store.start Z)
  pure (Outvoted H C cap k m kid (w kid).1.1 msg σ)

/-- **A forgery on a message that fewer than `k` honest holders approved wins the ordinary game,** from the set-up on a KEM and from a dealer, if `k` and the corrupt
holders together do not pass the number of approvers. So each bound on the ordinary game holds for it. -/
def Votes : Prop := ∀ (H : Bytes → Out) (Γ : Profile) (G : Engine Γ) (S : Suite Γ G) (Z : Paging S) (P : SeedEngine.Setup.Setting)
    (T : Serves S.E Z.top.short P) (F : P.Dg → Z.top.short.Fn) (C : Finset G.H) (cap k : ℕ), k + #C ≤ Γ.approvers →
  (∀ (W : P.Wiring) (D : Hedging W) (A : Attacker Z P (Two (Wire.Ans (W := W)) (Derive.Ans D))),
    hedged D ((above T S.X (filling Z.fill₀) F (outvoting H C cap k A)).via (reorder D)) ≤ onKem H C cap false T F D A) ∧
  ∀ (D : Dealing P) (A : Attacker Z P (Dealing.Post.Ans (D := D))),
    dealtFresh D (above T S.X (filling Z.fill₀) F (outvoting H C cap k A)) ≤ onDealer H C cap false T F D A
end ExactSeeds.SlotBatch.Joined.Specified
