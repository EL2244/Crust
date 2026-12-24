import Pingo.Statement.Completes
import Pingo.Statement.Stock

/-! # Pingo: the premises of an honest run hold for the design

`Statement/Completes` asks that draws are honest and that the shares of each team sum to the key plus a public vector. Exact draws on a
part that passes the key check are honest under each matrix (`ExactDraws`). So a family that is proper in the sense of the claims on
forgery meets the premises on sizes and deals (`ProperDeals`). A proper family may steer by any rules, so the premise that steering sums
the cells of the active signers is left to it. The design with a key of stock pieces meets all premises (`StockDeals`, `StockUnbroken`).
Stock pieces are sized for the row 5 of 5 alone. Keys on a ramp and on a covering have the same claim in `Ramp/Statement` (`RampSigns`,
`CoverSigns`). No claim bounds how often a run signs. -/
noncomputable section
namespace Pingo.Honest
open Classical Finset
open Common Common.Threshold
open Pingo.Coin (Row rows)

/-- **Exact draws are honest**, for each matrix and each part that passes the key check. -/
def ExactDraws : Prop := ∀ (Γ : Family) (A : Mat) (x : Part), Γ.row ∈ rows → Γ.draws = exact Γ.row Γ.tw → Γ.tw.Fit →
  x.Passes Γ.row → Draws (Γ := Γ) A x
/-- **A proper family meets the premises on sizes and deals**, if the coordinator is given the vectors by which the shares of whole
teams pass the key. The half on shares restates this premise, and the half on draws is new. -/
def ProperDeals : Prop := ∀ (Γ : Family) (h : Handed Γ) (deal : PMF (Dealt Γ × Pair)) (J : Job Γ), Γ.Proper ∅ h deal →
  (∀ d ∈ Γ.deal.support, ∀ A : Team Γ, J.off d.2.1 A.1 = h.shares (h.seen d.2) A) → Roomy Γ.row ∧ J.Deals
/-- **So does the design with a key of stock pieces**, with the vector zero, if each group meets each active set and the dealer deals
until all parts pass. -/
def StockDeals : Prop := ∀ (ρ : Row) (h : ρ.T < prime) (tw : Twists) (K : Pieces ρ.N), ρ ∈ rows → tw.Fit →
  (∀ u A, #A = ρ.active → (A ∩ K.holders u).Nonempty) → (∃ d ∈ K.deal.support, AllPass ρ d) →
  let Γ := design ρ h tw Unit ((given K.deal (AllPass ρ)).map Prod.swap)
  Roomy Γ.row ∧ Γ.rules.signers = Γ.row.active ∧ ∀ J : Job Γ, J.off = 0 → J.Deals
/-- **On random oracles an honest run of this design is not broken**, with at most `f` corrupt parties that follow the protocol: it has no
fault, its responses are tied to the key, and each signature of the coordinator is valid. -/
def StockUnbroken : Prop := ∀ (ρ : Row) (h : ρ.T < prime) (tw : Twists) (K : Pieces ρ.N), ρ ∈ rows → tw.Fit →
  (∀ u A, #A = ρ.active → (A ∩ K.holders u).Nonempty) → (∃ d ∈ K.deal.support, AllPass ρ d) →
  let Γ := design ρ h tw Unit ((given K.deal (AllPass ρ)).map Prod.swap)
  ∀ (J : Job Γ) (C : Finset (Party Γ)), J.off = 0 → #C ≤ ρ.f → 0 < J.L.blocks.val * J.L.size → J.L.blocks.val * J.L.size ≤ 2 ^ 16 →
    J.msg.1.length < 256 → (Model.static fun _ => ρ.f : Model (scheme Γ)).adv (rom Γ) C J.broken J.network = 0
end Pingo.Honest
