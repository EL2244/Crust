import MoulinHelped.Sealed.OnBytes.ChosenMoves.Statement
/-! # The sealed game of helped Moulin on bytes with chosen keys and resharing: corrupt and forked parties, counted together

The bounds of `ChosenMoves/Statement` ask that each session of all keys keeps a good party: a signer in a batch, and any party in a key generation or a resharing. Let f be the bound on
corrupt parties of a committee. The budget is met if at most e honest signers fork in each batch, at most e' honest members in each key generation, and at most e honest old or e' honest new
parties in each resharing, where f + e is below the threshold and f + e' below the number of members. Helpers count for nothing, and at f = T - 1 a batch bears no fork. The counts range over
all sessions of all keys, and a copy that only drops is a fork once it and another process have taken that step under one identifier. No witness has a fork. -/
noncomputable section
namespace MoulinHelped.Sealed.OnBytes.ChosenMoves.Making
open MoulinMajority Common Common.Threshold

/-- A forgery or a right secret with forks that the committees bear lies within the budget. -/
def Borne : Prop := ∀ (G : Setup) (K : MoulinHelped.Kem) (e e' : ℕ → ℕ), G.Ok → Bears G e e' →
  (∀ A, reach K (fun (f : Claim) g => do
    pure ((← (layered (wire K G)).verify g.log.pub (f.1.rho, high f.1.t) f.2.1 f.2.2) ∧ Stored g.log f.1 ∧ ¬ Excused g.log f.1 f.2.1 ∧ Forked g.log e e' ∧ Capped g.log)) A ≤
      reach (G := G) K forged A) ∧
  ∀ A, reach K (fun a g => do pure ((← found a g) ∧ Forked g.log e e' ∧ Capped g.log)) A ≤ reach (G := G) K (RealKem.exposed (wire K G)) A
/-- Each set-up bears T - 1 - f forked signers of a batch or old parties of a resharing, and f forked members of a key generation or new parties of a resharing. -/
def Bearable : Prop := ∀ G : Setup, G.Ok → Bears G (fun ρ => G.threshold ρ - 1 - G.f ρ) G.f
end MoulinHelped.Sealed.OnBytes.ChosenMoves.Making
