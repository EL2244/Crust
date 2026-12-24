import Gyre.Reshare.Statement
/-! # A resharing delivers -/
noncomputable section
namespace Gyre.Reshare
open Common Classical Finset
open Gyre.Engine (Setup Party View Members Coins Suite)

/-- At the end of any run with the circuit `Γ`, but for luck: if `2 f + 1` honest members of a fit committee have sent the shares of a
resharing at one transcript, then the move `receive` on their shares stores a share at each honest newcomer and replies `[1]`. `Keeps` says that
the share is right when the new committee is fit too. -/
def Delivers (Γ : Suite) : Prop := ∀ (p : Setup) H E (𝒜 : Adversary p) (qG a : ℕ), Bounded 𝒜 qG a → (World.plain H E).Pr (do
    let ω ← sample (unif (Coins p))
    let host := answer (Q := Empty) (R := fun _ => Unit) (σ := Unit) Γ H E (fun _ _ _ _ _ v z => pure (v, z)) ω
    let (_, s, _) ← aside Ask.law (𝒜.serve host (⟨[], [], [], [], []⟩, ()))
    pure (∃ (old : Name p) (new : Committee p) (r : ℕ) (M : Members p) (V : View p) (J : Finset (Party p)) (j : Party p),
      let sid : Sid p := (⟨.reshare old new, r⟩, M)
      sid.1.Ok ∧ old.Fit ∧ #J = 2 * old.com.f + 1 ∧ (∀ i ∈ J, (i, sid, .shares V []) ∈ s.said) ∧ j ∈ new.members \ p.C ∧
      ¬ ∃ x, host (.receive j sid V J fun _ => []) (s, ()) =
        pure ([1], { s with disk := s.disk ++ [(j, .moved old new r M V, x)] }, ()))) ≤ (qG + p.T * a) * luck p
/-- The same among false givers. But for luck, each honest newcomer has one share `x` that the move `receive` stores for each set `J` of old
members with `2 f + 1` or more honest ones, all of which have sent, and for all vectors `v` of the corrupt ones. -/
def DeliversAmong (Γ : Suite) : Prop := ∀ (p : Setup) H E (𝒜 : Adversary p) (qG a : ℕ), Bounded 𝒜 qG a → (World.plain H E).Pr (do
    let ω ← sample (unif (Coins p))
    let host := answer (Q := Empty) (R := fun _ => Unit) (σ := Unit) Γ H E (fun _ _ _ _ _ v z => pure (v, z)) ω
    let (_, s, _) ← aside Ask.law (𝒜.serve host (⟨[], [], [], [], []⟩, ()))
    pure (∃ (old : Name p) (new : Committee p) (r : ℕ) (M : Members p) (V : View p) (j : Party p),
      let sid : Sid p := (⟨.reshare old new, r⟩, M)
      sid.1.Ok ∧ old.Fit ∧ j ∈ new.members \ p.C ∧ ¬ ∃ x, ∀ J ⊆ old.com.members, 2 * old.com.f + 1 ≤ #(J \ p.C) →
        (∀ i ∈ J \ p.C, (i, sid, .shares V []) ∈ s.said) → ∀ v, host (.receive j sid V J v) (s, ()) =
          pure ([1], { s with disk := s.disk ++ [(j, .moved old new r M V, x)] }, ()))) ≤ (qG + p.T * a) * luck p
end Gyre.Reshare
