import MoulinUnaided.Proof.Box.CalmBaseLines
open Moulin Moulin.Proof
noncomputable section
namespace MoulinUnaided.Box.Calm
open Classical Finset Function Shared.Games Common MoulinUnaided.Box.Wit
variable {G : Setup} {s : State G} {r of ρ : ℕ} {rid : Dig} {f : Party G → Option First} {k : Pair}
  {qm : Proof.Quotient} {ω : Fin 4 → Fin 3 → Fp} {W : Mv ℤ}

structure Born (s : State G) (r of ρ : ℕ) (rid : Dig) (f : Party G → Option First) (k : Pair) (qm : Proof.Quotient)
    (ω : Fin 4 → Fin 3 → Fp) (W : Mv ℤ) : Prop where
  run : s.runs[r]? = some (.keygen of ρ rid)
  rows : ∃ mb d dw z te, MoveShared (G.on ρ) z (modP k).1 mb ω ∧ TeeShared (G.on ρ) te (G.cls ρ).row k qm ∧
    (∀ j ∈ G.on ρ \ G.C, s.place r j = ⟨[], .made (z j) (te j)⟩) ∧ sums f 0 = .sums d dw (((modP k).1, spread mb) - lift W)
  heldP : ∃ tk, OnCurve ρ (whole (G.cls ρ).row k tk) fun j => (s.held r j).1
  heldQ : Curved ρ W fun j => (s.held r j).2

end MoulinUnaided.Box.Calm
