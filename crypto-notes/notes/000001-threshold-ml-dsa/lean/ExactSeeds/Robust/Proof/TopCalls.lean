import ExactSeeds.Robust.Statement.Standard
import ExactSeeds.Robust.Proof.TopCallsFront
import ExactSeeds.SlotRuns.Proof.TopCostsFront
/-! The calls of the oracle behind a program. -/
noncomputable section
namespace ExactSeeds.Robust.Proof
open Classical Finset Function Common Engine
open SlotRuns.Proof (serve_pays)
open ExactSeeds.Proof.ManyKeys (leaves_any)

theorem oracleCalls : OracleCalls := by
  intro W Γ G ρ α B h n pk h₁ h₂
  unfold through
  refine ((serve_pays (a := 1) (b := Γ.N + G.depth + 4) (I := fun _ => True) (fun x s _ _ => ⟨?_, leaves_any _ fun _ => trivial⟩)
    h₁ h₂ (.none B 0) trivial).mono (le_of_eq (by ring))).map
  refine (front_price (k := fun _ => 1) (b := 1) (d := 1) (fun y => ?_) (fun _ => ?_) (fun _ _ => le_rfl) (fun _ _ => le_rfl)
    (fun x => via_quiet (fun _ => ?_) (W.hash x)) (priced_simulator (k := 1) (fun _ => ?_) (fun _ => ?_) fun _ _ _ => ?_) x s).mono ?_
  iterate 6 first | exact .call_zero rfl _ | exact .call_one _
  rcases x with (_ | _) | x <;> [skip; skip; cases x] <;> simp [price] <;> omega
end ExactSeeds.Robust.Proof
