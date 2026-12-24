import MoulinMajority.ReadsOn.Statement
import MoulinMajority.Proof.ShortChallenge.Top
import Fips204.ReadsOn.Proof.Tools
open Common Shared.Gauss MoulinMajority.Clean MoulinMajority.KeyOnly
noncomputable section
namespace MoulinMajority.ReadsOn
open Classical Shared.Games Moulin.Proof Common _root_.ReadsOn
open Common.Hop (tools)

theorem step : Step := by
  intro G A v M hv hM
  obtain ⟨I, i0, hI⟩ := host_real_spends (G := G) (c := hash.isH)
  have last (o) (s : State G) : Law.Calls hash.isH (KeyOnly.stock false false o s) 1024 := Law.calls_map.2 (calls_verdict false o s)
  have own := (tools.owns _ _ _ _ _ _ _ _ (game (KeyOnly.stock false false)) Move.isOra (onSide hash.isH) A M hM).1 I 1024
    ⟨fun _ => i0, fun x s _ hs => spends_lower (hI x s hs), fun o s _ => calls_lowered (last o s.2)⟩
  refine within_gains (Γ := game (KeyOnly.stock false false)) hash (fun x s hx => ?_) hv own le_rfl
  cases x with
  | online y =>
    cases y with
    | ora z => exact ⟨.ask (.inr _) .ret, rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩
    | _ => cases hx
  | _ => cases hx
theorem lead_of (h : MoulinMajority.Unforgeable) : Lead := fun G A n M c =>
  (step G A _ M ((tools.meets _ _ _ _ Move.isOra).1 A n c.2.2.2.1) c.2.2.2.2).mono (add_le_add (h G A n M c) (counted_one _ _).le)
theorem quantum_of (u : MoulinMajority.UnforgeableQuantum) : Quantum := fun G A n d h M a b c e f =>
  (step G _ _ M ((tools.meets _ _ _ _ Move.isOra).2 A n d h e) f).mono (add_le_add (u G A n d h M a b c e f) (max_eq_right (sq_nonneg _)).le)
end MoulinMajority.ReadsOn
