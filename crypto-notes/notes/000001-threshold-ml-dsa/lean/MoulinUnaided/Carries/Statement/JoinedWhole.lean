import MoulinUnaided.Carries.Statement.EngineWhole
import MoulinUnaided.Statement.JoinedWhole
/-! # `MoulinUnaided.Statement.JoinedWhole`, read on the engine with carries

Each definition is the one of that file without the last letter `C`. Its model, ideal parts and limits are stated there, and those
of carries in `MoulinUnaided.Carries.Statement`. A name in a comment means the copy where there is one. Only the claims below are
repeated. This file has no claim. -/
noncomputable section
namespace MoulinUnaided.JoinedWhole
open Common Common.Threshold Common.Channels Moulin Classical Function MoulinUnaided.Joined
open Moulin.Engine (Crs Top Face Rules)
open EngineWire (Limits Wider naming compileParts drawingParts)
open IdealSigner (Oracle)
variable (Q : Caps) {Z : Members} {C : Finset ℕ} {R : ℕ} (Γ : EngineWire.Suite (Z.setup C R)) (Φ : Wider Γ) (L : Limits) (n : ℕ)

variable {Q Γ} (A : Attacker Q Γ)

section
variable {G : Engine.Setup} {F : Face G}
/-- The network under a uniform key for each handle. -/
def networkC {Γ : EngineWire.Suite G} (Φ : Wider Γ) (L : Limits) (ρ : Rules G) (s : Crs G) (y : EngineWire.Move F Γ ⊕ EngineWire.Small Γ)
    (w : Net Γ) : Prog (Top F) (Top.Reply F) (EngineWire.Asking F Γ y × Net Γ) :=
  (fun r => (r.1.1, r.1.2, r.2)) <$> (EngineWire.linesC Φ ρ L s y w.1).serve (underKeys Φ.F) w.2
end
variable (Q Γ)
variable {Γ}
/-- The protocol of `JoinedWire` with this network as its resource. -/
@[reducible] def joinedC : Protocol τ Oracle Oracle.Answer rounds where
  In := In
  Out := Option (ℕ × LateSeed × (Fin 21 → Fq))
  State := Machine × Set ℕ
  Shared := (Crs (Z.setup C R) × Net Γ) × Store Z C R
  Ask := Want Q Γ
  Ans := Want.Ans Q Γ
  setup := do pure ((), fun _ => (.init, ∅), (← EngineWire.constants, fresh Γ), (.empty, fun _ _ => False), [])
  card _ i := i
  coins := .pure ()
  step i k x _ m := if x.isRight ∧ k ∉ m.2 then pure ((none, []), m) else do
    if ← (asked x).elim (pure True) fun y => .ask (.inl (.inr (.live y.1 y.2))) .ret then
      (fun r => (r.1, r.2, insert k m.2)) <$> (m.1.step i k x).via (pass Q Γ)
    else pure ((none, []), m)
  ideal bad c
    | .fetch sid t new, z => (fun r => (r.1, z.1, (r.2.1, z.2.1.2), z.2.2)) <$> (protocol Q).ideal bad c (.fetch sid t new) (z.2.1.1, 0)
    | .live sid a, z => pure ((∃ i ∈ c, ¬ bad i) ∧ z.2.1.2 sid a, z)
    | .crs, z => pure (z.1.1, z)
    | .engine y, z => if isBase Q Γ y then pure (none, z) else (fun r => (some r.1.1, (z.1.1, r.1.2), r.2)) <$>
        (networkC Φ L (rules n) z.1.1 y z.1.2).serve (around Q Z C R) z.2
  verify := (protocol Q).verify
end MoulinUnaided.JoinedWhole
