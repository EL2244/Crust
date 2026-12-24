import MoulinUnaided.Requests.Statement
/-! # The protocol with lists, where the engine's streams name no reader -/
noncomputable section
namespace MoulinUnaided.Requests.Bare
open Common Common.Threshold Common.Channels Moulin Classical Function MoulinUnaided.Joined
open MoulinUnaided.Lists (τ' rounds' State)
open OneKey (Early)
open Moulin.Engine (Crs Top)
open EngineWire (Limits Handle)
variable (Q : Caps) {Z : Members} {C : Finset ℕ} {R : ℕ} (T : Tools (Z.setup C R)) (L : Limits) (n : ℕ) {α : Type}
def onStore : (x : Top (rest Q Z C R).face ⊕ Handle (Z.setup C R) × Early (Z.setup C R)) → Store Z C R → Prog (OneKey.Ora (Z.setup C R)) (OneKey.Ora.Ans _)
    (Two (Top.Reply _) (fun _ => (Octets 32 × Engine.Dealt) × EngineWire.Pad) x × Store Z C R)
  | .inl x, w => OneKey.inner (around Q Z C R x w)
  | .inr y, w => .ask (.inr y) fun r => .ret (r, w)
/-- The same protocol, where the engine's streams are left open. -/
@[reducible] def opened : Protocol τ' (OneKey.Ora (Z.setup C R)) (OneKey.Ora.Ans _) rounds' where
  In := In ⊕ Lists.Reply
  Out := Option (ℕ × LateSeed × (Fin 21 → Fq))
  State := State × Set ℕ
  Shared := (Crs (Z.setup C R) × EngineWire.Whole T.engine) × Store Z C R
  Ask := Want Q T.engine
  Ans := Want.Ans Q T.engine
  setup := do pure ((), fun _ => ((.init, fun _ => none), ∅), (← EngineWire.constants, .init), (.empty, fun _ _ => False), [])
  card _ i := i
  coins := .pure ()
  step i k x c m := ((closed Q T L n).step i k x c m).via fun
    | .inl (.inl z) => .ask (.inl (.inl (.inl z))) .ret | .inl (.inr y) => .ask (.inl (.inr y)) .ret | .inr y => .ask (.inr y) .ret
  ideal bad c
    | .fetch sid t new, z => (fun r => (r.1, z.1, (r.2.1, z.2.1.2), z.2.2)) <$> OneKey.inner ((protocol Q).ideal bad c (.fetch sid t new) (z.2.1.1, 0))
    | .live sid l, z => pure ((∃ i ∈ c, ¬ bad i) ∧ ∀ a ∈ l, z.2.1.2 sid a, z)
    | .crs, z => pure (z.1.1, z)
    | .engine y, z => if isBase Q T.engine y then pure (none, z) else (fun r => (some r.1.1, (z.1.1, r.1.2), r.2)) <$>
        (EngineWire.lines T.wider (rules n) L z.1.1 y z.1.2).serve (onStore Q) z.2
  verify p k m s := OneKey.inner ((protocol Q).verify p k m s)
def board : Model (opened Q T L n).onBoard :=
  { Model.static fun c => c.T - 1 with
    allows w _ _ x := {y : ℕ × Slot | ∃ h S msg l, y.2 ∈ l ∧ let c : Command τ' := .sign ⟨h, S, msg, .inr (y.1, l)⟩
      x = .inl c ∨ ∃ i n, w.Started i n c}.encard ≤ Q.attempts }
variable {Q T L n}
/-- The same move. No move of the adversary reads a stream. -/
def up : (x : Move (Real (closed Q T L n) T.suite)) → Prog (Move (Real (opened Q T L n) T.suite)) Move.Reply x.Reply
  | .oracle z => .ask (.oracle (.inl z)) .ret
  | .step i k x => .ask (.step i k x) .ret
  | .corrupt _ => pure none
  | .ideal c x => .ask (.ideal c x) .ret
def lifted (A : Adversary (Real (closed Q T L n) T.suite) α) : Adversary (Real (opened Q T L n) T.suite) α := fun w => (A w).via up
/-- A goal of the game that reads the log alone. -/
def logged (win : Goal (opened Q T L n).onBoard α) : LogGoal (opened Q T L n) α :=
  onLog win (fun _ => ((.init, fun _ => none), ∅), ((⟨0, 0, 0, 0, 0, 0, 0⟩, .init), (.empty, fun _ _ => False), []), .init _)
end MoulinUnaided.Requests.Bare
