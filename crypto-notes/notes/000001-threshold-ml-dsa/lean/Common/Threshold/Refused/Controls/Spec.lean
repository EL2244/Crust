import Common.Threshold.Refused.Witness.SwapSpec
/-! # Refused commands to reshare: controls for the other parts of the two conditions

The toys are those of Witness/Spec, and one more with an ideal resource. In each control one adversary has a stricter
chance above the chance of every adversary in the game as it stands. The goal is to name the two bits while the key
counts as protected. The controls on the swap break one direction of its two equivalences, and the converse directions stay
untested. -/
noncomputable section
namespace Common.Threshold.Refused.Witness
open Classical Finset Function

/-- A model in which a machine may be corrupted only after both machines were told to leave. -/
def late : Model (scheme deaf) := { static deaf with corruptible w _ := ∀ i, ∃ run, w.Started i run leave }
/-- The rule on corruptions reads refused commands. The toy never reshares, and both conditions fail. With nobody corrupt
at the start, two refused commands open the way to one corruption. -/
def NeedsCorruptionRule : Prop := (scheme deaf).NeverReshares none ∧ Fails late ∅ (1 / 2) (1 / 4) ∧ ¬ late.Deaf ∧
  ∃ A, late.adv .closed ∅ (named late).voided A = 1 / 2
/-- The rule on steps of the model gated reads the old committee, while the steps of the toy candid do not. -/
def NeedsDeafRule : Prop := (∀ i run x, (scheme candid).step i run (voided x) = (scheme candid).step i run x) ∧ ¬ gated.Deaf ∧
  (∃ A, gated.adv .closed {false} (named gated).voided A = 1) ∧ ∀ A, gated.adv .closed {false} (named gated) A ≤ 1 / 2
/-- Each machine refuses each input and keeps its state, but at the command to leave it posts its bit on a board. The call
some b posts b, and each call returns what was posted before. -/
abbrev posting : Scheme toy Empty fun _ => Unit := { scheme deaf with
  Shared := Option Bool
  Ask := Option Bool
  Ans _ := Option Bool
  setup := (fun b => ((), fun i => (b i, false), none)) <$> sample (unif (Bool → Bool))
  step _ _ x _ s := if x = .inl leave then .ask (.inr (some s.1)) fun _ => pure ((none, []), s) else pure ((none, []), s)
  ideal _ _ x z := pure (z, x.or z) }
/-- The state of the resource is not kept. Machine false is corrupt. -/
def NeedsSharedKept : Prop := let M : Model posting := .static fun c => c.T - 1
  let win : Goal posting (Bool → Bool) := fun b g => pure (M.Protects g.log true home ∧ ∀ i, b i = (g.state i).1)
  (∀ told, ¬ M.Foretold ⟨none, told⟩ {false}) ∧ (∃ A, M.adv .closed {false} (win.heeded none) A = 1) ∧
    ∀ A, M.adv .closed {false} win A ≤ 1 / 2
end Common.Threshold.Refused.Witness
