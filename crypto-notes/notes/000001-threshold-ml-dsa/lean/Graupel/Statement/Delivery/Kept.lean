import Graupel.Statement.Delivery.Attempt
/-! # Graupel: an evaluator whose blocks keep their streams

The reduction to the PRF ends by deciding whether an attempt is lucky, and luck quantifies over the streams of the
attempt's block. A party can keep the streams beside each block, and leave them out of what it hashes. This changes no
message, as the claims below say. The bounds on delivery name the advantage of the reduction that runs the evaluator in
this form. There the state fixes the streams, so a program need not search for them. -/
noncomputable section
namespace Graupel.Luck
open Classical Finset Function Common Common.Threshold Graupel.Control Graupel.Live

/-- The evaluator E, with the streams kept beside each block. -/
def keeping (E : Evaluator) : Evaluator where
  Block := E.Block × Streams
  eval T α := (E.eval T α, α)
  passes b := E.passes b.1
  ctNonce b := E.ctNonce b.1
  ctValue T b := E.ctValue T b.1
  ctReject T b := E.ctReject T b.1
  valueAt i T b := E.valueAt i T b.1
  rejectAt i T b := E.rejectAt i T b.1
  switch := E.switch
  scaled := E.scaled
  scaled_near := E.scaled_near
variable {E : Evaluator}
/-- An input of the hash without the kept streams. -/
def forget : HashInput (keeping E) → HashInput E
  | .sharing pub T N => .sharing pub T N
  | .task handle t => .task handle t
  | .batch tid L coin => .batch tid L coin
  | .block b => .block b.1
  | .blocks sid l => .blocks sid l
  | .bodies view x => .bodies view x
  | .request view I μ => .request view I μ
  | .openers view x => .openers view x
  | .values view x => .values view x
  | .ciphertext ct => .ciphertext ct
  | .half c => .half c
  | .lock h halves => .lock h halves
/-- The same PRF, and the same hash, which ignores the kept streams. -/
def ignoring (F : Primitives E) : Primitives (keeping E) := ⟨fun x => F.hash (forget x), F.prf⟩

/-- Keeping the streams changes neither the test of a block, nor the hypotheses on the evaluator, nor the chance of a
signature. -/
def Unchanged : Prop := ∀ (E : Evaluator) (F : Primitives E),
  (∀ T α, (keeping E).passes ((keeping E).eval T α) ↔ E.passes (E.eval T α)) ∧ (∀ ε, (keeping E).Correct ε ↔ E.Correct ε) ∧
  (∀ P p η, Passing (keeping E) P p η ↔ Passing E P p η) ∧
  ∀ T N C t I msg, delivery (ignoring F) T N C t I msg = delivery F T N C t I msg
/-- The streams over which luck quantifies are those that each signer kept. -/
def Named : Prop := ∀ (E : Evaluator) (s : Scene (keeping E)) j, (s.kept j).block = s.block → s.α = (s.kept j).block.2
def KeptStreams : Prop := Unchanged ∧ Named
end Graupel.Luck
