import Refine.Pingo.Statement
import Refine.Pingo.Proof.Wire
import Refine.Pingo.Proof.Squares
import Refine.Pingo.Proof.OneToOne
import Refine.Pingo.Proof.Steps
import Refine.Pingo.Proof.Rules
import Refine.Pingo.Proof.Draws
import Refine.Pingo.Proof.Draws.Joined
import Refine.Pingo.Proof.Engine
import Refine.Pingo.Proof.Engine.Glue
import Refine.Pingo.Proof.Steering.Own
import Refine.Pingo.Proof.Steering.Combine
/-! # The tops of the tie of pingo -/
namespace Refine.Pingo
theorem field : Arithmetic := arithmetic
theorem wire : Encodings ∧ OneToOne := ⟨encodings, oneToOne⟩
theorem tables : Numbers ∧ Scans := ⟨⟨derives, tabled, seats⟩, scans⟩
theorem hashing : Naming :=
  ⟨fun hw => hashes (laws hw) hw, fun hw => commits (laws hw) hw, fun hw => trees (laws hw) hw, shifts, lengths⟩
theorem folding_tie : Folded := ⟨fun hw => folds_spec (laws hw) hw, fun hw => checks (laws hw) hw, maps⟩
theorem sharing : Streams ∧ Sharing := ⟨fun hw => streams (laws hw) hw, fun hw => masked (laws hw) hw, fun hw => makes (laws hw) hw⟩
theorem scores : Scoring := scoring
theorem draws : Drawing := drawing
theorem proving : Proving := ⟨fills, fun hw => proves (laws hw) hw, fun hw => locks (laws hw) hw, views⟩
theorem session : Refines := refines
theorem ownDraws : Joined := joined_draws
theorem engine : Engines ∧ AsModel ∧ Towers := ⟨Eng.engines, Eng.asModel, Eng.towers⟩
theorem engineOwn : Owns ∧ EngineApart ∧ SameCells := ⟨Eng.owns, Eng.engineApart, Eng.sameCells⟩
theorem codeOwns : CodeOwns := Eng.codeOwns
theorem ownEngine : OwnEngine := Eng.ownEngine
theorem steering : Steers := steers
theorem rotating : Twists ∧ AsKept := ⟨twists, asKept⟩
theorem ownSteering : OwnRest := ownRest
theorem combining : Combines := St.combines
theorem rules : Once := once
end Refine.Pingo
