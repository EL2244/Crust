import Refine.MoulinSealedBound.Statement
import MoulinMajority.Sealed.OnBytes.Algorithm.Statement
/-! # The solvers around an attacker on the code as quantum algorithms

The leading term of `UnforgeableQuantum` and of `SecretQuantum`, one for each key inside `loss`, is the advantage of a named circuit. The layer passes each call of the attacker on to
the game on bytes, but for steps with strings of 2^60 bytes or more, which it drops. Then it runs the relay, the reduction and the solver. These claims name no translated call, so
they tie no code and no change of the code can fail them. They meet the bounds at K = M, with `G.Ok` and `Room` from `Fits`.

The counts are four calls in four layers for each call in superposition and two calls for each classical one, where private calls are not told from calls of H. A real call of XOF at the
label of the tie weights is two calls here, so the count is up to eight. All limits of `OnBytes/Algorithm/Statement` hold: quantum-accessible memory, exact draws, private random oracles on infinitely
many points that no lemma trades for a standard assumption, choices in the place of a parse, free code for the set-up, and no count of memory or work. -/
noncomputable section
namespace Refine.MoulinSealedBound
open Common Common.Threshold MoulinMajority MoulinMajority.Sealed.OnBytes
open MoulinMajority.Sessions (types Room)

/-- The term of `UnforgeableQuantum` is the advantage of the named circuit, over each of the two simulators. -/
def ForgerInBound : Prop := ∀ (G : Setup) (V : Type) (N : Setting G V) n₀ M₀ S₀ M κ
  (A : Quantum.Attacker _ (Call G V) Call.Reply (Forgery (types G V))) q d h K, G.Ok → Room N.form.driver n₀ M₀ S₀ M →
  Sends Call.isOra A.shadow K → A.Caps Call.isOra 1 q d h →
  let B := (unlayer N.form).run ((relay N _).run (lifted N A.shadow)); let n := Sealed.OnBytes.calls G n₀ M₀ K + 2 * h
  let P (C) := World.rom.nma65 true (forger G κ B) = World.rom.nma65 true C
  Circuit ((lift N _).comp ((relay N _).comp ((unlayer N.form).comp (KeyOnly.forging G false κ)))) A q d n (forger G κ B) P ∧
  Circuit ((lift N _).comp ((relay N _).comp ((unlayer N.form).comp (LightSimulator.forging G false κ)))) A q d n (lightForger G κ B) P
/-- The term of `SecretQuantum` is the advantage of the finder's named circuit, followed by the classical step that signs, over each of the two simulators. -/
def FinderInBound : Prop := ∀ (G : Setup) (V : Type) (N : Setting G V) n₀ M₀ S₀ M κ pre
  (A : Quantum.Attacker _ (Call G V) Call.Reply Guess) q d h K, G.Ok → Room N.form.driver n₀ M₀ S₀ M →
  Sends Call.isOra A.shadow K → A.Caps Call.isOra 1 q d h →
  let B := (exposing N.form).run ((relay N _).run (lifted N A.shadow)); let n := Sealed.OnBytes.calls G n₀ M₀ K + 2 * h
  let P (C) := resigned G B pre κ = World.rom.nma65 true (Common.KeyOnly.signWith .rom pre (2 ^ 17) fun k => C (k.1.2, k.2)) + 1 / 2 ^ 171
  Circuit ((lift N _).comp ((relay N _).comp ((exposing N.form).comp (KeyOnly.finding G true κ)))) A q d n (KeyOnly.finder G.caps (KeyOnly.inner G true κ B)) P ∧
  Circuit ((lift N _).comp ((relay N _).comp ((exposing N.form).comp (LightSimulator.finding G true κ)))) A q d n ((LightSimulator.finding G true κ).run B) P
end Refine.MoulinSealedBound
