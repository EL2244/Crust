import Refine.MoulinHelpedSealed.Statement
import MoulinHelped.Sealed.OnBytes.Algorithm.Statement
/-! # The solvers around an attacker on the code of helped Moulin as quantum algorithms

The leading term of `UnforgeableQuantum` and of `SecretQuantum`, one for each key inside `loss`, is the advantage of a named circuit. The layer passes each call of the attacker on to
the game on bytes, but for steps with strings of 2^60 bytes or more, which it drops. Then it runs the relay, the reduction and the solver. The two claims on circuits name no translated call, so
they tie no code and no change of the code can fail them. The third claim is the quantum bound on secrets from key recovery, which needs no step that signs. They meet the bounds at K = M, with `G.Ok` and `Room` from `Fits`.

The counts are four calls in four layers for each call in superposition and two calls for each classical one, where private calls are not told from calls of H. A real call of XOF at the
label of the tie weights is two calls here, so the count is up to eight. All limits of `OnBytes/Algorithm/Statement` hold: quantum-accessible memory, exact draws, private random oracles on infinitely
many points that no lemma trades for a standard assumption, choices in the place of a parse, free code for the set-up, and no count of memory or work. -/
noncomputable section
namespace Refine.MoulinHelpedSealed
open Common Common.Threshold MoulinMajority MoulinHelped MoulinHelped.Sealed.OnBytes
open MoulinHelped.Sessions (types Room)

/-- The term of `UnforgeableQuantum` is the advantage of the named circuit, over each of the two simulators. -/
def ForgerInBound : Prop := ∀ (G : Setup) (V : Type) (N : Setting G V) n₀ M₀ S₀ M κ
  (A : Quantum.Attacker _ (Call G V) Call.Reply (Forgery (types G V))) q d h K, G.Ok → Room N.form.driver n₀ M₀ S₀ M →
  Sends Call.isOra A.shadow K → A.Caps Call.isOra 1 q d h →
  let B := (unlayer N.form).run ((relay N _).run (lifted N A.shadow)); let n := Sealed.OnBytes.calls G n₀ M₀ K + 2 * h
  let P (C) := World.rom.nma65 true (forgerProbed G κ B) = World.rom.nma65 true C
  Circuit ((lift N _).comp ((relay N _).comp ((unlayer N.form).comp (KeyOnly.forgingProbed G false κ)))) A q d n (forgerProbed G κ B) P ∧
  Circuit ((lift N _).comp ((relay N _).comp ((unlayer N.form).comp (Probed.lightForging G false κ)))) A q d n ((Probed.lightForging G false κ).run B) P
/-- The term of `SecretQuantum` is the advantage of the finder's named circuit, followed by the classical step that signs, over each of the two simulators. The advantage of this circuit in key recovery is that of the finder. -/
def FinderInBound : Prop := ∀ (G : Setup) (V : Type) (N : Setting G V) n₀ M₀ S₀ M κ pre
  (A : Quantum.Attacker _ (Call G V) Call.Reply Guess) q d h K, G.Ok → Room N.form.driver n₀ M₀ S₀ M →
  Sends Call.isOra A.shadow K → A.Caps Call.isOra 1 q d h →
  let B := (exposing N.form).run ((relay N _).run (lifted N A.shadow)); let n := Sealed.OnBytes.calls G n₀ M₀ K + 2 * h
  let P (C) := resigned G B pre κ = World.rom.nma65 true (Common.KeyOnly.signWith .rom pre (2 ^ 17) fun k => C (k.1.2, k.2)) + 1 / 2 ^ 171 ∧
    KeyOnly.recover (KeyOnly.finder G.caps (KeyOnly.innerProbed G true κ B)) = KeyOnly.recover C
  Circuit ((lift N _).comp ((relay N _).comp ((exposing N.form).comp (Probed.finding G true κ)))) A q d n (KeyOnly.finder G.caps (KeyOnly.innerProbed G true κ B)) P ∧
  Circuit ((lift N _).comp ((relay N _).comp ((exposing N.form).comp (Probed.lightFinding G true κ)))) A q d n ((Probed.lightFinding G true κ).run B) P
/-- Keys and shares on the code, against calls in superposition, from key recovery by the finder alone. Its term is the advantage of the circuit above with no further step. -/
def SecretQuantumByFinder : Prop := ∀ (G : Setup) (V : Type) (N : Setting G V) K r n₀ M₀ S₀ n d h M
  (A : Quantum.Attacker _ (Call G V) Call.Reply Guess), Suits N → Refine.Helped.Sized K →
  Fits N.form n₀ M₀ S₀ (2 * (n + d + h) + 4 * M) M → A.Caps Call.isOra 1 n d h → Sends Call.isOra A.shadow M →
  let L := moves M₀ M + 2; let v := (Gains.quantum n d h).under (· + 1) (4 * M); let c := n₀ + own G M
  Near (chance N K r found A.shadow) (loss G fun κ => KeyOnly.recover (KeyOnly.finder G.caps (KeyOnly.innerProbed G true κ
    ((exposing N.form).run ((relay N _).run (lifted N A.shadow))))) + v.search 1 (c + 4096 * L) (1 / 2 ^ 512)) (rootTerm v G c M) (addedTerm v G c M₀ M + 1 / 2 ^ 2000)
end Refine.MoulinHelpedSealed
