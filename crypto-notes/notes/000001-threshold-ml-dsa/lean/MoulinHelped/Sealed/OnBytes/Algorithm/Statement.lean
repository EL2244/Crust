import MoulinHelped.Sealed.OnBytes.Statement
import MoulinHelped.Model.Solvers
import Common.Hops.Statement.Growing
/-! # The solvers for the sealed game of helped Moulin on bytes as quantum algorithms

The forger of the bounds in `OnBytes/Statement` is the run of one layer: the relay, the reduction and the key-only forger. So is the finder of keys.
The routine of the layer answers a call of an oracle by at most two calls. Around each adversary with capped calls the solver is a named circuit with
four calls in four layers for each call in superposition and two calls for each classical one, under each one-to-one code of the answers in a finite group
(`Common/Hops/Statement/Reduction`, `Growing`). Under a code that does not write the bits of H in one factor of the group, the standard oracle for H costs a
further factor 2 by hand. The count does not tell calls of H from private calls, so the term for key-only forgery is to be read at four calls of H for each
call in superposition, where the reduction in proofs/resets-moulin-majority.md adds none. `ForgerInBound` and `FinderInBound` say that the terms of the quantum bounds are the advantages of
these circuits, over each simulator, with K = M steps. In the second the classical step that signs with a found key follows the circuit, and its calls are not counted. The bound from key recovery has no
such step.

The limits of `Sealed/Algorithm/Statement` hold here too: quantum-accessible memory with an index, exact draws, private random oracles that no lemma
trades for a standard assumption, and no count of memory or work. The set-up and the maps `level` and `name` are free code inside the solver. The routine finds
the point that an input names by a choice, which is a parse where keys differ (`InputsApart`). The steps cut tasks and requests into parts by another choice, and the routine sets
a value into a private string, for a stream under a run key or a pad by a pass over its words. No claim gives code for these steps.

*Figures by hand.* The lists, the 2^98 steps for dithers and the own calls, about 2^79.8 at 128 machines and 2^59 steps, are as in that file. Three figures change. A call on the
spare table reads all streams of a pair twice, so a call costs up to 2^23.3 blocks of 256 bytes. The work for the calls of the adversary then passes 2^98 blocks from 2^74.7 calls on,
and is 2^151.3 blocks, about 2^162 bit operations, at 2^128 calls, where the term for key-only forgery says little. This price counts both runs of a circuit:
classical calls cost half, and 2^149.4 blocks without the spare table. Without quantum-accessible memory the scan loses 70 bits on a call
for a stream, and about 80 against a call that reads one block. The private strings of the relay have all byte strings as points, and tags on values that no echo sends
have vectors of any length, so a trade for functions of limited independence needs a cut on lengths first. It would then cost about 2^160 products at 2^59 steps, and 2^260 at
2^128 calls, by a polynomial. -/
noncomputable section
namespace MoulinHelped.Sealed.OnBytes
open MoulinMajority
open Common Common.Threshold
open MoulinHelped.Sessions (types Room Mac)

/-- The types of the answers of all oracles. -/
def kinds : List Type := KeyOnly.kinds ++ [Dig, Mac, Mark, Bind, Stream, PairStreams, Fin 64 → Dig, Eight, Lane]
/-- The solver's own calls for M steps. The set-up costs its calls and 4,522 for each of its moves, once, with four more such charges for the first and
last steps. A step costs 260 for each machine, 68,888 more, and 4,522 for each of at most 388 moves in the game. -/
def calls (G : Setup) (n₀ M₀ M : ℕ) : ℕ := n₀ + 4522 * (M₀ + 4) + (260 * G.n + 68888 + 4522 * 388) * M
/-- The forger around the relay and the reduction is an algorithm. -/
def ForgerIsAlgorithm : Prop := ∀ (G : Setup) (V : Type) (N : Setting G V) n₀ M₀ S₀ M κ, G.Ok → Room N.form.driver n₀ M₀ S₀ M →
  ∃ ans, Hop.Growing ((relay N _).comp ((unlayer N.form).comp (KeyOnly.forgingProbed G false κ))) Threshold.Move.isOracle (fun _ => true)
    (fun A => forgerProbed G κ ((unlayer N.form).run ((relay N _).run A)))
    (fun s => ((), (s.2.1.1.pads, s.2.1.1.left, s.2.1.2), (), (), (s.2.2.2.2.1.1, s.2.2.2.2.1.2.1), s.2.2.2.2.2.set))
    (fun _ d => Moulin.Proof.Chain.Written G.caps d.2.2.2.2.2) ans kinds 2 (calls G n₀ M₀) 4
/-- The same for the forger over the light simulator, which has the same advantage (`Light`). -/
def LightForgerIsAlgorithm : Prop := ∀ (G : Setup) (V : Type) (N : Setting G V) n₀ M₀ S₀ M κ, G.Ok → Room N.form.driver n₀ M₀ S₀ M →
  ∃ ans, Hop.Growing ((relay N _).comp ((unlayer N.form).comp (Probed.lightForging G false κ))) Threshold.Move.isOracle (fun _ => true)
    (fun A => (Probed.lightForging G false κ).run ((unlayer N.form).run ((relay N _).run A)))
    (fun s => ((), (s.2.1.1.pads, s.2.1.1.left, s.2.1.2), (), (), (s.2.2.2.2.1.1, s.2.2.2.2.1.2.1), s.2.2.2.2.2.set))
    (fun _ d => Moulin.Proof.Chain.Written G.caps d.2.2.2.2.2) ans kinds 2 (calls G n₀ M₀) 4
/-- The same for the finder of keys around an adversary that names a secret, over each of the two simulators (`SecretLight`). -/
def SolversAreAlgorithms : Prop := ∀ (G : Setup) (V : Type) (N : Setting G V) n₀ M₀ S₀ M κ, G.Ok → Room N.form.driver n₀ M₀ S₀ M →
  (∃ ans, Hop.Growing ((relay N _).comp ((exposing N.form).comp (Probed.finding G true κ))) Threshold.Move.isOracle (fun _ => true)
    (fun A => KeyOnly.finder G.caps (KeyOnly.innerProbed G true κ ((exposing N.form).run ((relay N _).run A))))
    (fun s => ((), (s.2.1.1.pads, s.2.1.1.left, s.2.1.2), (), (), (s.2.2.2.2.1.1, s.2.2.2.2.1.2.1), s.2.2.2.2.2.set))
    (fun _ d => Moulin.Proof.Chain.Written G.caps d.2.2.2.2.2) ans kinds 2 (calls G n₀ M₀) 4) ∧
  ∃ ans, Hop.Growing ((relay N _).comp ((exposing N.form).comp (Probed.lightFinding G true κ))) Threshold.Move.isOracle (fun _ => true)
    (fun A => (Probed.lightFinding G true κ).run ((exposing N.form).run ((relay N _).run A)))
    (fun s => ((), (s.2.1.1.pads, s.2.1.1.left, s.2.1.2), (), (), (s.2.2.2.2.1.1, s.2.2.2.2.1.2.1), s.2.2.2.2.2.set))
    (fun _ d => Moulin.Proof.Chain.Written G.caps d.2.2.2.2.2) ans kinds 2 (calls G n₀ M₀) 4
/-- The solver F has a named circuit over the layer L around A, under some code of the answers and under each one-to-one code. It is an algorithm with four
calls in four layers for each call of A in superposition and n classical calls, and its run meets P. -/
def Circuit {I Q α I' α' : Type} {R : Q → Type} (L : Common.Layer I R α I' (fun _ : Bytes => Out) α') (A : Quantum.Attacker I Q R α) (q d n : ℕ)
    (F : I' → Prog Bytes (fun _ => Out) α') (P : (I' → Prog Bytes (fun _ => Out) α') → Prop) : Prop :=
  let Under (W : Type) [Fintype W] [AddCommGroup W] (code : (β : Type) → β → W) (side : (z : L.Z) → L.V z → W) : Prop := ∀ b,
    let C := Hop.general L (fun _ => true) A b n 2 (Hop.codes (fun _ => code Out) side)
    Hop.Algorithm L.ν (fun _ => true) code side (2 * 2 * q) (2 * 2 * d) n F C ∧ P fun i => aside L.ν (C.shadow i)
  (∃ (W : Type) (_ : Fintype W) (_ : AddCommGroup W), ∃ code side, Under W code side) ∧
  ∀ (W : Type) [Fintype W] [AddCommGroup W] code side, Function.Injective (code Out) → (∀ z, Function.Injective (side z)) → Under W code side
/-- The term of `BytesUnforgeableQuantum` is the advantage of the named circuit, over each of the two simulators. -/
def ForgerInBound : Prop := ∀ (G : Setup) (V : Type) (N : Setting G V) n₀ M₀ S₀ M κ
  (A : Quantum.Attacker _ (Threshold.Move (onBytes N)) Threshold.Move.Reply (Forgery (types G V))) q d h K, G.Ok → Room N.form.driver n₀ M₀ S₀ M →
  Sends Threshold.Move.isOracle A.shadow K → A.Caps Threshold.Move.isOracle 1 q d h →
  let B := (unlayer N.form).run ((relay N _).run A.shadow); let n := calls G n₀ M₀ K + 2 * h
  let P (C) := World.rom.nma65 true (forgerProbed G κ B) = World.rom.nma65 true C
  Circuit ((relay N _).comp ((unlayer N.form).comp (KeyOnly.forgingProbed G false κ))) A q d n (forgerProbed G κ B) P ∧
  Circuit ((relay N _).comp ((unlayer N.form).comp (Probed.lightForging G false κ))) A q d n ((Probed.lightForging G false κ).run B) P
/-- The term of `BytesSecretQuantum` is the advantage of the finder's named circuit, followed by the classical step that signs, and the term of
`BytesSecretQuantumByFinder` is the advantage of this circuit alone. This holds over each of the two simulators. -/
def FinderInBound : Prop := ∀ (G : Setup) (V : Type) (N : Setting G V) n₀ M₀ S₀ M κ pre
  (A : Quantum.Attacker _ (Threshold.Move (onBytes N)) Threshold.Move.Reply Guess) q d h K, G.Ok → Room N.form.driver n₀ M₀ S₀ M →
  Sends Threshold.Move.isOracle A.shadow K → A.Caps Threshold.Move.isOracle 1 q d h →
  let B := (exposing N.form).run ((relay N _).run A.shadow); let n := calls G n₀ M₀ K + 2 * h
  let P (C) := resigned G B pre κ = World.rom.nma65 true (Common.KeyOnly.signWith .rom pre (2 ^ 17) fun k => C (k.1.2, k.2)) + 1 / 2 ^ 171 ∧
    KeyOnly.recover (KeyOnly.finder G.caps (KeyOnly.innerProbed G true κ B)) = KeyOnly.recover C
  Circuit ((relay N _).comp ((exposing N.form).comp (Probed.finding G true κ))) A q d n (KeyOnly.finder G.caps (KeyOnly.innerProbed G true κ B)) P ∧
  Circuit ((relay N _).comp ((exposing N.form).comp (Probed.lightFinding G true κ))) A q d n ((Probed.lightFinding G true κ).run B) P
/-- Where the keys of the committee differ, an input of Hash, XOF or PRF names one point at most. -/
def InputsApart : Prop := ∀ (G : Setup) (V : Type) (N : Setting G V), G.Ok → N.Apart → ∀ (a a' : Atom G) f, a.input N = some f → a'.input N = some f → a = a'
end MoulinHelped.Sealed.OnBytes
