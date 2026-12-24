import MoulinHelped.Sealed.Secret
import MoulinHelped.Model.Solvers
import Common.Hops.Statement.Growing
/-! # The solvers for the sealed layer as quantum algorithms

The forger of the bounds in `Sealed/Statement` is the run of one layer, and so is the finder of keys inside the forger of
`Sealed/Secret`. The routine of the layer answers a call of an oracle by a value from its data or by one call. The bounds range over all
adversaries with capped calls, and around each the solver is a named circuit with two calls in two layers for each of the adversary's,
under some one-to-one code of the answers (`Common/Hops/Statement/Reduction`, `Growing`). This code need not be the standard one for H, and a
change of code costs a further factor 2 by hand. The clause with one call for each of the adversary's asks for one group that codes the
answers of all oracles, so it does not cover an adversary whose register holds an answer of H alone. `ForgerInBound` and `FinderInBound` say that
the terms of the quantum bounds are the advantages of these circuits, over each simulator. In the second the classical step that signs with a found key
follows the circuit, and its calls are not counted. The bound from key recovery has no such step.

*Private oracles.* They are uniform on the listed types. Their points hold vectors with no bound on length, so they are uncountably many.
A keyed function on bytes and a borrowing from H need a code of the points in bytes, and a function of limited independence needs finitely
many points. So no lemma of `Quantum` trades them for a standard assumption as they stand, and the circuits are not forgers beside H alone. The proof in proofs/resets-moulin-majority.md
takes coded points and independent functions, with no further assumption. A keyed function would be an assumption with a term of its own,
which no bound has: a key of 256 bits costs about w^2 / 2^256 at w steps (`Quantum/Lift/Statement/Prf`), so 2^-60 at 2^98 steps, above all other
terms, and 1 at 2^128 steps. It is due for each key, unless the exchange is made once at the layer. One answer of up
to 2^28 bytes, or 670 MB for a pair, counts as one call. The latter takes over 2^21 answers of H, and each slot of the circuits has a
register of over 2^32 qubits. By hand, the work for the calls of the adversary passes 2^98 blocks of 256 bytes from 2^76 calls on, and is 2^150 at 2^128 calls. The steps also compare such
vectors, so the solvers are algorithms only against values of finite length, around classical adversaries too.

*Memory.* The data are the streams that open seals, the tags that have left, the names with their seeds and the values set under them,
and the data of the solver over ideal channels. The routine reads these lists at the called point, which needs quantum-accessible memory
with an index. The one condition on data caps the points of H that the solver has written, and no claim bounds the lists. One entry is up
to eight streams of 2^25 bytes or all streams of a pair, and an ended run stores two such entries for each machine. By hand, one strategy
brings the lists to about 2^95 bytes at 128 machines and 2^59 steps, and a bound step by step gives 2^103. Without such memory each call
scans its list, up to 2^98 bits for a call on streams and 2^81 bits for a call of H, a loss of up to 60 bits on calls of H and of 66 or more on streams.

*Work.* Calls are counted, and work is not: that of the layer, of the set-up, of the code of messages, of the map `level` and of the exact draws
of the solver below. The set-up, the code and this map are free code inside the solver, so their work adds to the adversary's, and a set-up
that searches for a key meets the premises. The draws are Gaussians at real centres and a coin with a real bias, for which the counted code
on bytes (`MoulinHelped/Counted`) has a term and these bounds have none. One step draws streams that give a stated dither, uniformly among all that
do. The counted code has an exact sampler for this distribution (`Counted/Proof/Programs/BackStub`), at about 2^96 steps once and 2^35 for a draw,
which by hand is about 2^98 steps at 2^59 steps of the adversary. It is not joined to these claims. The first simulator draws streams for
all pairs of machines in each session. The light one draws them for the parties of the session, and at each honest party's abort two more
for each machine outside it. A copy and one reply open a session, so at 128 parties and 2^59 steps it draws and keeps over 2^98 pairs of
values. A first step of the layer reads the streams of two pairs for each corrupt machine. No cap bounds the number of machines: at 2^23
committees of 128 parties these reads, and the draws at aborts, pass 2^114 pairs of values, the first simulator draws 2^144, the lists
reach 2^117 bytes and the own calls 2^97. A message of four
rounds or of the deposit reads up to 127 answers of 2^21 pairs on average, about 2^87 pairs in all. The pads of honest pairs stay among the private
oracles, though the proof alone reads them. All these figures are by hand and assume
counters and indexed tables. The code as written scans its lists and keeps processes as nested functions, so its work grows at least with the cube of the steps,
to over 2^172 (`MoulinMajority/Sealed/Adaptive/Algorithm`). At the core-SVP estimates this voids the sum over 2^23 keys at 181.0 bits, and one key at 164.3 bits
with a quantum sieve. This count takes no call. At 2^128 calls the scans alone void one key at 181.0 bits from about 2^48 steps, with private oracles free. At 128
machines and 2^59 steps the solver's own calls are about 2^79.8 beside those for the set-up, which these claims do not cap. -/
noncomputable section
namespace MoulinHelped.Sealed
open MoulinMajority
open Common Common.Threshold
open MoulinHelped.Sessions (types Room Mac)

/-- The types of the answers of all oracles. -/
def kinds : List Type := KeyOnly.kinds ++ [Dig, Mac, Mark, Bind, Stream, PairStreams, Fin 64 → Dig, Eight, Lane]
/-- The solver's own calls for N steps. The set-up costs its calls and 4,522 for each of its moves, once, with four more such
charges for the first and last steps. A step costs 260 for each
machine, 68,878 more, and 4,522 for each of at most 388 moves in the game. -/
def calls (G : Setup) (n₀ M₀ N : ℕ) : ℕ := n₀ + 4522 * (M₀ + 4) + (260 * G.n + 68878 + 4522 * 388) * N
/-- The forger around the reduction is an algorithm. -/
def ForgerIsAlgorithm : Prop := ∀ (G : Setup) (V : Type) (D : Form G V) n₀ M₀ S₀ M κ, G.Ok → Room D.driver n₀ M₀ S₀ M →
  ∃ ans, Hop.Growing ((unlayer D).comp (KeyOnly.forgingProbed G false κ)) Threshold.Move.isOracle (fun _ => true)
    (fun A => forgerProbed G κ ((unlayer D).run A))
    (fun s => ((s.1.1.pads, s.1.1.left, s.1.2), (), (), (s.2.2.2.1.1, s.2.2.2.1.2.1), s.2.2.2.2.set))
    (fun _ d => Moulin.Proof.Chain.Written G.caps d.2.2.2.2) ans kinds 1 (calls G n₀ M₀) 1
/-- The same for the forger over the light simulator, which has the same advantage (`Light`). -/
def LightForgerIsAlgorithm : Prop := ∀ (G : Setup) (V : Type) (D : Form G V) n₀ M₀ S₀ M κ, G.Ok → Room D.driver n₀ M₀ S₀ M →
  ∃ ans, Hop.Growing ((unlayer D).comp (Probed.lightForging G false κ)) Threshold.Move.isOracle (fun _ => true)
    (fun A => (Probed.lightForging G false κ).run ((unlayer D).run A))
    (fun s => ((s.1.1.pads, s.1.1.left, s.1.2), (), (), (s.2.2.2.1.1, s.2.2.2.1.2.1), s.2.2.2.2.set))
    (fun _ d => Moulin.Proof.Chain.Written G.caps d.2.2.2.2) ans kinds 1 (calls G n₀ M₀) 1
/-- The same for the finder of keys around an adversary that names a secret, over each of the two simulators (`SecretLight`). -/
def SolversAreAlgorithms : Prop := ∀ (G : Setup) (V : Type) (D : Form G V) n₀ M₀ S₀ M κ, G.Ok → Room D.driver n₀ M₀ S₀ M →
  (∃ ans, Hop.Growing ((exposing D).comp (Probed.finding G true κ)) Threshold.Move.isOracle (fun _ => true)
    (fun A => KeyOnly.finder G.caps (KeyOnly.innerProbed G true κ ((exposing D).run A)))
    (fun s => ((s.1.1.pads, s.1.1.left, s.1.2), (), (), (s.2.2.2.1.1, s.2.2.2.1.2.1), s.2.2.2.2.set))
    (fun _ d => Moulin.Proof.Chain.Written G.caps d.2.2.2.2) ans kinds 1 (calls G n₀ M₀) 1) ∧
  ∃ ans, Hop.Growing ((exposing D).comp (Probed.lightFinding G true κ)) Threshold.Move.isOracle (fun _ => true)
    (fun A => (Probed.lightFinding G true κ).run ((exposing D).run A))
    (fun s => ((s.1.1.pads, s.1.1.left, s.1.2), (), (), (s.2.2.2.1.1, s.2.2.2.1.2.1), s.2.2.2.2.set))
    (fun _ d => Moulin.Proof.Chain.Written G.caps d.2.2.2.2) ans kinds 1 (calls G n₀ M₀) 1
/-- The solver F has a named circuit over the layer L around A. It is an algorithm with two calls in two layers for each call of A and n calls of
its own, and its run meets P. -/
def Circuit {I Q α I' α' : Type} {R : Q → Type} (L : Common.Layer I R α I' (fun _ : Bytes => Out) α') (A : Quantum.Attacker I Q R α) (q d n : ℕ)
    (F : I' → Prog Bytes (fun _ => Out) α') (P : (I' → Prog Bytes (fun _ => Out) α') → Prop) : Prop :=
  ∃ (W : Type) (_ : Fintype W) (_ : AddCommGroup W) (code : (β : Type) → β → W) (side : (z : L.Z) → L.V z → W), ∀ b,
    let C := Hop.general L (fun _ => true) A b n 1 (Hop.codes (fun _ => code Out) side)
    Hop.Algorithm L.ν (fun _ => true) code side (2 * 1 * q) (2 * 1 * d) n F C ∧ P fun i => aside L.ν (C.shadow i)
/-- The term of `UnforgeableQuantum` is the advantage of the named circuit, over each of the two simulators. -/
def ForgerInBound : Prop := ∀ (G : Setup) (V : Type) (D : Form G V) n₀ M₀ S₀ M κ
  (A : Quantum.Attacker _ (Threshold.Move (layered D)) Threshold.Move.Reply (Forgery (types G V))) q d h N, G.Ok → Room D.driver n₀ M₀ S₀ M →
  Sends Threshold.Move.isOracle A.shadow N → A.Caps Threshold.Move.isOracle 1 q d h → let B := (unlayer D).run A.shadow; let n := calls G n₀ M₀ N + 1 * h
  let P (C) := World.rom.nma65 true (forgerProbed G κ B) = World.rom.nma65 true C
  Circuit ((unlayer D).comp (KeyOnly.forgingProbed G false κ)) A q d n (forgerProbed G κ B) P ∧
  Circuit ((unlayer D).comp (Probed.lightForging G false κ)) A q d n ((Probed.lightForging G false κ).run B) P
/-- The term of `SecretQuantum` is the advantage of the finder's named circuit, followed by the classical step that signs, and the term of
`SecretQuantumByFinder` is the advantage of this circuit alone. This holds over each of the two simulators. -/
def FinderInBound : Prop := ∀ (G : Setup) (V : Type) (D : Form G V) n₀ M₀ S₀ M κ pre
  (A : Quantum.Attacker _ (Threshold.Move (layered D)) Threshold.Move.Reply Guess) q d h N, G.Ok → Room D.driver n₀ M₀ S₀ M →
  Sends Threshold.Move.isOracle A.shadow N → A.Caps Threshold.Move.isOracle 1 q d h → let B := (exposing D).run A.shadow; let n := calls G n₀ M₀ N + 1 * h
  let P (C) := resigned G B pre κ = World.rom.nma65 true (Common.KeyOnly.signWith .rom pre (2 ^ 17) fun k => C (k.1.2, k.2)) + 1 / 2 ^ 171 ∧
    KeyOnly.recover (KeyOnly.finder G.caps (KeyOnly.innerProbed G true κ B)) = KeyOnly.recover C
  Circuit ((exposing D).comp (Probed.finding G true κ)) A q d n (KeyOnly.finder G.caps (KeyOnly.innerProbed G true κ B)) P ∧
  Circuit ((exposing D).comp (Probed.lightFinding G true κ)) A q d n ((Probed.lightFinding G true κ).run B) P
end MoulinHelped.Sealed
