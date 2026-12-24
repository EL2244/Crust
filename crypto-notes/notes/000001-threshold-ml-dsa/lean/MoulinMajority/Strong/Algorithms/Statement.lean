import MoulinMajority.Strong.Bytes.Statement
import MoulinMajority.Algorithms.Statement
/-! # Named circuits for the solvers of strong unforgeability on bytes

The bounds of `Strong/Bytes` name a key-only forger, a solver for MSIS and a solver against ML-KEM. Each has the distribution of the run of written layers, which is a named circuit around a quantum
adversary with four oracle calls for each of the adversary's. The second ending of the bounds, from the forger to MLWE and
SelfTargetMSIS, has no circuit here and stays at the shadow.

Calls are counted and work is not, data lie in quantum-accessible memory, and a quantum-secure pseudorandom function must stand for
the private oracles, as the header of `Algorithms/Statement.lean` says. The steps that need care there need it here too, and its caps on data, light simulator and counted forms do not apply.
The forger and the solver for
MSIS draw streams for all pairs of parties, which no cap bounds, and streams for stated dithers with no sampler. No cap on their data is
claimed. Their count is a product of loose caps: 2^140 calls at 2^90 messages, and three in the last step for each attempt that the cap allows. By the linear rule of security/margins.md, a heuristic, that count alone gives the terms of one key about 2^-43 in gates, 2^-36 at the core-SVP estimates and 2^-20 at the quantum ones.
Over 2^23 keys these are 2^-20, 2^-13 and void. At 2^72 messages each figure is 18 bits lower, and the last is 2^-15 (code/calc/terms/moulin_strong.py).

The solver against ML-KEM, for many keys and for one, runs the verdict on the whole list, at four calls a signature. Its count holds around adversaries that name
at most `n` signatures on all branches, also on those of no chance, and the bounds put no cap on lists. The verdict also counts the
releases on the message, which is written as a search over maps and is a look-up unless two nonces are equal. `KemQueries` and `OneKemKeyQueries` bound the
encapsulations and decapsulations. The bounds name the solver for many keys. The step to one key costs one term for each ciphertext and
host, and these bounds cap neither.
The bounds by marks (`Strong/Marks/Bytes`) name the same forger and solver for MSIS. Their solver against ML-KEM recomputes the
picks of all opened runs, and it is not covered. -/
noncomputable section
namespace MoulinMajority.Strong.OnBytes
open Common Moulin.Proof MoulinMajority.UniformRelay MoulinMajority.Algorithms
variable {G : Setup} {α β I' Q' T : Type} {R' : Q' → Type} (k : Kit G)

/-- The solver F over ideal channels, which is the run of L, behind the wire and the relay. Its last step makes e further calls. -/
def Behind (L : Layer Unit (Move.Reply (G := G)) (ℕ × Many) I' R' β) (F : Adversary G (ℕ × Many) → I' → Prog Q' R' β) (data : L.σ → T)
    (fits : T → Prop) (e : ℕ) : Prop := let U := (UniformRelay.reducer k _).comp L
  (∀ A i, Quantum.Same (F (reduced (k := k) A) i) (U.run A i)) ∧ ∃ ans, Hop.Growing U ByteMove.isOra (fun _ => true) U.run
    (fun s => ((ByteMove.storeData s.1.2.2.1, s.1.2.2.2), data s.2)) (fun _ d => fits d.2) ans kinds 2 (fun N => 2 ^ 50 * (N + 2) + e) 4
/-- The solver against ML-KEM that the bounds name. -/
def kemSolver (last : α → State G → Box.X Bool) (A : ByteAdversary G α) := (ManyKeys.toMany k).run ((safe k false).run ((above k last).run A))
/-- The verdict on the first n signatures. -/
def winsUpTo (n : ℕ) (o : ℕ × Many) : State G → Box.X Bool := wins false (o.1, o.2.1, o.2.2.take n)
def SolversNamed : Prop := ∀ (G : Setup) (k : Kit G), k.Ok → let C := G.caps; let w := 3 * (C.opens + 1)
  (∀ κ, Behind k ((simulator G).comp (MoulinMajority.Strong.Ideal.forging C κ)) (fun A => MoulinMajority.Strong.forger C (inner G κ A))
      (fun s => ((), (), (s.2.2.1.1, s.2.2.1.2.1), s.2.2.2.set)) (fun d => {y | d.2.2.2 y ≠ none}.encard ≤ C.opens) w ∧
    Behind k ((simulator G).comp (MoulinMajority.Strong.Ideal.twinning C κ)) (fun A => twin C (inner G κ A))
      (fun s => ((), (), (s.2.2.1.1, s.2.2.1.2.1), s.2.2.2.2.set)) (fun d => d.2.2.2 = fun _ => none) w) ∧
  (∀ n, let last := winsUpTo n
    (∀ A, (∀ i, Leaves (·.2.2.length ≤ n) (A i)) → (above k (wins false)).run A = (above k last).run A) ∧
    (∃ ans, Hop.Growing ((above k last).comp ((safe k false).comp (ManyKeys.toMany k))) ByteMove.isOra (fun _ => false) (kemSolver k last) (fun _ => ())
      (fun _ _ => True) ans kinds 2 (fun N => 2 ^ 40 * (N + 2) + 4 * n) 4) ∧
    ∀ m h, ∃ ans, Hop.Growing ((above k last).comp ((safe k false).comp (toKem k m h))) ByteMove.isOra (fun _ => false)
      (fun A => (toKem k m h).run ((safe k false).run ((above k last).run A))) (fun _ => ()) (fun _ _ => True) ans kinds 2
      (fun N => 2 ^ 40 * (N + 2) + 4 * n) 4)
end MoulinMajority.Strong.OnBytes
