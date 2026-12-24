import Fips204.Statement.Sizes
import Common.Ladder.Statement.StockRules
import Quantum.Lift.Statement.Lift
import Quantum.Lift.Statement.Gains
/-! # The standard's ML-DSA-65 from the lattice problems, against quantum forgers

This is FromLattices for a forger that calls H in superposition. It joins three steps. The standard's own key generation,
hedged signer and verifier on bytes are no easier to forge than the signer on ideal draws (DerivedBackQuantum). A simulator
replaces that signer, on the matrices that ExpandA gives under G (Common.Ladder.ChosenMessageRules). A forgery under the key
alone then solves MLWE or SelfTargetMSIS (Common.Ladder.KeyOnlyForgery), and a second signature on a signed message solves MSIS.

Each solver is a quantum algorithm that is written out here. It runs the forger's own circuit once. The games split an answer of
H into its first 256 and its last 768 bytes, so one call of the forger is a routine of two calls. Such a routine becomes four
queries in four layers: two compute the answers, and two erase them. So a solver's depth times queries is 16 d q. Queries and
layers are counted, and gates, time and memory are not. The routine looks its point up in the list of at most N points that
the simulator has written, once for each of the four queries and once to add its value. That is about 5 q N comparisons in
all, unless the list lies in a memory that can be read in superposition.

The scope is that of Derived: Sign_internal and Verify_internal on messages M' of whole bytes, hedged signing, one key, loops
bounded by b, and H a random function with answers of 1,024 bytes. Requests and the forgery are classical. The three problems
are on ExpandA's matrices under G, so they are assumptions on G too, and so are the terms irregular and matrixFails
(TypicalExpand bounds their mean over a random G). All three solvers call both random oracles. MLWE and MSIS read neither, and
SelfTargetMSIS reads the first alone, so a solver that is not given them needs a quantum-secure PRF in their place. That step
is not part of the claim.

SelfTargetMSIS has the form with the verifier's two calls of H, and no figure here carries over to the published form with one
oracle. The step to that form (Quantum.OneOracleQuantum) is proved for uniform matrices alone. It costs a strong quantum PRP and
D/2^156 + D^2/2^397 + D^3/2^383. At the counts of the circuit below, D = 8 q + (L + 2) N + 2 h + 5. That is over 2^-83 at
q = h = N = 2^64 and an admitted L, over 2^-57 at q = 2^96, and void at q = 2^125 or h = 2^127. With a PRF for the second oracle
D could fall to 2 q + (L + 2) N + h + 5, which is void from q = 2^127 or h = 2^128. -/
set_option autoImplicit false
noncomputable section
namespace Fips204
open Common Common.Ladder Quantum Function

namespace Solver
variable {J β : Type} (L : ℕ)
/-- The answers of the two oracles of world G b: the first 256 and the last 768 bytes of an answer of H. -/
abbrev Halves : Bytes ⊕ Bytes → Type := Two (fun _ => Out) fun _ => Tail
/-- A query adds its answer to one half of a register of 1,024 bytes. -/
def coded : (x : Bytes ⊕ Bytes) → Halves x → Out × Tail
  | .inl _, o => (o, 0)
  | .inr _, t => (0, t)
/-- A key of the ideal game: the seed, its matrix and all of t. -/
abbrev Key := (Rho × Mat) × Vec 6 Fq
/-- Classical code around a forger of the ideal game, with input J and output β. -/
abbrev Around (J β : Type) := Code Key IdealReplies (Bytes × Sig) J Halves β
/-- The code takes a key from first, and answers the forger by the simulator of Common.Ladder, with at most L attempts for a
request. It ends with last, which reads the forgery, the key and the points that the simulator wrote. -/
def simulating (first : J → Prog _ Halves Key) (last : Bytes × Sig → Key × Written → Prog _ Halves β) : Around J β :=
  ⟨Key × Written, fun j => (fun k => (k, k, [])) <$> first j,
    fun x s => (fun r => (r.1, s.1, r.2)) <$> simHost tails L s.1 x s.2, last⟩
/-- For MLWE: take the challenge as the key, and accept if the forgery verifies. -/
def mlwe : Around Key Prop := simulating L pure fun r s =>
  Common.accepts (World.romWith tails).hash 55 (.of s.1.1 s.1.2) r.1 r.2
/-- For SelfTargetMSIS: take the target as the key, and read μ, w₁ and z off the forgery. -/
def stmsis : Around Key World.Target := simulating L pure fun r s => do
  let (mu, w1, _) ← recompute (World.romWith tails).hash (.of s.1.1 s.1.2) r.1 r.2
  pure (mu, w1, r.2.z)
/-- For MSIS: make a key, and subtract the signature that was written at the forgery's point. -/
def msis : Around (Rho × Mat) (Vec 5 Fq × Vec 6 Fq) :=
  simulating L (fun a => do pure (a, image a.2 (← sample Stock.key))) fun r s => do
    let (mu, w1, _) ← recompute (overlay tails s.2) (.of s.1.1 s.1.2) r.1 r.2
    let x := r.2.z - ((s.2.lookup (mu ++ Common.w1Encode w1)).elim r.2.z fun e => e.2.z)
    pure (x, -s.1.1.2.app x)
/-- The quantum algorithm that the code c makes of a forger 𝒜 of the standard. It is toIdealQ inside c, cut with the output
stop where a branch would pass n classical calls, and with its routines of two calls unrolled into single queries. -/
def circuit (c : Around J β) (stop : β) (n : ℕ) (full : Bool) (𝒜 : RealAttacker) : Attacker J (Bytes ⊕ Bytes) Halves β :=
  (((toIdealQ full 𝒜).inside c).trimmed (fun _ => true) stop n).unrolled (fun _ => true) coded 2
/-- The circuit is an algorithm of the usual model with q queries in d layers and n classical queries. On tables it acts as the
code c around the shadow of toIdealQ, so the cut at n calls does not change the output. -/
def Runs (c : Around J β) (stop : β) (n : ℕ) (full : Bool) (𝒜 : RealAttacker) (q d : ℕ) : Prop :=
  (circuit c stop n full 𝒜).Usual (fun _ => true) coded q d n ∧
  ∀ j, SameOnTables (fun _ => true) (c.run (toIdealQ full 𝒜).shadow j) ((circuit c stop n full 𝒜).shadow j)
end Solver

/-- The bound on forgery, where p bounds the solvers' success. stockBound pays for the simulator, at the gains of a forger whose
calls are each answered by two calls. The outer step in root form pays for the derived values and for an irregular matrix. The
ruling terms are 2 √(d q / 2^256) outside the root, and (h + N^2) / 2^256 and the two terms on G under it. A collision of μ
costs about 216 d q^2 / 2^512 where q is far above the classical calls 2 h + (2 L + 3) N, for L = b.tries, and more elsewhere: 2^-247 at q = d = N = 2^64 and h = 2^128. -/
def quantumBound (G : Bytes → ℕ → Fin 256) (b : Bound) (q d h N : ℕ) (p : ℝ) : ℝ :=
  grow (outer q d N) (inner G b q d h N + irregular G b) (stockBound ((sharp q d h).under (2 * ·) 0) b.tries N p)

open Solver in
/-- **The internal functions of ML-DSA-65 on bytes, against quantum forgers.** The forger makes at most q calls of H in
superposition in d layers, h classical calls of H and N requests, and it sees t₀ if full holds. The three solvers are
algorithms of the usual model, with 4 q queries in 4 d layers and at most (L + 2) N + 2 h + 4 classical queries for
L = b.tries. Their classical code is that of the reductions of Common.Ladder, which FromLattices names too. -/
def FromLatticesQuantum : Prop := ∀ (full : Bool) (G : Bytes → ℕ → Fin 256) (b : Bound) (q d h N : ℕ) (𝒜 : RealAttacker),
  b.ball ≤ 256 → b.bounded ≤ 1024 → b.tries ≤ 13107 → Counts 𝒜 1 q d h N →
  let W := world G b; let L := b.tries; let n := (L + 2) * N + 2 * h
  (Runs (mlwe L) False (n + 4) full 𝒜 (4 * q) (4 * d) ∧ Runs (stmsis L) ([], 0, 0) (n + 3) full 𝒜 (4 * q) (4 * d) ∧
    Runs (msis L) 0 (n + 3) full 𝒜 (4 * q) (4 * d)) ∧
  (∀ F, (mlwe L).run F = uncurry (toMlwe _ true 55 (toKeyOnly tails L F)) ∧
    (stmsis L).run F = uncurry (toStmsis _ true (toKeyOnly tails L F)) ∧ (msis L).run F = toMsisStrong tails Stock.key L F) ∧
  let p := W.mlwe65 (curry (circuit (mlwe L) False (n + 4) full 𝒜).shadow) +
    W.stmsis65 (curry (circuit (stmsis L) ([], 0, 0) (n + 3) full 𝒜).shadow)
  0 ≤ p ∧ realChance false full G b 𝒜.shadow ≤ quantumBound G b q d h N p ∧
  realChance true full G b 𝒜.shadow ≤ quantumBound G b q d h N (p + W.msis65 (circuit (msis L) 0 (n + 3) full 𝒜).shadow)

/-- **The size of the loss in success.** Take an admitted bound and N ≤ 2^64. Let M bound d q, q and h, with
2^128 ≤ M ≤ 2^240, so that s = M / 2^256 is the chance of M guesses at 32 secret bytes. The lower limit covers N^2, and the
upper one keeps the term for collisions under s. Let P be the solvers' success p plus the two terms on G. The bound is then at
most 2 P + 2^-124 and (1 + 2^-10) P + 2^-115 at M = 2^128, and 2 P + 2^-60 and (1 + 2^-10) P + 2^-51 at M = 2^192. The second
form is the tighter one where it matters. A challenge has 225 bits (Table 1 of FIPS 204), and Grover's search for a guessed
challenge solves SelfTargetMSIS. So p cannot be assumed much under d q / 2^225, which is 2^-97 and 2^-33 at d q = M. That floor
is the usual estimate, and is not proved here. The solvers' own cost is the forger's times the factors above. The bound grows
with p, and it is void from d q = 2^254 on whatever p is, since Grover's search then nears the seed. -/
def QuantumBoundSize : Prop := ∀ (G : Bytes → ℕ → Fin 256) (b : Bound) (q d h N : ℕ) (p : ℝ),
  let y := quantumBound G b q d h N p
  (∀ M : ℕ, b.Admitted → N ≤ 2 ^ 64 → 2 ^ 128 ≤ M → M ≤ 2 ^ 240 → d * q ≤ M → q ≤ M → h ≤ M → 0 ≤ p →
    let P := p + irregular G b + matrixFails G b; let s : ℝ := M / 2 ^ 256
    √y ≤ √(P + 3 * s) + (2 + 1 / 2 ^ 90) * √(d * q / 2 ^ 256) + 1 / 2 ^ 200 ∧
    y ≤ 2 * P + 2 ^ 4 * s ∧ y ≤ (1 + 1 / 2 ^ 10) * P + 2 ^ 13 * s) ∧
  (∀ p', p ≤ p' → y ≤ quantumBound G b q d h N p') ∧ (2 ^ 254 ≤ d * q → 1 ≤ y)
end Fips204
