import Graupel.KeySeed.StatementQuantum
import Graupel.Moves.Quantum.Statement.Claim
import Graupel.Statement.StrongCorollaries
/-! # Across resharing, with calls in superposition: the reductions are quantum programs with counted calls

Each reduction to the hash, to a lattice problem or to key-only forgery is one layer around the adversary, and a named quantum
program stands for its run, as in Adaptive.Quantum.Statement.Solvers. The reduction to the hash of Moves/Statement/Players logs
each call of the PRF, so the layer collider takes its place here. It has the same chance and logs no call of the adversary. Each
solver of IND-CCA is the quantum program of Adaptive/Tables for one slot, and the term on capsules is defined on its shadow. All
programs may call private random oracles in superposition, so each term is an advantage beside random oracles on unboundedly
many points.

Lean counts calls, and no gates, time or memory. The work that Adaptive.Quantum.Statement.Solvers and Moves.Statement.Costs list
lies outside the counts here too, with the additions below. The figures are those at the caps and at 2 ^ 64 moves, counted by
hand from the code as written.
* To answer a call of the PRF in superposition, each solver but collider searches the log of the key stores, up to 2 ^ 80
  entries. That is 2 ^ 208 tests at 2 ^ 128 calls. It passes the price of ML-DSA-65 for a quantum solver, about 2 ^ 164, from
  2 ^ 84 calls on. The solvers below front also read the pads and gate values that front keeps (under 2 ^ 77 entries and 2 ^ 89 values) and
  the records of runs (2 ^ 52 values). All this takes memory with addresses in superposition.
* At each request to corrupt, also at a repeated one that is refused, front walks the log and looks up each shown pad and gate
  value among the kept ones. As written this is up to 2 ^ 154 tests for each request, and 2 ^ 217 at 2 ^ 63 of them. An adversary
  loses nothing if it drops the repeats, and then it is 2 ^ 183 if 127 machines fall in each of 2 ^ 22 committees. The walk of
  imitate over all lists of commitments is that for one committee, 2 ^ 189 to 2 ^ 200 tests. The reduction to the hash and the
  solvers of IND-CCA test all pairs of hashed inputs before each call of a store, about 2 ^ 218 tests. This work is cubic in the
  moves and passes 2 ^ 164 from about 2 ^ 46 moves on. So from there on the terms have content only for a form that indexes all
  records, which no claim writes.
* The bound sums over two solvers of IND-CCA for each slot, which is 2 ^ 41 solvers for two committees of 128 with the cap of
  2 ^ 32 requests on each. Each of them plays the whole game. At the start it makes a key pair for each place and a capsule for
  each slot, and it compares all pairs of capsules
  (2 ^ 61 capsules and 2 ^ 122 pairs if 2 ^ 22 committees have the cap 2 ^ 32). Before each layer it measures whether a call holds a hidden secret.
  As written, this test and the answer search all slots (2 ^ 40) and the noted inputs (2 ^ 42), and an answer may run the
  encapsulation in superposition. The functions of kem may be any functions, and their hashes are no oracles.
* Each solver below front makes up to 2 ^ 100 classical oracle calls, and the key-only forger calls the hash 2 ^ 93 times. To do
  without its private oracles, a solver needs a quantum-secure PRF, which no claim prices.
* In the usual model a solver below front makes 4 q calls in 4 d layers. No claim writes the programs for slots in that model.
* After the ideal key generation, the reduction to the hash, the solvers of IND-CCA and the two solvers on the table draw from the
  sampler that the adversary names. It is a law here and no program, so these terms have content only where it is code.

FromStandard has the limits of that claim for one committee. SelfTargetMSIS is the form with two calls of the hash, and the
library's quantum step to the published form would add 2 ^ (-56) or more to its advantage at 2 ^ 100 calls. LWE modulo 769 is no usual instance.
The terms on the hash, ML-KEM, the opening key, circular security and the lock stay. -/
noncomputable section
namespace Graupel.Reshare.Moves.Steady
open Classical Finset Function Common Common.Threshold Graupel.Falls Graupel.Proof
open Common (Layer Nothing)
open Graupel.Adaptive (After.toCore After.toInner After.toStatic After.toBlocks After.toLock After.toForger)
open Graupel.Adaptive.After (Drift)
open Graupel.Proof.Solver (Lifts capped served)
open Graupel.Tamper.Release (Answered Opens Clear)
variable {S : Source} (D : Drift S) {E : Evaluator} {L : Line} {kem : Kem} (F : Prims E L kem.CT) (rel : Bool)

namespace Solver
/-- The stores with real keys. A look reads the PRF and logs nothing. -/
def real {Q α β : Type} {R : Q → Type} (fin : α → Vault L kem → β) :
    Layer (Seat L → kem.EK) (Hatch.Reply (L := L) (kem := kem)) α Unit R β :=
  let P := Moves.real F fin
  { P with host := fun | .inl x, v => P.host x v | .inr z, v => (·, v) <$> call (Sum.inr z) }
variable (S) in
/-- The reduction to the hash of Moves/Statement/Players, over these stores. -/
def collider : Layer (Table × (Seat L → kem.EK)) (Replies F S) (Bytes × Sig) Unit Nothing (Option (Hashed E L × Hashed E L)) :=
  (players F S (fun _ _ _ _ _ => True) (fun _ => true) (fun _ g => pure (twins F g.trace.hashed)) none).comp
    (real F fun o v => o.or (twins F (records v.log)))
variable (S) in
/-- The chain down to the game with one ideal signer, then with a uniform table, then on fresh blocks. -/
def central := ((front F S).comp (Wide.Steady.imitate L S F.base)).comp (Sums.Steady.toSign L E S)
def tableless := (central S F).comp (After.toCore D)
def freshBlocks := (tableless D F).comp (After.toInner D)
/-- The solvers of the generator and for lock secret m, and the key-only forger. -/
def generator := (tableless D F).comp (After.toBlocks rel D)
def lock (m : Fin 5) := ((freshBlocks D F).comp (After.toLock rel D)).comp (Adaptive.Centre.reduction (Sign.setup caps engine) m)
def forger := ((freshBlocks D F).comp (After.toStatic D)).comp (After.toForger rel D)
/-- The solvers of ring-LWE under the opening key and of circular security, after the dealer and after the ideal key generation. -/
def Dealt.opening := (central dealer F).comp (Adaptive.After.Dealt.toOpening rel)
def Dealt.circular := (central dealer F).comp (Adaptive.After.Dealt.toCircular rel)
def Ideal.opening := (central ideal F).comp (Adaptive.After.Ideal.toOpening rel)
def Ideal.circular := (central ideal F).comp (Adaptive.After.Ideal.toCircular rel)
/-- The solver of IND-CCA for the slot e, on the way there or back. It is a quantum program on the registers of B. -/
def slot (σ : Seeded kem) (n : L.Place → ℕ) (back : Bool) (B : QuantumAdversary F S) (e : Slot L n) :=
  Adaptive.Tables.Box.solver (player σ n back F S (players F S (fun _ _ _ _ _ => True) (fun _ => true) (fun _ _ => pure ()) ())
    (fun z => call (Adaptive.Tables.Box.Call.other (Sum.inr z))) (fun _ _ => ()) B) e
/-- ML-KEM as a problem of Common/Hardness, beside the random oracles of the stores and of the players. -/
def problem (kem : Kem) (L : Line) : Common.Kem (Beside L kem) Beside.Ans Key :=
  ⟨kem.EK, kem.DK, kem.CT, sample kem.keygen, fun ek => kem.encaps ek <$> sample (unif Key), fun dk c => pure (kem.decaps dk c)⟩
set_option exponentiation.threshold 500 in
/-- The layers and the programs for slots give the advantages that the bounds name. -/
def Names : Prop := ∀ (E : Evaluator) (L : Line) (kem : Kem) (F : Prims E L kem.CT) rel,
  (∀ S (D : Drift S) (A : Adversary F S), let C := Steady.central F A
    advCollision F A = collision F ((collider S F).run A ()) ∧
    Adaptive.After.advGenerator rel D C = advantage Graupel.generator ((generator D F rel).run A ()) ∧
    Adaptive.After.advLock rel D C = ∑ m, advantage lockLwe ((lock D F rel m).run A ()) ∧
    Adaptive.After.advForgery rel D C = World.rom.nma65 true ((forger D F rel).run A)) ∧
  (∀ S (B : QuantumAdversary F S) σ n back, advSlots σ n back F S B = ∑ e, (problem kem L).cca (.random (laws Spot.law Oracles.dist))
    fun i => (∃ b, · = .found b) <$> aside (fun _ => unif Key) ((slot F σ n back B e).shadow i)) ∧
  (∀ A : Adversary F dealer, Adaptive.After.Dealt.table rel (Steady.central F A) =
    advantage openingLwe ((Dealt.opening F rel).run A ()) + advantage Graupel.circular ((Dealt.circular F rel).run A ())) ∧
  ∀ A : Adversary F ideal, Adaptive.After.Ideal.table rel (Steady.central F A) =
    advantage IdealKeygen.openingLwe ((Ideal.opening F rel).run A ()) + advantage IdealKeygen.circular ((Ideal.circular F rel).run A ())
/-- The cap on a reduction's own classical oracle calls, those of its private oracles among them, for M moves. -/
def own (M : ℕ) : ℕ := 2 ^ 36 * (M + 1)
variable {F} (B : QuantumAdversary F S) (q d h M : ℕ)
/-- A named quantum program plays the layer P. It makes at most k oracle calls for each call in superposition, own M + k h
classical oracle calls, and m classical calls to its problem. The mark o says whether calls to the problem count as oracle calls. -/
def Row {I Q α : Type} {R : Q → Type} (P : Layer (Table × (Seat L → kem.EK)) (Replies F S) (Bytes × Sig) I R α) (o : Bool) (k m : ℕ) : Prop :=
  ∀ a, Lifts P (fun _ => o) B a k q d (own M + k * h) m
/-- The program for each slot makes q calls in superposition in d layers, each one call of a random oracle. On every branch it
makes at most h + 2 ^ 17 (M + 1) classical calls, of which at most 256 times the sum of all n r ask to open a capsule. -/
def Slots (n : L.Place → ℕ) : Prop := ∀ σ back e, let P := slot F σ n back B e
  P.Meets (fun _ => false) (Law.Plain (Sum.elim Sum.isLeft fun _ => true) · 1) q d 0 ∧
  Proof.Solver.Asks P (fun _ => true) (h + 2 ^ 17 * (M + 1)) ∧ Proof.Solver.Asks P (onBelow Sum.isRight) (256 * ∑ r, n r)
set_option exponentiation.threshold 500 in
/-- Each reduction is such a program, at all counts. The forger's problem answers the hash of FIPS 204. Of the forger's two
calls, at most one goes to that hash, and its own steps call the hash at most 2 ^ 29 (M + 1) times. The further solvers of MLWE,
SelfTargetMSIS and LWE have the counts of the forger and of the generator's solver. -/
def Lifted : Prop := ∀ (E : Evaluator) (L : Line) (kem : Kem) (F : Prims E L kem.CT) rel q d h M n u,
  (∀ S (D : Drift S) (B : QuantumAdversary F S), Capped F B q d h M n u →
    Row B q d h M (collider S F) false 1 0 ∧ Slots B q d h M n ∧ Row B q d h M (generator D F rel) false 2 (2 ^ 64) ∧
    (∀ m, Row B q d h M (lock D F rel m) false 2 (2 ^ 60 * 768 * 64)) ∧ Row B q d h M (forger D F rel) true 2 0 ∧
    (∀ a n m, (capped (served (forger D F rel) B) (fun _ => true) a n m).Meets (fun _ => false)
      (Law.Calls (onBelow fun _ => true) · 1) q d 0) ∧
    (forger D F rel).Own (isOracle F) (onBelow fun _ => true) B.shadow (2 ^ 29 * (M + 1)) ∧
    Standard.Solved (forger D F rel) (generator D F rel) B q d (own M + 2 * h)) ∧
  (∀ B : QuantumAdversary F dealer, Capped F B q d h M n u →
    Row B q d h M (Dealt.opening F rel) false 2 1 ∧ Row B q d h M (Dealt.circular F rel) false 2 1) ∧
  ∀ B : QuantumAdversary F ideal, Capped F B q d h M n u →
    Row B q d h M (Ideal.opening F rel) false 2 1 ∧ Row B q d h M (Ideal.circular F rel) false 2 1
set_option exponentiation.threshold 500 in
/-- The answers of each layer's oracles have a one-to-one code in a finite group, so the counts in the usual model apply. -/
def Coded : Prop := ∀ (E : Evaluator) (L : Line) (kem : Kem) (F : Prims E L kem.CT) rel,
  let Row {S : Source} {I Q α : Type} {R : Q → Type} (P : Layer (Table × (Seat L → kem.EK)) (Replies F S) (Bytes × Sig) I R α) (o : Bool) : Prop :=
    KeySeed.Coded (Two R P.V) (Proof.Solver.oracles fun _ => o)
  (∀ S (D : Drift S), Row (collider S F) false ∧ Row (generator D F rel) false ∧ (∀ m, Row (lock D F rel m) false) ∧
    Row (forger D F rel) true ∧ Row ((forger D F rel).comp Standard.toMlwe) true ∧ Row ((forger D F rel).comp Standard.toStmsis) true ∧
    ∀ r, Row ((generator D F rel).comp (Standard.toLwe r)) false) ∧
  Row (Dealt.opening F rel) false ∧ Row (Dealt.circular F rel) false ∧ Row (Ideal.opening F rel) false ∧ Row (Ideal.circular F rel) false
end Solver
variable (x : Generator.Blocks.Teller → ℝ) (y : Ladder.KeyOnly .rom → ℝ)
/-- The five bounds, with x in place of the generator's term and y in place of the forger's chance. -/
def BoundsWith {S : Source} (D : Drift S) (table : Bool → Adaptive.After.Caller S → ℝ) (Correct : Evaluator → ℝ → Prop) : Prop :=
  ∀ (E : Evaluator) (L : Line) (kem : Kem) (σ : Seeded kem) (F : Prims E L kem.CT) (B : QuantumAdversary F S) ε δ γ q d h M n u,
  Sized L → 0 ≤ ε → Correct E ε → kem.Fails δ → kem.Spread γ → Capped F B q d h M n u →
  8 * (q + (h + 2 ^ 10 * ∑ r, n r)) * (d + 1) < 2 ^ 256 → M ≤ 2 ^ 200 → let A := B.shadow
  let limit (rel : Bool) (ε : ℝ) := bound (d * q + Adaptive.calls (q + h) M) ε (advCollision F A) (beside F σ n u B q d h)
    (under F σ n u B δ γ q d h M) (table rel (central F A) + x ((Solver.generator D F rel).run A ()) + Adaptive.After.advLock rel D (central F A))
    ((if rel then 2 ^ (1.21 : ℝ) else 1) * y ((Solver.forger D F rel).run A))
  forge F S .opened A ≤ limit false ε ∧ forge F S .answered A ≤ limit true ε ∧ forgeBy F S Answered A ≤ limit true ε ∧
    forgeBy F S Opens A ≤ limit true ε ∧ forgeBy F S Clear A ≤ limit true (2 * ε)
/-- After both sources, the generator's term stays or gives way to LWE, and key-only forgery stays or gives way to MLWE and
SelfTargetMSIS. -/
def FromStandard : Prop := ∀ x ∈ generatorTerms, ∀ y ∈ keyTerms,
  BoundsWith x y Adaptive.After.dealt Adaptive.After.Dealt.table Tamper.Correct ∧
  BoundsWith x y Adaptive.After.drawn Adaptive.After.Ideal.table IdealKeygen.Correct
end Graupel.Reshare.Moves.Steady
