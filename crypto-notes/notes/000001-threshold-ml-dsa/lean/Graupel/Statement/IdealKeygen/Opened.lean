import Graupel.Statement.IdealKeygen.Costs
/-! # Graupel after the ideal key generation: the count at the first online round

Lemma 0 of proofs/graupel-keygen.md has the factor 1 on key-only forgery if opened attempts count. These claims give it in a
coarser form. A message counts as signed once all honest signers of one request have opened their commitments to w on one view
(step W1). So the claims say nothing of a message whose signing all its honest signers began and then stopped. The game, the
premise and the limits are those of Game and Claim, with the five listed differences from KG* of proofs/graupel-keygen.md, and the bounds are those
of Tamper.Claim over the two problems on the table at width 3.2. With all advantages at zero they have the figures of Claim,
which lie about 2 bits above those of Lemma 0 where oracle calls lead (computed). A forgery counts only if the changed table has
short errors, which no party tests, and an evaluator that passes no block meets the premise. The reductions to the PRF, the
hash and the two problems on the table draw from the sampler that the adversary names, so these four terms have content only
where the sampler is code. Lean counts calls, and no gates, time or memory. The work outside the counts is that which Costs
names, and four solvers also keep a record of released messages that they never read. Written has this count with random
functions and seeds from one coin. No claim has it with the real PRF on tied seeds. The protocol of key generation, its hints
on errors, further runs and resharing are not covered. -/
noncomputable section
namespace Graupel.IdealKeygen.Opened
open Classical Finset Function Common Common.Threshold
open Common (Layer)
open Graupel.Proof Graupel.Proof.Two
open Graupel.Proof.Solver (Lifts capped served)
open Graupel.Tamper (Short any late)
variable {E : Evaluator} (F : Primitives E) (T N : ℕ) (C : Finset Party) (A : Adversary F T N)

/-- The chance that A makes its choice and a change that leaves all errors short, and then forges on a message that is not
opened. The game is that of Game, and nothing reads its record of last messages. -/
def forge : ℝ := (Env.random Oracle.dist).Pr do
  let y ← opening F T N C
  let r ← (A y.1).serve (answer F T N C fun _ _ _ _ _ => True) (false, (false, y.2), [])
  (fun forged => r.2.2.1.1 ∧ Short r.2.2.1.2.1 ∧ forged) <$> goal F T N .opened r.1 r.2.2.1.2.2

/-! ## The layers that differ from those of Layers -/
/-- The reduction to the PRF, which returns the verdict at the first online round. -/
def toPrf := let L := Tamper.toPrf F T N C .opened
  drawn L (onBelow Move.isOracle) (refusal F T N) (fun i => (fun y => (hide y.1, (), y.2)) <$> L.first i) fun (c : Choice) _ s =>
    (fun κ => (bodies κ, s.1, κ, fillConfig F T N (bodies κ) s.2.2.1, s.2.2.2)) <$> sample (c.draw s.2.1)
variable (E) in
/-- The layer above the ideal signer, which passes each reported value on as it is. -/
def toSign := relayed (D := Choice) (Tamper.toSign E T N C) (onBelow Up.Held.Call.isOra) any id id
  fun (b : Bodies) s => (s.1, below b s.2.1, s.2.2)
/-- The layer L, whose last step reads the state through f. -/
def reading {I Q α I' Q' α' : Type} {R : Q → Type} {R' : Q' → Type} (L : Layer I R α I' R' α') (f : L.σ → L.σ) :
    Layer I R α I' R' α' := { L with last := fun a s => L.last a (f s) }
/-- The signer's state with its record, where the list of released messages is now the list of all opened ones. -/
def allOpened {κ β σ : Type} (s : (κ × Sign.Tries β × σ) × Release.Freed) : (κ × Sign.Tries β × σ) × Release.Freed :=
  (s.1, { s.2 with freed := s.1.2.1.mus })
/-- The four solvers that play the ideal signer are those of Layers, and their last step reads this list. -/
def toOpening := reading IdealKeygen.toOpening fun s => (s.1, s.2.1, allOpened s.2.2)
def toCircular := reading IdealKeygen.toCircular fun s => (s.1, s.2.1, allOpened s.2.2)
def toBlocks := reading IdealKeygen.toBlocks fun s => (s.1, allOpened s.2)
def toLock := reading IdealKeygen.toLock fun s => (s.1, allOpened s.2)
/-- The forger writes the hash at each opening. It moves the vector that stands for the rounding error of Γ by the coset and
the move. -/
def toForger := late (Graupel.toForger caps engine.toEngine) Sign.Call.isOra any ([], ⟨[], 0, fun _ => false⟩)
  fun (d : Drift) s => pure (true, { s.1 with r := fun k => s.1.r k + (d.1.1 k + d.2.1 k) }, s.2)

/-! ## The terms and the bounds -/
/-- The adversary against one ideal signer, then with a uniform table, and then with fresh blocks. -/
def central := (toSign E T N C).run ((toHeld E T N C).run ((toHanded F T N C).run ((control F T N C).run ((toWide F T N C).run A))))
def tableless := toCore.run (central F T N C A)
def freshBlocks := toInner.run (tableless F T N C A)
/-- The advantage against the PRF, and the chance of a collision of the hash. -/
def outer : ℝ := advantage (prf F) ((toPrf F T N C).run A ()) + collision F ((toCollision F T N C).run A ())
set_option exponentiation.threshold 600 in
/-- The advantages against ring-LWE under the opening key, circular security, the generator and the lock's module-LWE. -/
def machinery : ℝ := advantage openingLwe (toOpening.run (central F T N C A) ()) +
  advantage circular (toCircular.run (central F T N C A) ()) + advantage generator (toBlocks.run (tableless F T N C A) ()) +
  ∑ m, advantage lockLwe ((Lock.reduction (Proof.Sign.setup caps engine) m).run (toLock.run (freshBlocks F T N C A)) ())
/-- Key-only forgery against the stock verifier of ML-DSA-65, with the factor 1. -/
def core : ℝ := World.rom.nma65 true (toForger.run (freshBlocks F T N C A))
/-- The classical bound, for qH calls of oracles and M messages. -/
def Unforgeable : Prop := ∀ (E : Evaluator) (F : Primitives E) (T N : ℕ) (C : Finset Party) (ε : ℝ) (A : Adversary F T N) (qH M : ℕ),
  T ≤ N → N ≤ 128 → #C < T → 0 ≤ ε → Correct E ε →
  (∀ x, Law.Calls (isOracle F T N) (A x) qH ∧ Law.Calls (!isOracle F T N ·) (A x) M) →
  forge F T N C A ≤ bound (calls qH M) ε (outer F T N C A) (machinery F T N C A) (core F T N C A)
/-- The quantum bound, for q calls in superposition in d layers, h classical calls and M messages. -/
def QuantumUnforgeable : Prop := ∀ (E : Evaluator) (F : Primitives E) (T N : ℕ) (C : Finset Party) (ε : ℝ)
  (B : Quantum.Attacker (Given E) (Call F T N) (Reply F T N) (Forgery types)) (q d h M : ℕ), T ≤ N → N ≤ 128 → #C < T → 0 ≤ ε →
  Correct E ε → B.Caps (isOracle F T N) 1 q d h → (∀ x, Law.Calls (!isOracle F T N ·) (B.shadow x) M) → let A : Adversary F T N := B.shadow
  forge F T N C A ≤ quantumBound (d * q + calls (q + h) M) ε (outer F T N C A) (machinery F T N C A) (core F T N C A)
/-- Each forgery at this count is one at the count by answered attempts. -/
def Earlier : Prop := ∀ (E : Evaluator) (F : Primitives E) T N C (A : Adversary F T N),
  forge F T N C A ≤ IdealKeygen.forge F T N C (fun _ _ _ _ _ => True) A

/-! ## The calls of the reductions -/
/-- The counts of Costs, for an adversary with at most qH calls of oracles and M messages. -/
def Costs : Prop := ∀ (E : Evaluator) (F : Primitives E) (T N : ℕ) (C : Finset Party) (A : Adversary F T N) (qH M : ℕ),
  (∀ x, Law.Calls (isOracle F T N) (A x) qH ∧ Law.Calls (!isOracle F T N ·) (A x) M) →
  Asks ((toPrf F T N C).run A ()) (2 ^ 14 * (M + 2)) ∧
  Asks (toOpening.run (central F T N C A) ()) 1 ∧
  Asks (toCircular.run (central F T N C A) ()) 1 ∧
  Asks (toBlocks.run (tableless F T N C A) ()) (2 ^ 64) ∧
  (∀ m, Asks ((Lock.reduction (Sign.setup caps engine) m).run (toLock.run (freshBlocks F T N C A)) ()) (2 ^ 60 * 768 * 64)) ∧
  ∀ x, Asks (toForger.run (freshBlocks F T N C A) x) (qH + 2 ^ 23 * (M + 2))
namespace Solver
/-- The reductions as single layers: down to one ideal signer, to a uniform table and to fresh blocks, and then the solvers. -/
def central := ((((toWide F T N C).comp (control F T N C)).comp (toHanded F T N C)).comp (toHeld E T N C)).comp (toSign E T N C)
def tableless := (central F T N C).comp toCore
def freshBlocks := (tableless F T N C).comp toInner
def opening := (central F T N C).comp toOpening
def circular := (central F T N C).comp toCircular
def generator := (tableless F T N C).comp toBlocks
def lock (m : Fin 5) := ((freshBlocks F T N C).comp toLock).comp (Lock.reduction (Sign.setup caps engine) m)
def forger := (freshBlocks F T N C).comp toForger
set_option exponentiation.threshold 600 in
/-- The layers give the terms that the bounds name. -/
def Named : Prop := ∀ (E : Evaluator) (F : Primitives E) T N C (A : Adversary F T N),
  machinery F T N C A = advantage openingLwe ((opening F T N C).run A ()) +
    advantage IdealKeygen.circular ((circular F T N C).run A ()) + advantage Graupel.generator ((generator F T N C).run A ()) +
    ∑ m, advantage lockLwe ((lock F T N C m).run A ()) ∧
  core F T N C A = World.rom.nma65 true ((forger F T N C).run A)
/-- The counts of each reduction as a quantum program, in the form of the claim of the same name in Costs. -/
def Lifted : Prop := ∀ (E : Evaluator) (F : Primitives E) T N C
  (B : Quantum.Attacker (Given E) (Call F T N) (Reply F T N) (Forgery types)) (q d h M : ℕ),
  B.Caps (isOracle F T N) 1 q d h → (∀ x, Law.Calls (!isOracle F T N ·) (B.shadow x) M) →
  let Row {I Q α : Type} {R : Q → Type} (L : Layer (Given E) (Reply F T N) (Forgery types) I R α) (o : Bool) (k m : ℕ) : Prop :=
    ∀ a, Lifts L (fun _ => o) B a k q d (2 ^ 23 * (M + 2) + k * h) m
  Row (toPrf F T N C) false 1 (2 ^ 14 * (M + 2)) ∧ Row (toCollision F T N C) false 1 0 ∧ Row (opening F T N C) false 2 1 ∧
  Row (circular F T N C) false 2 1 ∧ Row (generator F T N C) false 2 (2 ^ 64) ∧
  (∀ m, Row (lock F T N C m) false 2 (2 ^ 60 * 768 * 64)) ∧ Row (forger F T N C) true 2 0 ∧
  ∀ a n m, (capped (Proof.Solver.served (forger F T N C) B) (fun _ => true) a n m).Meets (fun _ => false)
    (Law.Calls (onBelow fun _ => true) · 1) q d 0
end Solver
end Graupel.IdealKeygen.Opened
