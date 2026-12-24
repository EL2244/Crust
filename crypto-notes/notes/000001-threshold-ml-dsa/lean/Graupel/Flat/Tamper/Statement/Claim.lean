import Graupel.Flat.Statement.Corollaries
import Graupel.Flat.Tamper.Statement.Layers
/-! # Flat Graupel after a tampered or an ideal key generation: the claims of unforgeability

The bounds are those for a dealt key, in the form that ends in key-only forgery and in the form that takes the step to MLWE first (AsWritten in Flat.Statement.Corollaries).
The model, the caps, the constants and the limits are those of Flat.Statement.Claim. The premise on the evaluator is wider.
It covers each changed table with short errors, and after the ideal key generation each table, Γ and seed values that pass
the tests. An evaluator that passes no block meets it, and no theorem gives ε for the added stages of the circuit. The
choice and the change count as messages.

After the ideal key generation the two problems on the table have errors of width 3.2. The reductions to the PRF, to the
hash and to these two problems draw once from the sampler that the adversary names. This is the counterpart for the flat form of Lemma 0 in
proofs/graupel-keygen.md, in a coarser form, with the differences that Keygen lists. No instance joins a
premise, a signature and a bound with content. Not covered: the protocol of key generation, its hints on errors, seeds from
one coin with random functions, a dealer that uses seeds, resharing, the key file, quantum calls, the strong form and the
count at the opening. Tamper/Seeds treats a seed of the table that depends on ρ, with the real PRF. -/
noncomputable section
namespace Graupel.Flat.Tamper
open Classical Finset Function Common Common.Threshold
set_option exponentiation.threshold 400

/-- The two problems on the table, and the law from which the solver of the second draws a part of the seed values. -/
structure Problems (G : Drawing) where
  opening : Bool → Game Unit (fun _ : Unit => openingRows.R × openingRows.R) Bool
  circular : Bool → Game Unit (fun _ : Unit => circularRows.R × circularRows.R) Bool
  rests : G.X → PMF (Fin 3 → Parts)
/-- The problems of the claim for a dealt key. -/
def wide : Problems dealt := ⟨openingLwe, circular, fun _ => seedRest⟩
/-- The problems at width 3.2. -/
def narrow : Problems ideal := ⟨IdealKeygen.openingLwe, IdealKeygen.circular, IdealKeygen.Choice.seeds⟩

/-! ## The reductions
Each is a chain of layers around the adversary, which it runs once. -/
variable {G : Drawing} (P : Problems G) {E : Evaluator} (F : Primitives E) (T N : ℕ) (C : Finset Party)
  (A : Keygen.Adversary G F T N)
/-- The adversary against one ideal signer, then with a uniform table, and then with fresh blocks. -/
def central := (toSigner G E T C caps F.name).run ((toSums G F C).run ((toSteps G F T N C).run A))
def tableless := (toCore G).run (central F T N C A)
def freshBlocks := toInner.run (tableless F T N C A)
/-- The chance of a collision of the hash, and the same with the advantage against the PRF. -/
def collides : ℝ := collision F ((toCollision G F T N C).run A ())
def outer : ℝ := advantage (prf F) ((toPrf G F T N C).run A ()) + collides F T N C A
/-- The advantages against ring-LWE under the opening key, circular security, the last lock secret, the other four lock
secrets and, with the factor 2 ^ 60, the unlock key. -/
def staying : ℝ := advantage P.opening ((toOpening G caps).run (central F T N C A) ()) +
  advantage P.circular ((toCircular G caps P.rests).run (central F T N C A) ()) +
  advantage lastLwe ((toLast caps).run (freshBlocks F T N C A) ()) +
  ∑ m : Fin 4, advantage lockLwe ((Lock.reduction (Signer.setting caps) m.castSucc).run
    ((toLock caps).run (freshBlocks F T N C A)) ()) +
  2 ^ 60 * advantage unlockLwe ((toUnlock caps).run (freshBlocks F T N C A) ())
/-- The program that tells real blocks from ideal ones. -/
def teller : Blocks.Teller := (toBlocks caps).run (tableless F T N C A) ()
/-- The key-only forger, and the solvers for MLWE and SelfTargetMSIS. -/
def forger := (toForger caps).run (freshBlocks F T N C A)
def keySolver : World.rom.Distinguisher (Vec 6 Fq) := curry ((toKey caps).run (freshBlocks F T N C A))
def targetSolver : Rho × Mat → Vec 6 Fq → World.rom.Prog World.Target := Ladder.toStmsis .rom true (forger F T N C A)
/-- The chance p lies under both bounds, for the count n and the term o outside the powers. The first ends in the generator
and key-only forgery. The second ends in LWE modulo 769, and in ML-DSA-65's own MLWE and SelfTargetMSIS. -/
def Under (p n ε o : ℝ) : Prop :=
  p ≤ bound n ε o (staying P F T N C A + advantage generator (teller F T N C A))
    (2 ^ (1.21 : ℝ) * World.rom.nma65 true (forger F T N C A)) ∧
  p ≤ bound n ε o (staying P F T N C A + Blocks.advLwe (teller F T N C A))
    (|World.rom.mlwe65 (keySolver F T N C A)| + 2 ^ (1.21 : ℝ) * World.rom.stmsis65 (targetSolver F T N C A))
/-- A program makes at most qH calls that o marks and at most M others. -/
def Few {I Q α : Type} {R : Q → Type} (o : Q → Bool) (B : I → Prog Q R α) (qH M : ℕ) : Prop :=
  ∀ x, Law.Calls o (B x) qH ∧ Law.Calls (!o ·) (B x) M

/-! ## The claims -/
/-- Unforgeability at the release against an adversary that changes the dealt values. -/
def Unforgeable : Prop := ∀ (E : Evaluator) (F : Primitives E) (T N : ℕ) (C : Finset Party) (ε : ℝ) (A : Adversary F T N)
  (qH M : ℕ), T ≤ N → N ≤ 128 → #C < T → 0 ≤ ε → Correct E ε → Few (onBelow Move.isOracle) A qH M →
  let B := Keygen.chosen F T N A; Under wide F T N C B (forge F T N C A) (calls qH M) ε (outer F T N C B)
/-- The same after the ideal key generation. -/
def Keygen.Unforgeable : Prop := ∀ (E : Evaluator) (F : Primitives E) (T N : ℕ) (C : Finset Party) (ε : ℝ)
  (A : Keygen.Adversary ideal F T N) (qH M : ℕ), T ≤ N → N ≤ 128 → #C < T → 0 ≤ ε → Keygen.Correct E ε →
  Few (onBelow (onBelow Move.isOracle)) A qH M →
  Under narrow F T N C A (Keygen.forge ideal F T N C A) (calls qH M) ε (outer F T N C A)
/-- The same game with random functions under the keys that no corrupt party holds, with no term on the PRF. -/
def Keygen.Random : Prop := ∀ (E : Evaluator) (F : Primitives E) (T N : ℕ) (C : Finset Party) (ε : ℝ)
  (A : Keygen.Adversary ideal F T N) (qH M : ℕ), T ≤ N → N ≤ 128 → #C < T → 0 ≤ ε → Keygen.Correct E ε →
  Few (onBelow (onBelow Move.isOracle)) A qH M → Under narrow F T N C A
    ((prf F false).chance fun _ => (toPrf ideal F T N C).run A ()) (calls qH M) ε (collides F T N C A)
/-- The count of proofs/graupel-keygen.md: a valid signature on a message with no attempt that all honest
signers of its request answered in R3 on the same inputs of the two pads. -/
def unpadded : Goal (scheme F T N) (Forgery types) := fun f g => do
  pure ((← (model F T N).valid g.log 4 f) ∧ ∀ l r : Context,
    (model F T N).New g.log (fun i x => ∃ y : Mark, y.lock = l ∧ y.response = r ∧ g.log.Released y i x) true 4 f)
/-- The layer toPrf, with the verdict of another goal. -/
def toPrfAt (G : Drawing) (win : Goal (scheme F T N) (Forgery types)) :
    Layer (Given E) (Keygen.Reply G F T N) (Forgery types) Unit PrfCall.Ans Bool :=
  let ora (z : Oracle) : Prog (PrfCall ⊕ Oracle) (Two PrfCall.Ans Oracle.Ans) z.Ans := call (Sum.inr z)
  replaying G F T N C Oracle.dist ora false (fun p x u => (·, u) <$> match x with
    | .oracle z => ora z
    | .hash x => pure (F.hash x)
    | .prf j x => keyed F C (fun c => call (Sum.inl c)) p j x) () fun f g _ => (fun b => decide b) <$> (win f g).via ora
/-- In the game with random functions, a forgery in this count is one at the release, so Keygen.Random covers it. -/
def Keygen.RandomCount : Prop := ∀ G (E : Evaluator) (F : Primitives E) T N C (A : Keygen.Adversary G F T N),
  toPrfAt F T N C G (goal F T N) = toPrf G F T N C ∧
  (prf F false).chance (fun _ => (toPrfAt F T N C G (unpadded F T N)).run A ()) ≤
    (prf F false).chance fun _ => (toPrf G F T N C).run A ()
/-- In both games with the real PRF a forgery in this count is a forgery at the release, and so is one in the other counts on
the public log: at last messages with one mark, at last messages, and at approval. -/
def PublicCounts : Prop := ∀ (E : Evaluator) (F : Primitives E) T N C,
  ∀ win ∈ [unpadded F T N, (model F T N).unreleased 4, (model F T N).unanswered 4, (model F T N).unapproved 4],
  (∀ A, chance F T N C win A ≤ forge F T N C A) ∧ ∀ G A, Keygen.chance G F T N C win A ≤ Keygen.forge G F T N C A
/-- The calls of each reduction to its problem, for an adversary with at most qH oracle calls and M messages. An adversary
of Game makes one more of each through chosen. Lean counts calls, and no time or memory. Beside the work that
Flat.Statement.Costs names, the reductions to the PRF and to the hash test the errors once, by one product and one norm
for each of the 72 rows. These two and the solvers on the table draw the values at the choice, and the solvers of the
generator, the lock and the unlock key draw Γ at the change. The sampler of a choice is a law here and no program. So no
claim counts its work, and the four terms that draw from it have content only where the sampler is code. The coset is a
real vector that all solvers read, and its precision is not counted. -/
def Costs : Prop := ∀ (G : Drawing) (P : Problems G) (E : Evaluator) (F : Primitives E) (T N : ℕ) (C : Finset Party)
  (A : Keygen.Adversary G F T N) (qH M : ℕ), Few (onBelow (onBelow Move.isOracle)) A qH M →
  Asks ((toPrf G F T N C).run A ()) (2 ^ 14 * (M + 2)) ∧
  Asks ((toOpening G caps).run (central F T N C A) ()) 1 ∧
  Asks ((toCircular G caps P.rests).run (central F T N C A) ()) 1 ∧
  Asks (teller F T N C A) (2 ^ 64) ∧
  Asks ((toLast caps).run (freshBlocks F T N C A) ()) (12 * (qH + 2 ^ 12 * (M + 2))) ∧
  (∀ m : Fin 4, Asks ((Lock.reduction (Signer.setting caps) m.castSucc).run ((toLock caps).run (freshBlocks F T N C A)) ())
    (2 ^ 60 * 768 * 64)) ∧
  Asks ((toUnlock caps).run (freshBlocks F T N C A) ()) 1 ∧
  (∀ x, Asks (forger F T N C A x) (qH + 2 ^ 13 * (M + 2))) ∧
  ∀ a t, Asks (keySolver F T N C A a t) (qH + 2 ^ 13 * (M + 2)) ∧ Asks (targetSolver F T N C A a t) (qH + 2 ^ 13 * (M + 2))
/-- The count for chosen. -/
def Chosen : Prop := ∀ (E : Evaluator) (F : Primitives E) T N (A : Adversary F T N) (qH M : ℕ),
  Few (onBelow Move.isOracle) A qH M → Few (onBelow (onBelow Move.isOracle)) (Keygen.chosen F T N A) (qH + 1) (M + 1)
end Graupel.Flat.Tamper
