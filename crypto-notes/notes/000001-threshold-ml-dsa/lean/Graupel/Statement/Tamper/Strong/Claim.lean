import Graupel.Statement.Tamper.Strong.Layers
/-! # Graupel after a tampered key generation: the strong form by points, counted at a true release

This follows the sentence on tampering in Theorem 1 of proofs/graupel-strong.md, for a dealer with direct
draws, for Γ at width 2 cut at distance 27 alone, and with a coarser bound. The run is that of Tamper.Release.Game, and the
goal is that of Strong.Release.Points. The bound is that of Strong.Release.Points too: the advantage against MSIS plus the
bound at a true release, at 11 more calls of the hash for each listed signature. The premise is that of Tamper.Claim, and
the change counts as a message. That theorem reads v and b in the clear at one ε. Here they are read from the ciphertexts under
the dealer's opening key at ε, in the clear at 2 ε, or not at all, where each answered attempt excuses its point.

A list wins only if all rows have short errors after the change, which no party tests, and an evaluator that passes no
block meets the premise. The floors are those of Tamper.Release.Claim, and the limits that it and Strong.Release.Points list
hold here too. With changed shares a lock need not open for a coordinator that does not know the change, and the attempt
can then excuse its point all the same. Not covered: the one-more form, the list by hashes, the form with marks, a key from
a seed, resharing, and the hints on errors that a real key generation leaks. Costs, in this folder, names the solvers, and
the controls are in Witness/Tamper/Strong/Spec. -/
noncomputable section
namespace Graupel.Tamper.Strong
open Classical Finset Function Common Common.Threshold
open Graupel.Proof.Two
open Graupel.Release.Marks (pointGoal)
open Graupel.Tamper.Release (Test Opens Clear Answered)
variable {E : Evaluator} (F : Primitives E) (T N : ℕ) (C : Finset Party)

/-! ## The game -/
/-- The run of Tamper.Release.Game. The state holds a bit for the change, the keys, the parties and the record. The keys
pass if the change was made and left all errors short. -/
def course (test : Test E) : Course F T N (Named (Moves F T N) Change) where
  σ := (Bool × Keys × Config (scheme F T N)) × List Graupel.Release.Entry
  start y := (y.1, (false, y.2), [])
  answer := Release.answer F T N C test
  passed s := s.1.1 ∧ Short s.1.2.1
  config s := s.1.2.2
  record s := s.2
/-- An adversary that names a change and lists signatures. -/
abbrev Lister := Given E → Prog (Move (scheme F T N) ⊕ Change) (Named (Moves F T N) Change) Many
/-- The chance that A makes a change that leaves all errors short, and then lists a valid signature at a point that no
released attempt picked, or two different valid signatures at one point. -/
def forge (test : Test E) (A : Lister F T N) : ℝ := (course F T N C test).success C (pointGoal F T N) A

/-! ## The terms -/
/-- A call of the hash of FIPS 204. -/
def hash (y : Bytes) : Prog (Move (scheme F T N) ⊕ Change) (Named (Moves F T N) Change) Out :=
  call (R := Named (Moves F T N) Change) (Sum.inl (.oracle (.H y)))
variable (n : ℕ) (A : Lister F T N) (B : Adversary F T N)
/-- The adversary with its valid signatures alone, and then with these packed. -/
def sifted : Lister F T N := (sifting E (hash F T N) n).run A
def sorted : Adversary F T N := (packing E (hash F T N) n).run (sifted F T N n A)
/-- ML-DSA-65's own instance of MSIS. -/
def advMsis : ℝ := World.rom.msis65 (((course F T N C Opens).toMsis C n).run (sifted F T N n A))
/-- The advantage against the PRF, and the chance of a collision of the hash. -/
def outer : ℝ := advantage (prf F) ((toPrf F T N C).run B ()) + collision F ((toCollision F T N C).run B ())
set_option exponentiation.threshold 600 in
/-- The advantages against ring-LWE under the opening key, circular security, the generator and the lock's module-LWE. -/
def machinery : ℝ := advantage openingLwe (toOpening.run (Release.central F T N C B) ()) +
  advantage circular (toCircular.run (Release.central F T N C B) ()) +
  advantage generator ((toBlocks moving).run (Release.tableless F T N C B) ()) +
  ∑ m, advantage lockLwe ((Lock.reduction (Sign.setup caps engine) m).run ((toLock moving).run (Release.freshBlocks F T N C B)) ())
/-- Key-only forgery against the stock verifier of ML-DSA-65, with its factor. -/
def core : ℝ := 2 ^ (1.21 : ℝ) * World.rom.nma65 true ((toForger Near.real).run (Release.freshBlocks F T N C B))
/-- The term on MSIS, and the other terms under a bound f. -/
def terms (f : ℝ → ℝ → ℝ → ℝ) : ℝ := let B := sorted F T N n A
  advMsis F T N C n A + f (outer F T N C B) (machinery F T N C B) (core F T N C B)

/-! ## The claims -/
/-- The classical bound for the count by the test, with k ε in place of ε, for lists of at most n signatures. -/
def UnforgeableBy (test : ∀ {E}, Test E) (k : ℕ) : Prop := ∀ (E : Evaluator) (F : Primitives E) (T N : ℕ) (C : Finset Party) (ε : ℝ)
  (A : Lister F T N) (qH M n : ℕ), T ≤ N → N ≤ 128 → #C < T → 0 ≤ ε → Correct E ε →
  (∀ x, Law.Calls (isOracle F T N) (A x) qH ∧ Law.Calls (!isOracle F T N ·) (A x) M ∧ Leaves (·.2.2.length ≤ n) (A x)) →
  forge F T N C test A ≤ terms F T N C n A (bound (calls (qH + 11 * n) M) (k * ε))
/-- A quantum program in the game's interface. -/
abbrev QuantumLister := Quantum.Attacker (Given E) (Move (scheme F T N) ⊕ Change) (Named (Moves F T N) Change) Many
/-- The same in the quantum random oracle model. The terms are those of the adversary's classical shadow. -/
def QuantumUnforgeableBy (test : ∀ {E}, Test E) (k : ℕ) : Prop := ∀ (E : Evaluator) (F : Primitives E) (T N : ℕ) (C : Finset Party)
  (ε : ℝ) (B : QuantumLister F T N) (q d h M n : ℕ), T ≤ N → N ≤ 128 → #C < T → 0 ≤ ε → Correct E ε →
  B.Caps (isOracle F T N) 1 q d h → (∀ x, Law.Calls (!isOracle F T N ·) (B.shadow x) M ∧ Leaves (·.2.2.length ≤ n) (B.shadow x)) →
  forge F T N C test B.shadow ≤ terms F T N C n B.shadow (quantumBound (d * q + calls (q + (h + 11 * n)) M) (k * ε))
/-- The count on ciphertexts, at ε. -/
def Unforgeable : Prop := UnforgeableBy Opens 1 ∧ QuantumUnforgeableBy Opens 1
/-- The count in the clear, at 2 ε. -/
def UnforgeableInClear : Prop := UnforgeableBy Clear 2 ∧ QuantumUnforgeableBy Clear 2
/-- The count by answered attempts, at ε. -/
def UnforgeableAnswered : Prop := UnforgeableBy Answered 1 ∧ QuantumUnforgeableBy Answered 1
/-- The counts on ciphertexts and in the clear differ by ε at most. -/
def InClear : Prop := ∀ (E : Evaluator) (F : Primitives E) T N C (A : Lister F T N) ε, 0 ≤ ε → Correct E ε →
  |forge F T N C Clear A - forge F T N C Opens A| ≤ ε
/-- A wider test excuses more points. So the count by Answered lies below the count by each test. -/
def Wider : Prop := ∀ (E : Evaluator) (F : Primitives E) T N C (A : Lister F T N) (test test' : Test E),
  (∀ κ p a k v, test κ p a k v → test' κ p a k v) → forge F T N C test' A ≤ forge F T N C test A
end Graupel.Tamper.Strong
