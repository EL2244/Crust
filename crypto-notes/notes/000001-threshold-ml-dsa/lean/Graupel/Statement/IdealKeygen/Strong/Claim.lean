import Graupel.Statement.IdealKeygen.Claim
import Graupel.Statement.Tamper.Strong.Layers
/-! # Graupel after the ideal key generation: the strong form by points, counted at a true release

This follows the step that Theorem 2 of proofs/graupel-strong.md takes from Lemma 0 of
proofs/graupel-keygen.md: Theorem 1 holds after the ideal key generation. The run is that of IdealKeygen.Game, and the goal
is that of Strong.Release.Points. The bounds are those of Tamper.Strong.Claim, with its limits, over the two problems on the
table at width 3.2 and under the premise of IdealKeygen.Claim. The choice and the change count as messages. An attempt is
released by the reading under the opening key. InClear prices the reading in the clear, and by Answered the bounds cover
the count by answered attempts too.

The game differs from KG* of proofs/graupel-keygen.md in the points that IdealKeygen.Game lists. Γ has width 2, where KG* has 2.00172.
KG* takes ρ and the seed of the table from one coin. Seeds, in this folder, covers each law of the seed given ρ, for
classical adversaries and evaluators that do not read the seed, on ciphertexts and by answered attempts. KG* has random
functions under honest keys. Here the PRF stays real, and Random has that form for classical adversaries, on ciphertexts and
by answered attempts. A list wins only if all rows have short errors, which no party tests, and an evaluator that passes no
block meets the premise. Five terms have content only if the sampler is code: those on MSIS, the PRF, the hash, the opening
key and circular security.

Not covered: the step from the protocol of key generation to this game, the reading under the key that the honest shares
define (form (ii) of Theorem 2), and the other strong forms. The controls are in Witness/IdealKeygen/Strong/Spec. -/
noncomputable section
namespace Graupel.IdealKeygen.Strong
open Classical Finset Function Common Common.Threshold
open Graupel.Proof Graupel.Proof.Two
open Graupel.Release.Marks (pointGoal pointed Points)
open Graupel.Tamper (Short any late)
open Graupel.Tamper.Release (Test Opens)
open Graupel.Tamper.Strong (Course sifting packing)
variable {E : Evaluator} (F : Primitives E) (T N : ℕ) (C : Finset Party)

/-! ## The game -/
/-- The run of IdealKeygen.Game. The state holds a bit for the choice and then the state after tampering. The keys pass if
the change was made, which needs the choice, and all errors are short. -/
def course (test : Test E) : Course F T N (Reply F T N) where
  σ := Bool × (Bool × Keys × Config (scheme F T N)) × List Graupel.Release.Entry
  start y := (hide y.1, false, (false, y.2), [])
  answer := answer F T N C test
  passed s := s.2.1.1 ∧ Short s.2.1.2.1
  config s := s.2.1.2.2
  record s := s.2.2
/-- An adversary that names a choice and a change, and lists signatures. -/
abbrev Lister := Given E → Prog (Call F T N) (Reply F T N) Many
/-- The chance that A makes its choice and a change that leaves all errors short, and then lists a valid signature at a point
that no released attempt picked, or two different valid signatures at one point. -/
def forge (test : Test E) (A : Lister F T N) : ℝ := (course F T N C test).success C (pointGoal F T N) A

/-! ## The layers that differ from those of IdealKeygen.Layers -/
/-- The reduction to the PRF draws the values itself. -/
def toPrf := let L := Tamper.Strong.toPrf F T N C
  drawn L (onBelow Move.isOracle) (refusal F T N) (fun i => (fun y => (hide y.1, (), y.2)) <$> L.first i) fun (c : Choice) _ s =>
    (fun κ => (bodies κ, s.1, (κ, fillConfig F T N (bodies κ) s.2.1.2.1, s.2.1.2.2), s.2.2)) <$> sample (c.draw s.2.1.1)
/-- The solver tabled of IdealKeygen.Layers, with the record of picked points and the last step that reads it. -/
def tabled {Q τ : Type} {R : Q → Type} (start : Sign.Holder → Prog Q R (Bodies × τ))
    (finish : Choice → Sign.Holder → τ → PMF (GeneratorSeed × Bodies)) :=
  let L := late (pointed (Reductions.tabled caps engine (R := R) fun _ => pure (0, 0, 0)) id (·.2.1.pk) fun o s n =>
      n.beaten ((Sign.planted caps engine s.1).hash s.2.2) s.1.2.1.pk o) Sign.Call.isOra any false
    fun d s => pure (true, ((s.1.1.1, Tamper.shifted d s.1.1.2), s.1.2), s.2)
  drawn (I'' := Unit) L (onBelow Sign.Call.isOra) any (fun _ => do
      let (rho, seed, A) ← sample (unif (Key × Key × Mat)); let k ← sample (Two.Sign.holder engine rho A)
      let r ← (start k).via fun x => call (Sum.inl x)
      pure (⟨rho, k.T, seed, 0, 0⟩, r.2, none, ((⟨rho, seed, A, r.1.1, r.1.2⟩, k, 0), .start, ()), Points.start))
    fun (c : Choice) t s => do
      let k := { s.2.1.1.2.1 with γ := ← sample (cutGamma s.2.1.1.2.1.s c.centre) }; let r ← sample (finish c k t)
      pure (r.2, s.1, ((s.2.1.1.1, k, r.1), s.2.1.2), s.2.2)
/-- The reduction to ring-LWE under the opening key draws sk and makes the rows under sk itself. -/
def toOpening := tabled (R := fun _ : Unit => openingRows.R × openingRows.R)
  (fun k => do let S ← sample (partsOf sparseTernary); let a ← sample (unif rowsSk.R); let y ← call ()
               pure ((a, arrangeOk y.1 + payloadOkMoved k.D), S, a, y.2))
  fun c k t => do
    let x := (t.1, ← c.values); let b ← narrowSk.body t.2.1 x (payloadSk x k.s k.γ)
    pure (seedOf x, b, arrangeOk t.2.2 + (payloadOkKey x k.s.1 + payloadOkLock k.D))
/-- The reduction to circular security adds the payloads that read no sk. The rows under ok are uniform. -/
def toCircular := tabled (R := fun _ : Unit => circularRows.R × circularRows.R)
  (fun _ => do let y ← call (); let r ← sample (unif (rowsOk.R × rowsOk.R)); pure ((y.1, r.1), y.2, r.2))
  fun c k t => c.seeds.map fun v => (seedOf (0, v), t.1 + payloadSk (0, v) k.s k.γ, t.2)
/-- Below the table, Γ is drawn on the coset and then moved, and r moves by the coset and the move. -/
def drawing (d : Drift) (s : Pair) (_ : Gamma) : PMF Gamma := (cutGamma s d.1).map (· + d.2)
def Drift.real (d : Drift) (k : Fin 128) : ℝ := d.1.1 k + d.2.1 k

/-! ## The terms -/
/-- A call of the hash of FIPS 204. -/
def hash (y : Bytes) : Prog (Call F T N) (Reply F T N) Out := call (R := Reply F T N) (Sum.inl (Sum.inl (.oracle (.H y))))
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
def machinery : ℝ := advantage openingLwe (toOpening.run (central F T N C B) ()) +
  advantage circular (toCircular.run (central F T N C B) ()) +
  advantage generator ((Tamper.Strong.toBlocks drawing).run (tableless F T N C B) ()) +
  ∑ m, advantage lockLwe ((Lock.reduction (Sign.setup caps engine) m).run
    ((Tamper.Strong.toLock drawing).run (freshBlocks F T N C B)) ())
/-- Key-only forgery against the stock verifier of ML-DSA-65, with its factor. -/
def core : ℝ := 2 ^ (1.21 : ℝ) * World.rom.nma65 true ((Tamper.Strong.toForger Drift.real).run (freshBlocks F T N C B))
/-- The term on MSIS, and the other terms under a bound f. -/
def terms (f : ℝ → ℝ → ℝ → ℝ) : ℝ := let B := sorted F T N n A
  advMsis F T N C n A + f (outer F T N C B) (machinery F T N C B) (core F T N C B)

/-! ## The claims -/
/-- Against a classical adversary that lists at most n signatures. -/
def Unforgeable : Prop := ∀ (E : Evaluator) (F : Primitives E) (T N : ℕ) (C : Finset Party) (ε : ℝ) (A : Lister F T N)
  (qH M n : ℕ), T ≤ N → N ≤ 128 → #C < T → 0 ≤ ε → Correct E ε →
  (∀ x, Law.Calls (isOracle F T N) (A x) qH ∧ Law.Calls (!isOracle F T N ·) (A x) M ∧ Leaves (·.2.2.length ≤ n) (A x)) →
  forge F T N C Opens A ≤ terms F T N C n A (bound (calls (qH + 11 * n) M) ε)
/-- A quantum program in the game's interface. -/
abbrev QuantumLister := Quantum.Attacker (Given E) (Call F T N) (Reply F T N) Many
/-- The same in the quantum random oracle model. The terms are those of the adversary's classical shadow. -/
def QuantumUnforgeable : Prop := ∀ (E : Evaluator) (F : Primitives E) (T N : ℕ) (C : Finset Party) (ε : ℝ)
  (B : QuantumLister F T N) (q d h M n : ℕ), T ≤ N → N ≤ 128 → #C < T → 0 ≤ ε → Correct E ε →
  B.Caps (isOracle F T N) 1 q d h → (∀ x, Law.Calls (!isOracle F T N ·) (B.shadow x) M ∧ Leaves (·.2.2.length ≤ n) (B.shadow x)) →
  forge F T N C Opens B.shadow ≤ terms F T N C n B.shadow (quantumBound (d * q + calls (q + (h + 11 * n)) M) ε)
/-- The counts on ciphertexts and in the clear differ by ε at most, so the bounds hold in the clear at ε more. -/
def InClear : Prop := ∀ (E : Evaluator) (F : Primitives E) T N C (A : Lister F T N) ε, 0 ≤ ε → Correct E ε →
  |forge F T N C Tamper.Release.Clear A - forge F T N C Opens A| ≤ ε
/-- The count by answered attempts, where each last message is noted, lies below the count by each test. -/
def Answered : Prop := ∀ (E : Evaluator) (F : Primitives E) T N C (A : Lister F T N) test,
  forge F T N C Tamper.Release.Answered A ≤ forge F T N C test A
end Graupel.IdealKeygen.Strong
