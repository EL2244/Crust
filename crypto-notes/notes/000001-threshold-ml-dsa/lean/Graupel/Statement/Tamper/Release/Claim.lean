import Graupel.Statement.Tamper.Claim
import Graupel.Statement.Tamper.Release.Game
/-! # Graupel after a tampered key generation: unforgeability counted at a true release

The layers are those of Release.Layers with the change, and the bounds are those of Release.Claim, with the factor
2 ^ 1.21 on key-only forgery. The premise is that of Tamper.Claim. The count in the clear costs ε once more, and no claim
gives it at one ε, as proofs/graupel.md does. At ε = 2 ^ (-130.91) the floor is near 2 ^ (-130.88) on the ciphertexts and
near 2 ^ (-129.90) in the clear (computed).

The limits that Release.Claim, Release.Clear and Tamper.Claim list hold here too. A released attempt need not give a
signature, no honest party learns the bit, and an evaluator that passes no block meets the premise. The rates of failure in
Release.Claim are for dealt shares. With changed shares a lock need not open for a coordinator that does not know the
change, and the message can then count as signed all the same. The controls on these counts are in Witness/Tamper. -/
noncomputable section
namespace Graupel.Tamper.Release
open Classical Finset Function Common Common.Threshold
open Graupel.Proof Graupel.Proof.Two
open Graupel.Release (recorded)
variable {E : Evaluator} (F : Primitives E) (T N : ℕ) (C : Finset Party) (A : Adversary F T N)

/-! ## The layers that differ from those for the first online round -/
/-- The reduction to the PRF, which keeps the record. Its last step replaces that of the layer for the first online round.
It keeps the keys from before the change, since Opens reads the opening key alone. -/
def toPrf := let L := Graupel.toPrf F T N .opened C
  late (recorded (keeping F T N C L.ν (fun z => call (Sum.inr z)) () L.host L.last) []
      (fun x s r l => entries F T N Opens s.1 s.2.1 x r.1 ++ l)
      fun f s l => (fun b => decide b) <$> (Graupel.Release.goal F T N l f s.2.1).via fun z => call (Sum.inr z))
    Move.isOracle (refusal F T N) false
    fun (d : Change) s => pure (decide (Short (d.moved s.1.1)), (s.1.1, d.config F T N C s.1.1 s.1.2.1, ()), s.2)
variable (E) in
/-- The layer above the ideal signer, which sends the moves of the seed and of Γ below. -/
def toSign := passing (Graupel.Release.toSign (rosters E T N C) caps 0 Sign.Output) Up.Held.Call.isOra any none
  Change.shift fun d s => pure (d.below s.1, s.2)
/-- The solvers that play the ideal signer move the seed and Γ as in Tamper.Layers, and they keep their records. -/
def toOpening := late Graupel.Release.toOpening Sign.Call.isOra any false
  fun d s => pure (true, ((s.1.1.1, shifted d s.1.1.2), s.1.2), s.2)
def toCircular := late Graupel.Release.toCircular Sign.Call.isOra any false
  fun d s => pure (true, ((s.1.1.1, shifted d s.1.1.2), s.1.2), s.2)
def toBlocks := late (Graupel.Release.toBlocks caps engine) Sign.Call.isOra any false
  fun (d : Near) s => pure (true, ((d.move s.1.1.1, s.1.1.2), s.1.2), s.2)
def toLock := late (Graupel.Release.toLock caps engine) Sign.Call.isOra any false
  fun (d : Near) s => pure (true, (d.move s.1.1, s.1.2), s.2)
/-- The forger that rejects attempts in advance moves the vector r that stands for the rounding error of Γ. The rate 0.5676
still bounds its acceptance, since the move tilts it by less than 2 ^ (-15), against a room of 2 ^ (-12.5). -/
def toForger := late (LastMessage.toForger caps engine.toEngine) Sign.Call.isOra any ([], ⟨[], 0, fun _ => false⟩)
  fun (d : Near) s => pure (true, { s.1 with r := fun k => s.1.r k + d.1 k }, s.2)

/-! ## The terms -/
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
  ∑ m, advantage lockLwe ((Lock.reduction (Sign.setup caps engine) m).run (toLock.run (freshBlocks F T N C A)) ())
/-- Key-only forgery against the stock verifier of ML-DSA-65, with its factor. -/
def core : ℝ := 2 ^ (1.21 : ℝ) * World.rom.nma65 true (toForger.run (freshBlocks F T N C A))

/-! ## The claims -/
/-- The classical bound for the count by the test, with n ε in place of ε. -/
def UnforgeableBy (test : ∀ {E}, Test E) (n : ℕ) : Prop := ∀ (E : Evaluator) (F : Primitives E) (T N : ℕ) (C : Finset Party) (ε : ℝ)
  (A : Adversary F T N) (qH M : ℕ), T ≤ N → N ≤ 128 → #C < T → 0 ≤ ε → Correct E ε → Bounded F T N A qH M →
  forge F T N C test A ≤ bound (calls qH M) (n * ε) (outer F T N C A) (machinery F T N C A) (core F T N C A)
/-- The same in the quantum random oracle model. -/
def QuantumUnforgeableBy (test : ∀ {E}, Test E) (n : ℕ) : Prop := ∀ (E : Evaluator) (F : Primitives E) (T N : ℕ) (C : Finset Party)
  (ε : ℝ) (B : QuantumAdversary F T N) (q d h M : ℕ), T ≤ N → N ≤ 128 → #C < T → 0 ≤ ε → Correct E ε →
  B.Caps (isOracle F T N) 1 q d h → (∀ x, Law.Calls (!isOracle F T N ·) (B.shadow x) M) → let A : Adversary F T N := B.shadow
  forge F T N C test A ≤ quantumBound (d * q + calls (q + h) M) (n * ε) (outer F T N C A) (machinery F T N C A) (core F T N C A)
/-- The count on ciphertexts, at ε. -/
def Unforgeable : Prop := UnforgeableBy Opens 1 ∧ QuantumUnforgeableBy Opens 1
/-- The count in the clear, at 2 ε. -/
def UnforgeableInClear : Prop := UnforgeableBy Clear 2 ∧ QuantumUnforgeableBy Clear 2
/-- The count of proofs/graupel-keygen.md, at ε. -/
def UnforgeableAnswered : Prop := UnforgeableBy Answered 1 ∧ QuantumUnforgeableBy Answered 1
/-- The counts on ciphertexts and in the clear differ by ε at most. -/
def InClear : Prop := ∀ (E : Evaluator) (F : Primitives E) T N C (A : Adversary F T N) ε, 0 ≤ ε → Correct E ε →
  |forge F T N C Clear A - forge F T N C Opens A| ≤ ε
/-- Each forgery at the first online round or at the last message is one under each test, so the bounds cover these counts
too. -/
def Later : Prop := ∀ (E : Evaluator) (F : Primitives E) T N C (A : Adversary F T N) test,
  Tamper.forge F T N C .opened A ≤ Tamper.forge F T N C .answered A ∧ Tamper.forge F T N C .answered A ≤ forge F T N C test A
/-- A wider test excuses more messages. So the count by Answered lies below the count by each test. -/
def Wider : Prop := ∀ (E : Evaluator) (F : Primitives E) T N C (A : Adversary F T N) (test test' : Test E),
  (∀ κ p a k v, test κ p a k v → test' κ p a k v) → forge F T N C test' A ≤ forge F T N C test A
/-- Let T or more signers hold dealt shares, with fewer than T parties corrupt. Then Opens is the test of Release.Game. After
a change of either form, their shares of a phase add up to the phase under the opening key plus an amount that reads the
named values and the half c1 alone. A last message adds one entry for each attempt that it answers and that meets the test,
with the pad inputs that Release.Tied names. -/
def Readings : Prop := ∀ (E : Evaluator) (F : Primitives E) T N,
  (∀ C (κ : Keys) (c : Fin (T - 1) → RQ) (state : Party → State E) S, #C < T → T ≤ #S → (∀ j ∈ S, (state j).secrets.id = j ∧
      (state j).secrets.share = ringElement κ.ok + ∑ k, ((j.val + 1 : ℕ) : ZQ) ^ (k.val + 1) • c k) →
    (∀ p a k v, Opens κ p a k v ↔ Graupel.Release.Opens state S p a k v) ∧ ∀ (d : Change) ct,
      ∑ j ∈ S, phaseShare (d.state F T N C (ringElement κ.ok) j (state j)).secrets S ct =
        phase κ.ok ct + ct.2 * ∑ j ∈ S, lagrange S j • d.shares j) ∧
  ∀ test κ (g : Config (scheme F T N)) i r t rid view live v' y notes, let s : State E := g.state i
    s.run r = .told t rid view live → ∀ e,
    e ∈ entries F T N test κ g (.step i r (.inr (.values v'))) (some (.responseShares y, notes)) ↔ ∃ a k v, live a = some k ∧
      v' a = some v ∧ test κ s.secrets a k v ∧ e = (i, r, Graupel.Release.padInputs F s.secrets (F.hash (.values view v')) a k v)
end Graupel.Tamper.Release
