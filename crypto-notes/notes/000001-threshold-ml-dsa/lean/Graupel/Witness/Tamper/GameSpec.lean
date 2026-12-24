import Graupel.Statement.Tamper.Release.Claim
import Graupel.Witness.Release.Spec
import Graupel.Witness.Tamper.CorrectSpec
/-! # Graupel after a tampered key generation: the game can be played and won

The claims tie the game to the one with a dealt key, and they run the forger with unbounded time and the honest
coordinator of Witness.RunSpec after a change. The change is any fixed one, so it may move the table, the shares, the keys
of pairs, the handle, the seed values and Γ. Offsets that are named whole from a sharing of 0 give the dealt game, and
two controls at a true release hold for an evaluator inside the wider premise. ReleaseSpec has more after a change.

No claim shows that an honest run gives a signature in this game, after any change. With changed shares it need not. No
claim shows a release inside the premise after a picked handle or other keys of pairs. -/
noncomputable section
namespace Graupel.Tamper.Control
open Classical Finset Function Common Common.Threshold
open Graupel.Control (Player breaker requested stopped afterTrue Honestly)
variable {E : Evaluator} (F : Primitives E) (T N : ℕ) (C : Finset Party) {α : Type}

/-- Makes the change d, and then runs p. -/
def after (d : Change) (p : Player F T N α) : Prog (Move (scheme F T N) ⊕ Change) (Named (Moves F T N) Change) α :=
  .ask (.inr d) fun _ => p.via fun x => call (Sum.inl x)
/-- The change that moves nothing. It names the dealt keys of pairs, which the states of the corrupt parties hold. -/
def nothing (y : Given E) : Change := ⟨0, 0, 0, ⟨0, by simp⟩, false, 0, fun p =>
  if p.1 ∈ C then (y.2 p.1).elim 0 (·.secrets.keys p.2) else (y.2 p.2).elim 0 (·.secrets.keys p.1), none⟩
/-- Makes the change that moves nothing, and then runs the adversary A of the game with a dealt key. -/
def plain (A : Graupel.Adversary F T N) : Adversary F T N := fun y => after F T N (nothing C y) (A y)
/-- Draws a sharing z of 0, names it as the whole offsets, and runs A with the corrupt parties' shares taken from z. -/
def naming (A : Graupel.Adversary F T N) : Adversary F T N := fun y => do
  let a ← sample (unif (Fin (T - 1) → RQ))
  let z (i : Party) : RQ := ∑ k, ((i.val + 1 : ℕ) : ZQ) ^ (k.val + 1) • a k
  after F T N { nothing C y with whole := true, shares := z }
    (A (y.1, fun i => (y.2 i).map fun s => { s with secrets := { s.secrets with share := z i } }))
/-- The chance that the change d passes the test on errors. -/
def passes (d : Change) : ℝ := (keyGenDist.toOuterMeasure {κ | Short (d.moved κ)}).toReal

/-- The dealer is that of Setup. -/
def Same : Prop := ∀ (E : Evaluator) (F : Primitives E) T N, deal F T N = (fun y => (y.1.table, y.2)) <$> dealer F T N
/-- An adversary of the game with a dealt key keeps its chance, up to that of long errors of the dealer, if it first makes
the change that moves nothing. -/
def Contains : Prop := ∀ (E : Evaluator) (F : Primitives E) T N C moment (A : Graupel.Adversary F T N),
  Graupel.forge F T N moment C A ≤ forge F T N C moment (plain F T N C A) + 2 ^ (-993 : ℝ)
/-- With fewer than T corrupt parties, offsets that are named whole from a sharing of 0 give the chance of the dealt shares,
at the two earlier counts and under each test at a release. So Releases and Inside also hold after such a change. -/
def Whole : Prop := ∀ (E : Evaluator) (F : Primitives E) T N C (A : Graupel.Adversary F T N), #C < T →
  (∀ moment, forge F T N C moment (naming F T N C A) = forge F T N C moment (plain F T N C A)) ∧
  ∀ test, Release.forge F T N C test (naming F T N C A) = Release.forge F T N C test (plain F T N C A)
/-- After a fixed change, the forger wins exactly if the change passes the test, with four calls of the hash. -/
def Won : Prop := ∀ (E : Evaluator) (F : Primitives E) T N (C : Finset Party) d msg, #C < T →
  let A : Adversary F T N := fun y => after F T N d (breaker F T N y.1.pk msg)
  Bounded F T N A 4 1 ∧ forge F T N C .opened A = passes d
/-- Let all blocks pass. After a fixed change the honest parties run up to the first online round. The forger's signature
does not count once all signers have opened, and it counts if one has not. -/
def Counts : Prop := Honestly fun E F T N C t I msg => (∀ table streams, E.passes (E.eval table streams)) → ∀ d,
  let A (l : Finset Party) : Adversary F T N := fun y => after F T N d do
    let _ ← requested F T N y.1.pk t I msg l.toList; breaker F T N y.1.pk msg
  forge F T N C .opened (A t.signers) = 0 ∧ ∀ j ∈ t.signers, forge F T N C .opened (A (t.signers.erase j)) = passes d
/-- A change passes outside a chance of 2 ^ (-993) if it moves Γ within its bound and the seed values by norm up to
2,500,000, with their rows, adds an error of norm up to 39,900 to the key row, the rows of zeros and the lock's rows, and
names any shares, keys of pairs and handle. -/
def Often : Prop := ∀ m (g : Near) (u : Coefficients) whole shares keys handle, (∀ b, NormLe 2500000 (m b)) →
  ∑ k, u k ^ 2 ≤ 39900 ^ 2 → 1 - 2 ^ (-993 : ℝ) ≤ passes ⟨payloadSk (0, m) 0 g, (0, ringElement u, fun _ => ringElement u,
    fun _ => LockRing.element u), m, g, whole, shares, keys, handle⟩
/-- After the change that moves nothing, each count at a true release is that of the game with a dealt key, up to the chance
of long errors of the dealer. This holds for the record in the clear and for the record on the ciphertexts. -/
def Releases : Prop := ∀ (E : Evaluator) (F : Primitives E) T N C (A : Graupel.Adversary F T N),
  let p (test) := Release.forge F T N C test (plain F T N C A)
  (p Release.Clear ≤ Graupel.Release.forgeClear F T N C A ∧ Graupel.Release.forgeClear F T N C A ≤ p Release.Clear + 2 ^ (-993 : ℝ)) ∧
  (0 < T → p Release.Opens ≤ Graupel.Release.forge F T N C A ∧ Graupel.Release.forge F T N C A ≤ p Release.Opens + 2 ^ (-993 : ℝ))
/-- Some evaluator inside the wider premise, which is no program, passes all blocks, so Counts speaks of it. For each hash
and honest setting some PRF, which is not secure, gives two facts at a true release after the change that moves nothing.
A true run excuses the forger's signature with chance 1 / 50,001 or more. After a last round with some reported value the
signature nearly always counts. -/
def Inside : Prop := ∃ E : Evaluator, Correct E (2 ^ (-990 : ℝ)) ∧ E.Alike ∧ (∀ b, E.passes b) ∧ ∀ hash T N C t I msg,
  #C < T → T ≤ #t.signers → N ≤ 128 → (∀ j ∈ t.signers, j.val < N ∧ j ∉ C) → I.Nonempty → (∀ a ∈ I, t.Has a) → ∃ prf,
  let F : Primitives E := ⟨hash, prf⟩
  let p (A) := Release.forge F T N C Release.Opens (plain F T N C A)
  p (afterTrue F T N t I msg) ≤ 1 - 1 / 50001 ∧ ∃ v' : Fin P4, 1 - 57 / P4 ≤ p fun i => do
    let _ ← stopped F T N (fun _ => v') i.1.pk t I msg t.signers; breaker F T N i.1.pk msg
end Graupel.Tamper.Control
