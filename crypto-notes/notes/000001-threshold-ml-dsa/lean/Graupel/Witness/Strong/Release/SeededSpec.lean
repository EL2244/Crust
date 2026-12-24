import Graupel.Statement.Strong.Release.Seeded
import Graupel.Witness.Strong.Release.PointSpec
/-! # Graupel: controls for the strong games at a true release, with a dealer on seeds

The other controls of this folder speak of the games with direct draws. By Carries each control on one chance in these games
holds with seeds, for a classical adversary that never calls the expansion, up to a loss under 2 ^ (-247) at 128 seeds. A
control that compares two such chances pays the loss twice, and one that compares with another game does not carry over in
this way. CarriesQuantum reads the quantum bounds for direct draws. The next two claims write Carries out for a win after a
whole run and for an honest run that ends in a release. A run in which no seed passes counts against both. The last claim shows a quantum
attacker that meets the premises of the quantum bounds. It lists nothing, so it does not win. No control shows that the
terms for calls of the expansion are needed in these games, and KeySeed.Needed shows it for classical calls in the game
of listing the key. -/
noncomputable section
namespace Graupel.Control
open Classical Finset Function Common Common.Threshold
open Graupel.KeySeed (unseeded loss probe)
open Graupel.Release
open Graupel.Release.Marks (Seeker QuantumSeeker)

/-- The adversary B of a game with direct draws, in the interface with the expansion, which it never calls. -/
def silent {E : Evaluator} {F : Primitives E} {T N : ℕ} {α : Type} (B : Threshold.Adversary (scheme F T N) α) : Seeker F T N α :=
  fun i => (B i).via fun x => call (Sum.inl x)
/-- For each goal, such an adversary has the chance of B up to loss 0 D, on ciphertexts and in the clear, and it keeps the
counts of B. Its adversary for direct draws is B, so the bounds for direct draws in Within hold for each B. -/
def Carries : Prop := loss 0 128 ≤ 1 / 2 ^ 247 ∧ ∀ (E : Evaluator) (F : Primitives E) T N C (α : Type)
  (win : List Marks.Mark → Goal (scheme F T N) α) (B : Threshold.Adversary (scheme F T N) α),
  (∀ D, |(Marks.keyed F T N C win).seeded D (silent B) - Marks.success F T N win C B| ≤ loss 0 D ∧
    |(Marks.keyedClear F T N C win).seeded D (silent B) - Marks.successClear F T N win C B| ≤ loss 0 D) ∧
  unseeded (silent B) = B ∧ (∀ qH, (∀ i, Law.Calls Move.isOracle (B i) qH) → (silent B).Calls qH 0) ∧
  (∀ M, (∀ i, Law.Calls (!Move.isOracle ·) (B i) M) → (silent B).Sends M) ∧ ∀ P i, Leaves P (B i) → Leaves P (silent B i)
/-- Each quantum adversary B of a game with direct draws has a twin in the interface with the expansion, with the same counts
and the shadow silent B.shadow. So the quantum bounds for direct draws in Within hold for each B too. -/
def CarriesQuantum : Prop := ∀ (E : Evaluator) (F : Primitives E) T N (α : Type)
  (B : Quantum.Attacker (Given E) (Move (scheme F T N)) Move.Reply α) q d h M, B.Caps Move.isOracle 1 q d h →
  (∀ i, Law.Calls (!Move.isOracle ·) (B.shadow i) M) → ∃ A : QuantumSeeker F T N α, A.Counts q d h M ∧ A.shadow = silent B.shadow
/-- With 128 seeds, the forger of TwinsWin misses neither game on lists, up to 2 ^ (-247). -/
def SeededTwinsWin : Prop := Honestly fun E F T N C t I msg => (∀ table streams, E.passes (E.eval table streams)) → ∀ lie,
  let A : Seeker F T N Many := silent fun y => do
    let _ ← stopped F T N lie y.1.pk t I msg t.signers
    (fun p => (p.1.origin, p.1.msg, [p.1.sig, p.2])) <$> twins F T N y.1.pk msg
  (Marks.keyed F T N C (Marks.pointGoal F T N)).neg.seeded 128 A ≤ 1 / 2 ^ 247 ∧
    (Marks.keyed F T N C (Marks.listGoal F T N)).neg.seeded 128 A ≤ 1 / 2 ^ 247
/-- With 128 seeds, and the evaluator and the PRF of HonestLosesOften, the honest coordinator ends with a valid signature
that a release excuses in all three games, with chance 1 / 50,002 or more. -/
def SeededHonestLoses : Prop := ∃ E : Evaluator, E.Correct (2 ^ (-990 : ℝ)) ∧ E.Alike ∧
  ∀ hash T N C t I msg, #C < T → T ≤ #t.signers → N ≤ 128 → (∀ j ∈ t.signers, j.val < N ∧ j ∉ C) → I.Nonempty →
    (∀ a ∈ I, t.Has a) → ∃ prf, let F : Primitives E := ⟨hash, prf⟩
      1 / 50002 ≤ 1 - (Marks.keyed F T N C (validExcused F T N msg)).neg.seeded 128
        (silent fun y => Live.firstRounds F T N y.1.pk t I msg >>= Live.lastRound F T N y.1.pk t)
/-- Both games answer their oracle calls as QuantumTransfer asks. The probe of KeySeed, which calls the expansion once on all
seeds in superposition, meets the premises on the adversary at q = d = 1. -/
def SeededMet : Prop := ∀ (E : Evaluator) (F : Primitives E) T N C,
  (∀ (α : Type) (win : List Marks.Mark → Goal (scheme F T N) α),
    Law.Pointwise Move.isOracle (fun _ => true) 1 (Marks.keyed F T N C win).answer ∧
    Law.Pointwise Move.isOracle (fun _ => true) 1 (Marks.keyedClear F T N C win).answer) ∧
  (∀ (α : Type) (a : α), QuantumSeeker.Counts (F := F) (T := T) (N := N) (probe _ _ a) 1 1 0 0) ∧
  ∀ h msg, Seeker.Short (F := F) (T := T) (N := N) (probe _ _ (h, msg, [])).shadow 0
end Graupel.Control
