import Graupel.Adaptive.Whole.Witness.BoundSpec
import Graupel.Witness.Release.Spec
import Graupel.Witness.Reuse.Spec
/-! # Graupel under adaptive corruption: the game can be played and won, and its limit on corruptions is needed

The programs below are adversaries of the adaptive game. The claims show that a corruption is served and shows erased
values, that T corruptions give a forgery with no search while T - 1 give this adversary nothing, that the goal can be
reached, and that the rule at the opening decides in both directions, also by a corruption that comes late. The rule at a
release is tested in both directions in a run with no corruption, and the rule at the last message by Won alone. No claim
has a corruption inside a signing run, between steps W1 and W3. An honest run to a signature inside the premise is shown in
Quantum/Witness/StrongSpec alone, with a positive chance and no number.

The coordinator and the forger with unbounded time are those of Witness/RunSpec. The controls on signed messages ask for
an evaluator that passes every block, and they do not ask the premise Correct. In Witness/Release/Spec, ExcusesOften has
such an evaluator inside the premise, so Counts speaks of it, and MetRelease meets both cases of Releases outside it. No
control takes out the gate of step W1. No attack on the protocol without the gate is known, so whether the claims need it is
not tested. -/
noncomputable section
namespace Graupel.Adaptive.Control
open Classical Finset Function Common Common.Threshold Graupel.Control
variable {E : Evaluator} (F : Primitives E) (T N : ℕ) {α : Type}

abbrev Player (α : Type) := Prog (Move (scheme F T N)) Move.Reply α
/-- A party's present state with its earlier states, newest first. -/
abbrev History (E : Evaluator) := State E × List (State E)
/-- A move of the static game as a move of this game. The static game serves no corruption. -/
def relay : (x : Move (Graupel.scheme F T N)) → Player F T N x.Reply
  | .oracle z => call (Move.oracle (S := scheme F T N) (.inl z))
  | .step i run x => call (Move.step (S := scheme F T N) i run x)
  | .corrupt _ => pure none
  | .ideal _ x => x.elim
/-- A program of the static game, run in this game. -/
def lifted (p : Graupel.Control.Player F T N α) : Player F T N α := p.via (relay F T N)
/-- Corrupts the parties of the list in turn, and collects the replies. -/
def falls : List Party → Player F T N (ByParty (History E))
  | [] => pure fun _ => none
  | j :: l => do
    let y ← call (Move.corrupt (S := scheme F T N) j); let r ← falls l
    pure (update r j y)

/-! ## A corruption in the middle of a run -/
/-- Reads the batch's string of run 1 in the newest earlier state, and tests by one call of the PRF under the party's own
key that the string gives the opener which the party held. -/
def recomputes (i : Party) : Option (History E) → Player F T N Prop
  | some (s, s' :: _) => match s'.run 1 with
    | .coinCommitted _ string tid o _ =>
      (· = o) <$> call (Move.oracle (S := scheme F T N) (.inr (s.secrets.keys i, .coins i string .coinOpener ⟨tid, 0, 0⟩)))
    | _ => pure False
  | _ => pure False
/-- Party i begins two batches, and the second is stopped by an empty list of commitments. Then i is corrupted, and it is
sent one more message. The result holds the reply to the corruption, the test of recomputes, and whether the message was refused. -/
def probe (i : Party) (t : Task) : Player F T N (Option (History E) × Prop × Prop) := do
  let step (run x) := call (Move.step (S := scheme F T N) i run x)
  let _ ← step 0 (.inl (.other (.inl t))); let _ ← step 1 (.inl (.other (.inl t)))
  let _ ← step 1 (.inr (.coinCommitments fun _ => none))
  let r ← call (Move.corrupt (S := scheme F T N) i)
  let known ← recomputes F T N i r
  let y ← step 0 (.inr (.coinCommitments fun _ => none))
  pure (r, known, y = none)
/-- The corruption is served while the first batch waits in step B2. The reply is the party's state in the game with its
three earlier states, all with the same share and keys. The present state has dropped the second batch's string, an earlier
state holds it, and with it the adversary recomputes the opener. The party takes no further step. -/
def Served : Prop := ∀ (E : Evaluator) (F : Primitives E) T N i (t : Task), 2 ≤ T → T ≤ #t.signers → i ∈ t.signers →
  (∀ j ∈ t.signers, j.val < N) → (model F T N).adv (.random Query.law) ∅ (fun r g => pure (∃ s h, r.1 = some (s, h) ∧
    g.state i = (s, h) ∧ h.length = 3 ∧ (∀ s' ∈ h, s'.secrets = s.secrets) ∧
    (∃ string tid o c, s.run 0 = .coinCommitted t string tid o c) ∧ s.run 1 = .idle ∧ r.2.1 ∧ r.2.2)) (fun _ => probe F T N i t) = 1

/-! ## One more corruption -/
/-- The model with T corruptions in place of T - 1. -/
def loose : Model (scheme F T N) :=
  { model F T N with tolerates c B := #B ≤ c.T, corruptible w _ := #{j | w.Corrupt j} < T }
/-- Decrypts the table's row on s1 with the key y, and rounds each coefficient to a multiple of Q / q. -/
def readKey (table : Table) (y : RQ) : Vec 5 Fq := fun i =>
  let x := (coefficients (table.bodiesOk.2.1 + table.halvesOk.2.1 * y) (i.castLE (by decide))).valMinAbs
  ((2 * x + roundedQuotient q) / (2 * roundedQuotient q) : ℤ)
/-- Corrupts the parties of S, joins their shares by Lagrange weights, reads s1 and signs with the nonce 0. It gives up if a
corruption is refused. It makes no search. -/
def thief (S : Finset Party) (msg : Bytes) : Adversary F T N := fun y => do
  let r ← falls F T N S.toList
  (⟨⟨y.1.pk, committee T N⟩, msg, ·⟩) <$> lifted F T N (asks F T N (if ∀ j ∈ S, (r j).isSome then
    Reuse.signZero y.1.pk msg (readKey y.1 (∑ j ∈ S, lagrange S j • (r j).elim 0 (·.1.secrets.share))) else pure Reuse.void))
/-- With T corruptions the thief gives a valid signature on a message for which no party was given a request, but for the
chance that the dealer's errors are long. This goal is TS-UF-0 at approval. The goals of the claims cannot serve here,
since T corrupted signers make each message count as signed. In the real game the T-th corruption is refused, and the thief
does not win at the count at a release. It makes four oracle calls and T other moves. -/
def Steals : Prop := ∀ (E : Evaluator) (F : Primitives E) T N (S : Finset Party) msg, 1 ≤ T → #S = T →
  1 - 2 ^ (-990 : ℝ) ≤ (loose F T N).adv (.random Query.law) ∅ ((loose F T N).unapproved 0) (thief F T N S msg) ∧
  forgeUnreleased F T N (thief F T N S msg) = 0 ∧ Bounded F T N (thief F T N S msg) 4 T
/-- For the thief all advantages in the limit of the claims are 0, so the limit is the size in BoundSpec. It lies far below the
chance with T corruptions. -/
def Small : Prop := ∀ (E : Evaluator) (F : Primitives E) T N (S : Finset Party) msg rel ε qH M, 1 ≤ T → #S = T →
  limit F T N (thief F T N S msg) rel ε qH M = Sizes.size qH M ε 0
/-- In the real game that goal is reached no more often than the goal at the opening, so the claims bound it too. -/
def Weaker : Prop := ∀ (E : Evaluator) (F : Primitives E) T N (A : Adversary F T N),
  (model F T N).adv (.random Query.law) ∅ ((model F T N).unapproved 0) A ≤ forge F T N .opened A

/-! ## The goal and the counts -/
/-- After up to T - 1 corruptions, the forger with unbounded time wins at each of the three moments with four calls of the hash.
It gives up if a corruption is refused, so each of them is served. -/
def Won : Prop := ∀ (E : Evaluator) (F : Primitives E) T N (C : Finset Party) msg, #C < T →
  let A : Adversary F T N := fun y => do
    let r ← falls F T N C.toList
    (fun f => if ∀ j ∈ C, (r j).isSome then f else { f with sig := Reuse.void }) <$> lifted F T N (breaker F T N y.1.pk msg)
  Bounded F T N A 4 #C ∧ forge F T N .opened A = 1 ∧ forge F T N .answered A = 1 ∧ forgeUnreleased F T N A = 1
/-- One statement for each set of at least T signers and each choice of attempts, where all blocks pass. -/
def Passing (p : ∀ (E : Evaluator) (_ : Primitives E) (_ _ : ℕ), Task → Finset Attempt → Bytes → Prop) : Prop :=
  ∀ E F T N t I msg, 1 ≤ T → T ≤ #t.signers → (∀ j ∈ t.signers, j.val < N) → I.Nonempty → (∀ a ∈ I, t.Has a) →
    (∀ table streams, E.passes (E.eval table streams)) → p E F T N t I msg
/-- The request goes to the signers of l, and then the parties of C are corrupted. The forger's signature does not count once
all signers have opened. It counts if one signer has not. It does not count if that signer is corrupted afterwards. -/
def Counts : Prop := Passing fun _ F T N t I msg =>
  let A (l C : Finset Party) : Adversary F T N := fun y => do
    let _ ← lifted F T N (requested F T N y.1.pk t I msg l.toList); let _ ← falls F T N C.toList
    lifted F T N (breaker F T N y.1.pk msg)
  forge F T N .opened (A t.signers ∅) = 0 ∧ ∀ j ∈ t.signers, forge F T N .opened (A (t.signers.erase j) ∅) = 1 ∧
    (2 ≤ T → forge F T N .opened (A (t.signers.erase j) {j}) = 0)
/-- The record of releases is filled in an honest run. All builds form fixed ciphertexts (Constant), which are wrong on each
key, and the coordinator reports v' to all signers. If v' is not the value that x holds, or y holds a bit that rejects, the
forger's signature counts. Otherwise it counts only when no attempt had a good challenge, so a forger that gives up in this
case never wins. Some attempt has a good challenge with positive chance, so the forger that does not give up fails with
positive chance. No claim bounds this chance by a number. -/
def Releases : Prop := Passing fun E F T N t I msg => ∀ x y, Constant E x y → ∀ v' : Fin P4,
  let opens := Release.nearest P4 (coefficients x 0) = v' ∧ Release.nearest P (coefficients y 0) = 0
  let chance := forgeUnreleased F T N fun i => lifted F T N do
    let _ ← stopped F T N (fun _ => v') i.1.pk t I msg t.signers; breaker F T N i.1.pk msg
  (¬ opens → chance = 1) ∧ (opens → chance < 1 ∧ forgeUnreleased F T N (fun i => lifted F T N do
    let c ← stopped F T N (fun _ => v') i.1.pk t I msg t.signers; let f ← breaker F T N i.1.pk msg
    pure (if ∃ a, (c a).isSome then f else { f with sig := Reuse.void })) = 0)
end Graupel.Adaptive.Control
