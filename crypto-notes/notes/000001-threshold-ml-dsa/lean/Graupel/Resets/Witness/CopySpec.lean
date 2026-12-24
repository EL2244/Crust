import Graupel.Resets.Statement.Claim
import Graupel.Witness.Reuse.Spec
/-! # Graupel under copies: a control in which the budget is struck out

The static control in Witness/Reuse changes the parties' code, so that a party may open an attempt twice, and gives a
coordinator that then recovers the signing key. Here the parties run the real code, and the same coordinator gets the
same effect from copies. A relay carries its moves into the game with copies. Each request to sign goes to a new copy of
the party's process as it stands after the step on the bodies, so the attempt is still unused there.

The claims compare two games that differ in the budget alone. Without the budget, the coordinator forges at least as often
as it recovers the key in the static control. With the budget, it never wins. It makes no search, and it uses no
state of a corrupt party. All its signers are honest.

No claim bounds the chance that the lock opens twice from below by a number, so no rate of forgery follows. The control
hits all signers. It does not show that each clause of the budget is needed, or that a weaker budget fails. -/
noncomputable section
namespace Graupel.Resets.Copy
open Classical Finset Function Common
open Common (Game)
open Graupel.Control (Opens)
open Graupel.Reuse (schemeOf stepCut reuse recovers twice Signers)
variable {E : Evaluator} (F : Primitives E) (T N : ℕ) (C : Finset Party)

/-! ## The game without the budget -/
/-- The game of Statement.Game, with the rule keep on the last state in place of the budget and the caps. -/
def gameWith (keep : World E → Prop) (k : Count) : Game (Given E) Move.Reply (Bytes × Sig) :=
  .on Oracle.dist ((fun y => (y.1, y.2, ())) <$> opening F T N C call)
    (hosting C call fun p x u => (·, u) <$> primitives F p.keys x) fun f g =>
      (fun ok => decide (ok ∧ ¬ g.1.Signed F C k f.1 ∧ keep g.1)) <$> accepts (fun x => call (Oracle.H x)) 55 g.1.table.pk f.1 f.2
/-- The caps on blocks and attempts. -/
def Capped (w : World E) : Prop := w.blocks ≤ 2 ^ 64 ∧ w.attempts.ncard ≤ 2 ^ 60
/-- The chance that A forges within the caps, whether or not it keeps the budget. -/
def forgeFree (k : Count) (A : Adversary E) : ℝ := (gameWith F T N C Capped k).chance A

/-! ## The relay -/
abbrev Player := Prog Move Move.Reply
/-- The number of the process that serves run ρ of signer j. The processes of run 0 are made first, in the order of the
list of signers, then those of run 1, and so on. -/
def slot (t : Task) (ρ : ℕ) (j : Party) : ℕ := ρ * #t.signers + t.signers.toList.idxOf j
/-- The moves for one command or message to party j in run ρ. A command to start draws a string and starts a process. A
request to sign copies the party's process of run 0 and goes to the copy. A message goes to the process of its run. -/
def hand (t : Task) (ρ : ℕ) (x : Threshold.Command types ⊕ Input) (j : Party) : Player Output :=
  match x with
  | .inl (.other (.inl t')) => do call (Move.start ⟨j, ← sample (unif Seed), t'⟩)
  | .inl (.sign ⟨_, signers, msg, .inr (rid, I)⟩) => do
      let _ ← call (Move.copy (slot t 0 j)); call (Move.feed (slot t ρ j) ρ (.sign signers rid I msg))
  | .inl _ => pure .refused
  | .inr x => call (Move.feed (slot t ρ j) ρ x)
/-- The relay answers the moves of the static game by moves of the game with copies. -/
def relay (t : Task) : (x : Threshold.Move (schemeOf F T N stepCut)) → Player x.Reply
  | .oracle z => call (Move.oracle z)
  | .step j ρ x => (fun y => some (y, notes y)) <$> hand t ρ x j
  | .corrupt _ | .ideal .. => pure none
/-- The coordinator of the static control behind the relay. It prepares one batch, signs m1 and m2 on the attempt a, and
signs m3 with the vector that the two candidate signatures give. -/
def copier (t : Task) (a : Attempt) (m1 m2 m3 : Bytes) : Adversary E := fun y =>
  (fun f => (f.msg, f.sig)) <$> (reuse F T N stepCut y.1.pk t a m1 m2 m3).via (relay F T N t)

/-! ## Claims -/
/-- With the budget and the caps as its rule, the game above is the real game. -/
def Same : Prop := ∀ (E : Evaluator) (F : Primitives E) T N C k,
  gameWith F T N C (fun w => w.Budget C ∧ Capped w) k = game F T N C k
/-- Without the budget, the adversary forges at each count at least as often as the coordinator recovers s1 in the
static control, on keys that meet any condition P. -/
def Forges : Prop := ∀ (E : Evaluator) (F : Primitives E) T N C t a m1 m2 m3 P k, Signers T N C t a → m3 ≠ m1 → m3 ≠ m2 →
  recovers F T N stepCut P C t a m1 m2 ≤ forgeFree F T N C k (copier F T N t a m1 m2 m3)
/-- So with builds that meet Evaluator.Alike, it forges at least as often as the lock opens twice in the static control, with all noise inside the margins of decoding,
on challenges that differ by a unit, less the evaluator's error and the chance of long errors of the dealer. -/
def Often : Prop := ∀ (E : Evaluator) (F : Primitives E) T N C t a m1 m2 m3 ε k, Signers T N C t a → m3 ≠ m1 → m3 ≠ m2 →
  N ≤ 128 → 0 ≤ ε → E.Correct ε → E.Alike →
  twice F T N C t a m1 m2 - (ε + 2 ^ (-193 : ℝ)) ≤ forgeFree F T N C k (copier F T N t a m1 m2 m3)
/-- In the example of the static control, the chance of recovering a key that the vector 0 does not open is positive, and
the adversary forges without the budget at least that often. The example's evaluator holds its plaintexts in the clear,
and passes one block on few tables. -/
def Reached : Prop := ∃ (E : Evaluator) (F : Primitives E), E.Correct (2 ^ (-256 : ℝ)) ∧ E.Alike ∧
  ∀ T N C t a m1 m2 m3 k, Signers T N C t a → N ≤ 128 → m1 ≠ m2 → m3 ≠ m1 → m3 ≠ m2 →
    let chance := recovers F T N stepCut (fun κ => ¬ Opens κ.table.pk 0) C t a m1 m2
    0 < chance ∧ chance ≤ forgeFree F T N C k (copier F T N t a m1 m2 m3)
/-- In the real game the same adversary never wins, at any count. If it has a vector to sign with, then two copies of each
signer took requests in different runs, so no signer is good. -/
def Refused : Prop := ∀ (E : Evaluator) (F : Primitives E) T N C t a m1 m2 m3 k, Signers T N C t a →
  forge F T N C k (copier F T N t a m1 m2 m3) = 0
/-- The adversary makes at most 2 ^ 17 oracle calls and at most 2 ^ 17 other moves. -/
def Short : Prop := ∀ (E : Evaluator) (F : Primitives E) T N t a m1 m2 m3,
  Bounded (copier F T N t a m1 m2 m3) (2 ^ 17) (2 ^ 17)
def Claims : Prop := Same ∧ Forges ∧ Often ∧ Reached ∧ Refused ∧ Short
end Graupel.Resets.Copy
