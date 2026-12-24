import Graupel.Statement.Strong.Release.Game
import Graupel.Witness.Release.Spec
/-! # Graupel: controls for the strong and one-more games at a true release

The first two claims hold for each adversary and each evaluator, and they carry earlier controls over. By LaterForms the
wins of Witness/Strong and Witness/OneMore are wins here: one signature with no signing run, two signatures with one hash,
and 57 signatures after a run on 56 attempts or fewer. By OneIsPlain the bounds of Witness/Release on the chance of plain
forgery hold for one signature in the one-more game, and its wins are wins of the strong game. Among them FalseValue and
ApartInside give wins and Excuses gives a loss under the premise Correct. These claims read only whether some attempt on
the message is released. EachSpec tests the record attempt by attempt.

The last claim tests the excuse of the strong game under the premise. It has content for a run with one pick alone. Its
program B sees the key and the picks and not the last messages, so the signature of an honest coordinator is no instance.
HonestLoses in PointSpec shows that a lucky honest run ends with a valid signature that does not win the strong game.

No claim in this folder wins a broken variant of the protocol on a message that has a released attempt. The forgery with
the lock cut out (Witness/Release/UnlockedSpec) carries over as a plain forgery alone, and each other win uses a forger with unbounded
time. -/
noncomputable section
namespace Graupel.Control
open Classical Finset Function Common Common.Threshold
open Graupel.Release

/-- Each win at the last message is a win at a true release, in both games. So a released attempt is an answered one, and
a hash in the record is that of some answered attempt. -/
def LaterForms : Prop := ∀ (E : Evaluator) (F : Primitives E) T N C,
  (∀ A, forgeMore F T N C A ≤ Marks.forgeMore F T N C A) ∧ ∀ A, forgeStrong F T N C A ≤ Marks.forgeStrong F T N C A
/-- With one signature, the one-more game is the plain game at a true release, and the strong game is no harder. -/
def OneIsPlain : Prop := ∀ (E : Evaluator) (F : Primitives E) T N C (A : Adversary F T N),
  Marks.forgeMore F T N C (fun y => (fun f => (f.origin, f.msg, [f.sig])) <$> A y) = Release.forge F T N C A ∧
  Release.forge F T N C A ≤ Marks.forgeStrong F T N C fun y => (fun f => (f, f.sig)) <$> A y
/-- Let all blocks pass and the builds be alike. After a lucky run with true reports, a signature with the hash that the
attempts picked does not meet the first goal, however it is computed, unless the evaluator is wrong for the key or the
dealer's errors are long. The event asks all picks of the run to be that hash, which is no limit for a run on one
attempt. -/
def ExcusesPick : Prop := Honestly fun E F T N C t I msg => ∀ ε, N ≤ 128 → 0 ≤ ε → E.Correct ε → E.Alike → (∀ b, E.passes b) →
  ∀ B : PK → ByAttempt Pick → Prog Oracle Oracle.Ans Sig, Marks.success F T N
    (fun l r g => (· ∧ ∀ a, ∀ c ∈ r.1 a, r.2.sig.ct = List.ofFn c.1) <$> Marks.unmarked F T N l r.2 g) C
    (fun y => do
      let c ← stopped F T N id y.1.pk t I msg t.signers
      (fun σ => (c, (⟨⟨y.1.pk, committee T N⟩, msg, σ⟩ : Forgery types))) <$> asks F T N (B y.1.pk c)) ≤
    1 - (Live.luck F T N C t I msg - (ε + 2 ^ (-193 : ℝ)))
end Graupel.Control
