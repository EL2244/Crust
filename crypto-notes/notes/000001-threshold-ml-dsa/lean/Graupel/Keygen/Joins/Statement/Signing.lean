import Graupel.Keygen.Joins.Statement.Staged
import Graupel.Turns.Keys.Strong.Statement.Plain
/-! # Graupel with no dealer: plain forgery at a release, and lists of signatures

These are forms (i) and (ii) of Theorem 2 in proofs/graupel-strong.md for one committee and no resharing, in a coarser form, and plain
forgery at both counts. The one-more form and the response on request come with them. The game reads the first n signatures of a list.
The notions, caps and terms are those of Graupel.Turns.Keys.Statement.Graupel and Turns.Keys.Strong.Statement.Plain, the terms and limits
of key generation are those of Own, and Staged lists the limits of all forms, the first stored key and the sum over sessions among them. The
evaluator does not read the seed of the table, and it meets the premise of the ideal key generation, which an evaluator that passes no block
meets. Requests for a share count as messages.

The figures of proofs/graupel-keygen.md do not follow, since the constants are those of Whole and Links. Take one session, no restart, all advantages 0,
ε = 2 ^ (-130.91), 2 ^ 64 messages and no faults of the KEM. At 2 ^ 100 calls the bound is near 2 ^ (-128.8) for one honest party, 2 ^ (-126.3) for
17 and 2 ^ (-123.6) for 128, and near 2 ^ (-113.6) for 2 ^ 10 sessions of 128. At 2 ^ 128 calls it is near 2 ^ (-125.3), 2 ^ (-124.8) and 2 ^ (-123.2), where
that file has 2 ^ (-127.0). The count at a release asks for T honest parties, so at 17 of 25 it is never better than 2 ^ (-126.3) (computed). -/
noncomputable section
namespace Graupel.Keygen.Joins
open Classical Finset Function Common Common.Threshold
open Tamper (Change)
open Turns.Keys (graupel classicalTerms earlier outer machinery core)
open Turns.Keys.Strong (Plain.noting Plain.goal Plain.limit Plain.relay)
open IdealKeygen (Blind Correct)
variable {E : Evaluator} (F : Primitives E) (T N : ℕ) (C : Finset Party)

/-- The state of a party that has stored p. -/
def fresh (p : Secrets) : State E := ⟨p, fun _ => .idle, fun _ => none⟩
/-- The first n signatures of a list. -/
def first {H : Type} (n : ℕ) (a : H × Bytes × List Sig) : H × Bytes × List Sig := (a.1, a.2.1, a.2.2.take n)
/-- Plain forgery, and lists by points or by one more. -/
def plain : Form E (scheme F T N) Change Release.Entry (Forgery types) :=
  { dealt := graupel F T N C, model := model F T N, oracles := .alone, load := fresh, shared := (), change := id
    note := Tamper.Release.entries F T N, win := Release.goal F T N, out := id }
def lists (form : Turns.Keys.Strong.Form) (n : ℕ) : Form E (scheme F T N) Change Release.Marks.Mark Many :=
  { dealt := graupel F T N C, model := model F T N, oracles := .alone, load := fresh, shared := (), change := id
    note := Plain.noting F T N, win := Plain.goal F T N form, out := first n }
abbrev Signing.Always (p : ∀ (_ : Count) (E : Evaluator) (_ : Primitives E) (_ _ : ℕ) (_ : Finset Party), Prop) : Prop :=
  ∀ c E F T N C, Blind E → c.Fits T N C → p c E F T N C
/-- **The step to the games with stages.** -/
def Signing.Staged : Prop := Signing.Always fun c _ F T N C => let W := OnRequest.rule F T N
  (plain F T N C).Staged T N C c ∧ ((plain F T N C).held W).Staged T N C c ∧
  ∀ form n, (lists F T N C form n).Staged T N C c ∧ ((lists F T N C form n).held W).Staged T N C c
/-- **Plain forgery**, whole and on request. -/
def Signing.Unforgeable : Prop := Signing.Always fun c E F T N C => ∀ x ∈ generatorTerms, ∀ y ∈ classicalTerms, ∀ ε : ℝ, 0 ≤ ε → Correct E ε →
  let b (A : Turns.Keys.Forger F T N .ideal) (qH M : ℕ) :=
    bound (calls qH M) ε (outer F T N C .ideal A) (machinery F T N C x .ideal A) (core F T N C y .ideal A)
  (plain F T N C).Secure T N C c b ∧
  ((plain F T N C).held (OnRequest.rule F T N)).Secure T N C c fun A => b ((Turns.Keys.OnRequest.relay F T N .ideal C).run A)
/-- **Lists by points and by one more**, whole and on request. -/
def Signing.Lists : Prop := Signing.Always fun c E F T N C => ∀ x ∈ generatorTerms, ∀ y ∈ classicalTerms, ∀ ε : ℝ, 0 ≤ ε → Correct E ε →
  ∀ form n, let b (A : Turns.Keys.Strong.Plain.Caller F T N .ideal Many) (qH M : ℕ) :=
    Plain.limit F T N .ideal C form n x y (bound (calls (qH + form.calls * n) M) ε) A
  (lists F T N C form n).Secure T N C c b ∧
  ((lists F T N C form n).held (OnRequest.rule F T N)).Secure T N C c fun A => b ((Plain.relay F T N .ideal C).run A)
end Graupel.Keygen.Joins
