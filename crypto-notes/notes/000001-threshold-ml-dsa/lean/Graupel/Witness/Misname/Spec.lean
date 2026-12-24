import Graupel.Witness.Reuse.Spec
/-! # Graupel: a control in which a party does not test the signer set of a request

In step W1 a party tests that the request names the signers of the batch. The variant below cuts that one test. A
coordinator can then name one more honest party in the request, and never speak to it. The signers of the batch sign as
in an honest run. The message does not count as signed, since one honest party that the request names did not open. So
the signature is a forgery at level 4 of the hierarchy, and it comes as often as an honest run gives a signature. In the
real game the signers refuse the request. -/
noncomputable section
namespace Graupel.Misname
open Classical Finset Function Common Common.Threshold Graupel.Control Graupel.Live Graupel.Reuse
variable {E : Evaluator} (F : Primitives E) (T N : ℕ)

/-- Step W1 reads the signers of the batch in place of those that the request names. Every other step is that of step. -/
def stepLax (s : State E) (r : ℕ) : Input → Code E (Output × State E)
  | .sign named rid I msg => step s r (.sign (match s.batch rid with | some (.ready t ..) => t.signers | _ => named) rid I msg)
  | x => step s r x
/-- The first candidate that the verifier accepts. -/
def firstValid (pk : PK) (msg : Bytes) (σ : ByAttempt Sig) : Prog Oracle Oracle.Ans Sig :=
  (fun ok => (((List.finRange 56).find? fun a => decide (ok a)).bind σ).getD void) <$>
    each 56 fun a => (σ a).elim (pure False) (accepts (fun x => call (Oracle.H x)) 55 pk msg)
/-- An honest coordinator whose request also names the party j. It gives up if a signer does not answer. -/
def misname (st : State E → ℕ → Input → Code E (Output × State E)) (pk : PK) (t : Task) (j : Party) (I : Finset Attempt)
    (msg : Bytes) : PlayerOf F T N st (Forgery types) := do
  let b ← prepareOf F T N st t
  let r ← openRun F T N st 1 pk t (insert j t.signers) b.1 b.2 I msg
  let σ ← closeRun F T N st 1 pk t r.2
  (⟨⟨pk, committee T N⟩, msg, ·⟩) <$> asksOf F T N st (if Answered t.signers r.1 then firstValid pk msg σ else pure void)

/-- In the variant, the adversary forges at least as often as an honest run of the real game gives a signature. -/
def Forges : Prop := Honestly fun _ F T N C t I msg => ∀ j ∉ t.signers, j ∉ C →
  delivery F T N C t I msg ≤ forgeOf F T N stepLax C fun y => misname F T N stepLax y.1.pk t j I msg
/-- In the real game the same adversary never forges, at either moment. -/
def Refused : Prop := Honestly fun _ F T N C t I msg => ∀ j ∉ t.signers, ∀ moment,
  forge F T N moment C (fun y => misname F T N step y.1.pk t j I msg) = 0
/-- The adversary makes at most 2 ^ 15 oracle calls and sends at most 2 ^ 15 messages. -/
def Short : Prop := ∀ (E : Evaluator) (F : Primitives E) T N t j I msg,
  Bounded F T N (fun y => misname F T N step y.1.pk t j I msg) (2 ^ 15) (2 ^ 15)
def Claims : Prop := Forges ∧ Refused ∧ Short
end Graupel.Misname
