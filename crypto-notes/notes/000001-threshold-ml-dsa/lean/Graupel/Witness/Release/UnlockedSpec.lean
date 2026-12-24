import Graupel.Statement.Release.Claim
import Graupel.Witness.Misname.Spec
/-! # Graupel: a control in which the lock is cut

In step W3 each party masks its share of z with a string, and the lock gives the string away only on the true value and
an accepting bit. The variant below cuts the lock. It answers each call for a matrix of the lock with the matrix 0, so that
the lock holds the strings under noise alone. The parties' code does not change.

The coordinator below runs one request honestly, except that it reports lie v for the value v. It corrupts nobody and makes
no search. In the variant the reports v + 1 give it a valid signature on a message with no released attempt, which is a
forgery at a true release and none at the last message. In the real game it nearly never forges, whatever it reports: a
false value or a rejecting bit keeps the lock shut, and a true value with an accepting bit releases the message.

The claims are for evaluators that pass all blocks, and the one shown is no program. Forges and Refused ask for at most four
signers, for whom the noise on v and on z stays inside the margins of decoding under each PRF. Forges also takes the noise
off the lock, and Refused is for one attempt. The variant cuts the whole lock, and no claim gives a forgery with its part
on v or its part on the bit cut alone. -/
noncomputable section
namespace Graupel.Unlocked
open Classical Finset Function Common Common.Threshold Graupel.Control Graupel.Live
variable {E : Evaluator} (F : Primitives E) (T N : ℕ)

/-- The oracles of the variant. -/
def flat : (z : Oracle) → Prog Oracle Oracle.Ans z.Ans | .lockMatrix .. => pure (0 : LockMatrix) | z => call z
/-- The chance of an event in the variant. -/
def inVariant (p : Prog Oracle Oracle.Ans Prop) : ℝ := (Env.random Oracle.dist).Pr (p.via flat)
/-- F, with the bytes 255 for the noise on the lock, which give the noise 0. -/
def calm : Primitives E := ⟨F.hash, fun k x => match x with
  | .coins _ _ .lockNoise _ => fun _ _ _ => 255
  | x => F.prf k x⟩
/-- An honest run with the reports lie v. The result is the first candidate that the verifier accepts. -/
def liar (t : Task) (I : Finset Attempt) (msg : Bytes) (lie : Fin P4 → Fin P4) : Adversary F T N := fun i => do
  let r ← firstRounds F T N i.1.pk t I msg
  let σ ← lastRound F T N i.1.pk t { r with values := fun a => (r.values a).map lie }
  (⟨⟨i.1.pk, committee T N⟩, msg, ·⟩) <$> asks F T N (Misname.firstValid i.1.pk msg σ)
/-- The chance that the coordinator forges at a true release in the variant, with the reports v + 1. -/
def forgeFlat (C : Finset Party) (t : Task) (I : Finset Attempt) (msg : Bytes) : ℝ :=
  inVariant (Release.play F T N C (liar F T N t I msg (· + 1)) >>= fun r => Release.goal F T N r.2.2 r.1 r.2.1)

/-- With the lock cut, the coordinator forges with at least the chance of a lucky attempt in the real game, unless the
evaluator is wrong for the key or the dealer's errors are long. -/
def Forges : Prop := Honestly fun E F T N C t I msg => ∀ ε, #t.signers ≤ 4 → N ≤ 128 → 0 ≤ ε → E.Correct ε → E.Alike →
  (∀ b, E.passes b) → luck F T N C t I msg - (ε + 2 ^ (-193 : ℝ)) ≤ forgeFlat (calm F) T N C t I msg
/-- For some evaluator inside the premise, and each hash and honest setting, some PRF gives such a forgery with chance
1 / 50,001 or more. The PRF is chosen by averaging for each hash, setting and message, and is not secure. -/
def Often : Prop := ∃ E : Evaluator, E.Correct (2 ^ (-990 : ℝ)) ∧ E.Alike ∧ (∀ b, E.passes b) ∧ ∀ hash T N C t I msg,
  #C < T → T ≤ #t.signers → #t.signers ≤ 4 → N ≤ 128 → (∀ j ∈ t.signers, j.val < N ∧ j ∉ C) → I.Nonempty → (∀ a ∈ I, t.Has a) →
    ∃ prf, 1 / 50001 ≤ forgeFlat (calm (E := E) ⟨hash, prf⟩) T N C t I msg
/-- With the lock in place, the coordinator forges with chance ε + 2 ^ -26 at most, for each map of reports and under each
hash and PRF, those of Often among them. -/
def Refused : Prop := Honestly fun E F T N C t I msg => ∀ ε, #I = 1 → #t.signers ≤ 4 → N ≤ 128 → 0 ≤ ε → E.Correct ε → E.Alike →
  (∀ b, E.passes b) → ∀ lie, Release.forge F T N C (liar F T N t I msg lie) ≤ ε + 2 ^ (-26 : ℝ)
/-- In the variant the coordinator never forges at the last message. -/
def NotLast : Prop := Honestly fun E F T N C t I msg => (∀ b, E.passes b) → ∀ lie,
  inVariant ((model F T N).game C (goal F T N .answered) (liar F T N t I msg lie)) = 0
/-- The coordinator makes at most 2 ^ 15 oracle calls and sends at most 2 ^ 15 messages. -/
def Short : Prop := ∀ (E : Evaluator) (F : Primitives E) T N t I msg lie,
  Bounded F T N (liar F T N t I msg lie) (2 ^ 15) (2 ^ 15)
def Claims : Prop := Forges ∧ Often ∧ Refused ∧ NotLast ∧ Short
end Graupel.Unlocked
