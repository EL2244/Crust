import Graupel.Statement.Release.Claim
import Graupel.Witness.Reuse.Spec
/-! # Graupel: a control on two messages

An entry of the record excuses the request of its own run and no other. The variant below drops this tie, so that an entry
of a party, from any of its runs, excuses each request that this party finished.

The coordinator prepares one batch. It signs a first message with true reports, and then runs a second message to its last
round with the false value v + 1 on other attempts. The forger, who has unbounded time as in Spec, then signs one of the two.
Under the rule of Release.Game a signature on the second message counts, also when the first message was released. In the
variant the release of the first message excuses the second.

The claim is for alike builds that pass all blocks, and for at most four signers, whose noise on v stays inside the margin
of decoding under each hash and PRF. The figure 1 / 12 rests on the bounds 0.035 on the share of good challenges and 0.453 on
the chance to accept. Two requests for one message, and two batches, are not covered. -/
noncomputable section
namespace Graupel.Control
open Classical Finset Function Common Common.Threshold
variable {E : Evaluator} (F : Primitives E) (T N : ℕ)

/-- Steps W1 to W3 in run number run, on the attempts I of the batch b. The coordinator reports lie v for each value v. -/
def reported (run : ℕ) (lie : Fin P4 → Fin P4) (pk : PK) (t : Task) (b : Digest × Bodies) (I : Finset Attempt) (msg : Bytes) :
    Player F T N (ByParty Output) := Prog.bind (Reuse.openRun F T N step run pk t t.signers b.1 b.2 I msg) fun r =>
  round F T N run (.inr (.values fun a => (r.2.values a).map lie)) t.signers.toList
/-- True reports on m₁ in run 1, false ones on m₂ in run 2, and then the forger's signature on msg. -/
def afterTwo (t : Task) (I₁ I₂ : Finset Attempt) (m₁ m₂ msg : Bytes) : Adversary F T N := fun i => do
  let b ← prepare F T N t
  let _ ← reported F T N 1 id i.1.pk t b I₁ m₁
  let _ ← reported F T N 2 (· + 1) i.1.pk t b I₂ m₂
  breaker F T N i.1.pk msg
/-- The chance of a forgery in the variant, where the run of an entry need not be a run on the request. -/
def forgeLoose (C : Finset Party) (A : Adversary F T N) : ℝ := (Env.random Oracle.dist).Pr (Release.play F T N C A >>= fun r =>
  (model F T N).forged 4 (fun w f => ∀ y z, (model F T N).New w
    (fun c q => Finished F T N w y c q ∧ ∃ run, (c, run, z) ∈ r.2.2) true 4 f) r.1 r.2.1)

/-- Let δ be the chance that the evaluator is wrong for the key or the dealer's errors are long. A signature on the second
message counts with chance 1 - δ or more. A signature on the first message fails to count with chance 1 / 12 - δ or more,
and so does one on the second in the variant. ExcusesOften has an evaluator that meets the premises, which is no program. -/
def TwoMessages : Prop := Honestly fun E F T N C t I₁ m₁ => ∀ I₂ m₂ ε, I₂.Nonempty → (∀ a ∈ I₂, t.Has a) → Disjoint I₁ I₂ →
  m₁ ≠ m₂ → #t.signers ≤ 4 → N ≤ 128 → 0 ≤ ε → E.Correct ε → E.Alike → (∀ b, E.passes b) → let δ := ε + 2 ^ (-193 : ℝ)
  1 - δ ≤ Release.forge F T N C (afterTwo F T N t I₁ I₂ m₁ m₂ m₂) ∧
  Release.forge F T N C (afterTwo F T N t I₁ I₂ m₁ m₂ m₁) ≤ 1 - (1 / 12 - δ) ∧
  forgeLoose F T N C (afterTwo F T N t I₁ I₂ m₁ m₂ m₂) ≤ 1 - (1 / 12 - δ)
end Graupel.Control
