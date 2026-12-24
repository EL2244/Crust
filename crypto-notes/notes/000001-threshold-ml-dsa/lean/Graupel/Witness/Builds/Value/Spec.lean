import Graupel.Statement.Liveness
/-! # Graupel: a control on builds that form the encryption of v differently

The premise on the evaluator lets two honest builds form different encryptions of v, as long as both hold v. The pads on
v read a hash of that ciphertext, so such builds name different pads, which do not cancel. The variant below cuts this
one rule. It is the real game with a hash that gives one value on all ciphertexts. The run ends with step W2. The hash also
names the noise on v there, which does no harm, and its later uses play no part.

Two of four parties sign, at threshold 2, and a third party is corrupt and silent. One signer adds the challenge c to the
half c1 of its encryption of v. In the variant the pads cancel, and the sum of the two shares of v is off by c times that
signer's weighted share. With the corrupt share, this is one half of c times the opening key ok. The value v lies on
multiples of 256, so the low eight bits of the sum show one coefficient of c ok modulo 2. The noise on v is at most 29 at
each signer, and the margin for the sum is 64. So the reading is right on each live attempt, under each PRF.

This is a leak and no forgery. Each live attempt gives one linear equation modulo 2 on 256 of the 15,360 ternary
coefficients of ok, and 256 independent equations would fix which of these coefficients are 0. It is not proved here that
the challenges of a run are independent modulo 2 and of the key, or what an attacker gains from these values. No claim
shows that a build which runs the circuit makes this change.

The claims separate the variant from the rule in one game, where the pads on v are uniform. For an evaluator that passes
all blocks, the coordinator reads 20 or more values with chance at least 1 / 7 less ε in the variant. With the rule it
gets 20 or more answers and is right on all of them with chance at most 2 ^ (-20), beside the chance of a collision of the hash. This bound is for the one
written coordinator, and is no claim of secrecy against others. -/
noncomputable section
namespace Graupel.Builds.Value
open Classical Finset Function Common Common.Threshold Graupel.Control
variable {E : Evaluator} (F : Primitives E)

/-! ## The builds and the hash -/
/-- Party 1 forms the encryption of v as party 0 does, and adds the challenge c to its half c1. -/
def Apart (E : Evaluator) : Prop := ∀ T b k c, E.valueAt 1 T b k c = E.valueAt 0 T b k c + (0, challengeElement c)
/-- The variant: the hash gives one value on all ciphertexts. -/
def Ignores : Prop := ∀ ct ct', F.hash (.ciphertext ct) = F.hash (.ciphertext ct')
/-- F, with the table u in place of the PRF's pads on v. The one pair of signers reads these pads. -/
def padded (u : Digest × Attempt × Digest → ValueShare) : Primitives E := ⟨F.hash, fun k x => match x with
  | .pad _ _ .value c => u (c.view, c.attempt, c.ciphertexts)
  | x => F.prf k x⟩

/-! ## The coordinator -/
/-- Parties 0 and 1 sign, on a batch of eight blocks, which has 56 attempts. -/
def pair : Task := ⟨{0, 1}, 7⟩
/-- Preprocessing and step W1 on all attempts, as in Control.signing. The result holds the openers for step W2, and the
challenge of each attempt that has a good one. -/
def opening (pk : PK) (msg : Bytes) : Player F 2 4 ((Attempt → ByParty Opener) × ByAttempt Pick) := do
  let run {β : Type} (p : Code E β) := asks F 2 4 (p.via (primitives F fun _ => 0))
  let ((rid, x), r) ← requested F 2 4 pk pair univ msg pair.signers.toList
  let o ← run (each 56 fun a => each 128 fun j => unmask r j a)
  let μ ← run (digest shake pk msg)
  (o, ·) <$> run (each 56 fun a => openAll pair.signers (fun j o => oracle (.wCommit rid a j o)) (x a).2 (o a) >>= fun
    | none => pure none
    | some streams => pickChallenge pk.A μ ((x a).1 - ∑ j ∈ pair.signers, (streams j).getD 0))
/-- The bit says whether the multiple of 128 nearest to x is odd. -/
def half (x : ValueShare) : ZMod 2 := ((x.val + 64) / 128 : ℕ)
/-- Removes from the sum of the shares what the corrupt share gives, and reads the bit. (Q + 1) / 2 is one half modulo Q. -/
def reading (share : RQ) (c : Challenge) (sum : ValueShare) : ZMod 2 :=
  let u : ZQ := ((Q + 1) / 2 : ℕ) * coefficients (challengeElement c * share) 0
  half (sum + (2 ^ 8 * P4 * u.val / Q : ℕ))
/-- For some attempts, the challenge and a bit. -/
abbrev Guess := ByAttempt (Challenge × ZMod 2)
/-- The challenge and the reading, for each attempt on which both signers answered step W2. -/
def guess (share : RQ) (picks : ByAttempt Pick) (y : ByParty Output) : Guess := fun a => do
  let c ← picks a; let s ← sharesIn (y 0) a; let s' ← sharesIn (y 1) a
  pure (c.2, reading share c.2 (s + s'))
/-- An honest run up to step W2, and the guess. -/
def spy (pk : PK) (share : RQ) (msg : Bytes) : Player F 2 4 Guess := do
  let r ← opening F pk msg
  guess share r.2 <$> Control.round F 2 4 1 (.inr (.openers r.1)) pair.signers.toList

/-! ## The game -/
/-- An event reads the guess and the parties' last states. -/
abbrev Event (E : Evaluator) := Guess → (Party → State E) → Prop
/-- The real game, in which party 3 is corrupt and the coordinator gets its share. -/
def game (win : Event E) (msg : Bytes) : Prog Oracle Oracle.Ans Prop :=
  (model F 2 4).game {3} (fun x g => pure (win x g.state)) fun y =>
    (y.2 (3 : Party)).elim (pure fun _ => none) fun s : State E => spy F y.1.pk s.secrets.share msg
/-- The chance of an event in the real game. -/
def real (win : Event E) (msg : Bytes) : ℝ := (Env.random Oracle.dist).Pr (game F win msg)
/-- The chance in the same game when the pads on v are uniform, as they are for an ideal PRF. -/
def ideal (win : Event E) (msg : Bytes) : ℝ := (Env.random Oracle.dist).Pr do
  game (padded F (← sample (unif (Digest × Attempt × Digest → ValueShare)))) win msg
/-- Both signers answered n or more attempts. -/
def Answered (n : ℕ) : Event E := fun x _ => n ≤ #{a | (x a).isSome}
/-- Coefficient 0 of c x, centred and read modulo 2. For x = ok it is a signed sum of the first 256 coefficients of ok,
with the coefficients of c as weights. -/
def form (c : Challenge) (x : RQ) : ZMod 2 := (coefficients (challengeElement c * x) 0).valMinAbs
/-- Both signers answered n or more attempts, and each bit is right. The shares of parties 0 and 1 lie at the points 1
and 2 of the dealer's line, so twice the first less the second is ok. -/
def Right (n : ℕ) : Event E := fun x s =>
  Answered n x s ∧ ∀ a, ∀ y ∈ x a, y.2 = form y.1 (2 * (s 0).secrets.share - (s 1).secrets.share)
/-- The encryption of v that a party formed in step W2 for attempt a. -/
def formed (s : State E) (a : Attempt) : Option Ciphertext := match s.run 1 with
  | .told _ _ _ live => (live a).map fun k => E.valueAt s.secrets.id s.secrets.table k.1.block a.position k.2.2
  | _ => none
/-- On some attempt the signers formed different encryptions of v with one hash. -/
def Collision : Event E := fun _ s => ∃ a, ∃ ct ∈ formed (s 0) a, ∃ ct' ∈ formed (s 1) a,
  ct ≠ ct' ∧ F.hash (.ciphertext ct) = F.hash (.ciphertext ct')

/-! ## Claims -/
/-- The change needs little room. It adds at most 2 ^ (-143) to the bound on the error of ct_v, where the premise allows
2 ^ (-118.55). -/
def Small : Prop := ∀ ok ct c r cap B, (∀ i, |ok i| ≤ 1) → GoodChallenge c → 0 ≤ B → HoldsConstant (phase ok ct) r cap B →
  HoldsConstant (phase ok (ct + (0, challengeElement c))) r cap (B + 2 ^ (-143 : ℝ))
/-- Builds can differ in this way inside the premise. The example passes all blocks and is no program. -/
def Differ : Prop := ∃ E : Evaluator, E.Correct (2 ^ (-990 : ℝ)) ∧ (∀ b, E.passes b) ∧ Apart E
/-- In the variant, the coordinator is right on all attempts that the signers answer, unless the evaluator is wrong for the
key. This holds under each PRF, in the real game and with uniform pads. -/
def Shows : Prop := ∀ (E : Evaluator) (F : Primitives E) n msg ε, Apart E → Ignores F → 0 ≤ ε → E.Correct ε →
  real F (Answered n) msg - ε ≤ real F (Right n) msg ∧ real F (Answered n) msg - ε ≤ ideal F (Right n) msg
/-- If all blocks pass, the signers answer 20 or more attempts with chance 1 / 7 or more, under each hash and PRF. The
figure rests on the bound 0.035 on the share of good challenges. At the sampled share, about 0.69, nearly all 56 attempts
are answered, which is not proved here. -/
def Often : Prop := ∀ (E : Evaluator) (F : Primitives E) msg, (∀ b, E.passes b) → 1 / 7 ≤ real F (Answered 20) msg
/-- With uniform pads the same reading is a guess, unless the hash collides. -/
def Hidden : Prop := ∀ (E : Evaluator) (F : Primitives E) n msg, Apart E →
  ideal F (Right n) msg ≤ 1 / 2 ^ n + real F (Collision F) msg
/-- Under some hash there is no such collision. It reads 256 coefficients of the half c1. -/
def Met : Prop := ∀ E : Evaluator, Apart E → ∃ hash, ∀ prf msg, real (E := E) ⟨hash, prf⟩ (Collision ⟨hash, prf⟩) msg = 0
/-- The hash h, with the one rule cut. -/
def cut (h : HashInput E → Digest) : HashInput E → Digest | .ciphertext _ => 0 | x => h x
/-- The claims together, for one evaluator inside the premise and each hash and PRF. With the rule cut the coordinator gets
20 or more answers and is right on all of them with chance 1 / 8 or more. With the rule this chance is at most 2 ^ (-20),
beside a collision. -/
def Splits : Prop := ∃ E : Evaluator, E.Correct (2 ^ (-990 : ℝ)) ∧ Apart E ∧ (∀ b, E.passes b) ∧ ∀ hash prf msg,
  1 / 8 ≤ ideal (E := E) ⟨cut hash, prf⟩ (Right 20) msg ∧ 1 / 8 ≤ real (E := E) ⟨cut hash, prf⟩ (Right 20) msg ∧
  ideal (E := E) ⟨hash, prf⟩ (Right 20) msg ≤ 1 / 2 ^ 20 + real (E := E) ⟨hash, prf⟩ (Collision ⟨hash, prf⟩) msg
/-- The hash h, with the table t on ciphertexts. -/
def tabled (h : HashInput E → Digest) (t : Ciphertext → Digest) : HashInput E → Digest | .ciphertext ct => t ct | x => h x
/-- If the hash is a uniform table on ciphertexts, which the evaluator does not read, such a collision is rare. -/
def Rare : Prop := ∀ (E : Evaluator) (F : Primitives E) msg, (Env.random Oracle.dist).Pr (sample (unif (Ciphertext → Digest)) >>= fun t =>
  game ⟨tabled F.hash t, F.prf⟩ (Collision ⟨tabled F.hash t, F.prf⟩) msg) ≤ 56 / 2 ^ 512
/-- The values are fair bits of ok. For n ternary polynomials that are independent modulo 2, a guess that is fixed before
the dealer draws ok is right with chance 2 ^ (-n). -/
def Fair : Prop := ∀ n (c : Fin n → Challenge) (b : Fin n → ZMod 2), (∀ i k, |c i k| ≤ 1) →
  LinearIndependent (ZMod 2) (fun i k => (c i k : ZMod 2)) →
    rowsOk.secret.toOuterMeasure {ok | ∀ i, form (c i) (ringElement ok) = b i} = 1 / 2 ^ n
/-- The coordinator makes at most 2 ^ 15 moves, oracle calls and messages together. -/
def Short : Prop := ∀ (E : Evaluator) (F : Primitives E) pk share msg, Law.Calls (fun _ => true) (spy F pk share msg) (2 ^ 15)
def Claims : Prop := Small ∧ Differ ∧ Shows ∧ Often ∧ Hidden ∧ Met ∧ Splits ∧ Fair ∧ Short
end Graupel.Builds.Value
