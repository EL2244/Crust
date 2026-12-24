import Graupel.Statement.Delivery.Attempt
/-! # Graupel: the games between luck and the generator's ideal game, and the hops

The chain runs from the real run, through the same run with random functions in place of the PRF, to the generator's
real game and its ideal game. In the run with random functions a plain probe checks that the evaluator is right for the
key, that the rejection test in the clear accepts, and that the response meets the tests of FIPS 204, and leaves out the
margins of decoding. -/
noncomputable section
namespace Graupel.Luck
open Classical Finset Function Common Common.Threshold Graupel.Control Graupel.Live
open Common (Game Layer Nothing)
variable {E : Evaluator} (F : Primitives E) (T N : ℕ) (C : Finset Party)

/-! ## An evaluator that decides from the streams -/
/-- The evaluator decides from the streams alone whether a block passes, and a block passes with chance at least p, where
p is not negative. -/
def Streamed (E : Evaluator) (p : ℝ) : Prop := 0 ≤ p ∧
  (∀ T T' α, E.passes (E.eval T α) ↔ E.passes (E.eval T' α)) ∧
  ∀ T, ENNReal.ofReal p ≤ (unif Streams).toOuterMeasure {α | E.passes (E.eval T α)}
/-- The reduction asks for eight blocks, and draws the key, Γ, the matrix, the challenge with its rank, the signers'
noise and their pads as the run does. It says whether the blocks of the batch pass, a challenge is good, the rejection
test accepts at attempt a, and the response in the clear meets the tests of FIPS 204. -/
def toGenerator (t : Task) (a : Attempt) : Prog Unit (fun _ : Unit => Streams × PlainBlock) Bool := do
  let blocks ← each 8 fun _ => call (R := fun _ : Unit => Streams × PlainBlock) ()
  let s ← sample testedKey; let Γ ← sample (roundedGamma (gammaCentre s)); let A ← sample (unif Mat)
  let pick ← sample challengeDraw
  let u ← sample (unif (Party → Use.Coins .wideNoise)); let u' ← sample (unif (Party → Use.Coins .narrowNoise))
  let P ← sample (unif (Party → Vec 6 Fq))
  let b := (blocks ⟨a.val / 7, by omega⟩).2; let y := sharesClear t.signers (nonce b a.position) u u'
  pure (decide ((∀ k : Fin 8, k.val ≤ t.extra.val → E.passes (E.eval anyTable (blocks k).1)) ∧ ∃ jc ∈ pick,
    (let r := rejectionTest b a.position jc.2 s Γ; r.2 (rangeOf r.1)) ∧ (responseClear t.signers A s y P jc.1 jc.2).Fits))

/-! ## The plain probe -/
/-- Asks the PRF for the noise of the second part of the nonce of attempt a at each signer (step B4). It says whether the
evaluator is right for the key, all signers hold attempt a after step W2 on one view, the rejection test in the clear
accepts, and the response meets the tests of FIPS 204. -/
def plainProbe (κ : Keys) (t : Task) (r : Record) (g : Config (scheme F T N)) (a : Attempt) : Prog Calls Calls.Ans Bool :=
  let ora (z : Oracle) : Prog Calls Calls.Ans z.Ans := call (Sum.inr z)
  match r.picks a, r.values a with
  | some (w, k, ct, c), some v' => do
    let B ← each 5 fun j => ora (.lockMatrix r.rid a ct (lockTag j v'))
    let got ← each 128 fun j => match (g.state j).run 1 with
      | .told _ _ _ live => match live a with
        | some (kept, _) =>
          let ask : Prog Calls Calls.Ans (Use.Coins .narrowNoise) :=
            call (Sum.inl (((j, j), PrfInput.coins j kept.string .narrowNoise ⟨r.rid, a, 0⟩) : PrfCall))
          some <$> ask
        | none => pure none
      | _ => pure none
    let F' := withCoins F fun j => { (default : Got) with narrow := (got j).getD 0 }
    pure (decide (E.Right κ ∧ ∃ (kept : Party → Kept E) (α : Streams) (view : Digest),
      let s : Scene E := ⟨κ, t.signers, fun j => (g.state j).secrets, kept, α, r.rid, view, F.hash (.values view r.values), a,
        w, k, c, v', B⟩
      (∀ j ∈ t.signers, (kept j).block = s.block ∧
        ∃ live, (g.state j).run 1 = .told t r.rid view live ∧ live a = some (kept j, ct, c)) ∧ s.Accepted ∧ s.Fits F'))
  | _, _ => pure false
/-- The layer of the reduction to the PRF, ended by the plain probe. -/
def toPlain (t : Task) (a : Attempt) : Layer (Given E) (Moves F T N) Record Unit PrfCall.Ans Bool :=
  { toPrf F T N C t a with last := fun r s => plainProbe F T N s.2 t r s.1.1 a }

/-! ## The games -/
variable (t : Task) (I : Finset Attempt) (msg : Bytes) (a : Attempt)
/-- The honest coordinator up to step W2, as an adversary. -/
def coordinator : Given E → Prog (Move (scheme F T N)) Move.Reply Record := fun y => firstRounds F T N y.1.pk t I msg
/-- The reduction to the PRF in the game with random functions. -/
def rfLuck : ℝ := (prf F false).chance fun _ => (toPrf F T N C t a).run (coordinator F T N t I msg) ()
/-- The plain probe in the same game. -/
def rfPlain : ℝ := (prf F false).chance fun _ => (toPlain F T N C t a).run (coordinator F T N t I msg) ()
variable (E) in
/-- The reduction to the generator in the generator's real and ideal games. -/
def genReal : ℝ := (generator true).chance fun _ => toGenerator (E := E) t a
variable (E) in
def genIdeal : ℝ := (generator false).chance fun _ => toGenerator (E := E) t a

/-! ## The hops -/
/-- With the PRF's real keys, the reduction plays the run itself, and its probe says that attempt a is lucky. -/
def Keeps : Prop := Honestly fun E F T N C t I msg => ∀ a, N ≤ 128 → a ∈ I →
  (prf F true).chance (fun _ => (toPrf F T N C t a).run (coordinator F T N t I msg) ()) ≤ luck F T N C t I msg

/-- The same with a loss inside the factor. -/
def IdealLess (n : ℕ) (rate : ℝ) (loss : Finset Party → Fin 7 → ℝ) : Prop := ∀ (E : Evaluator) (t : Task) p a,
  t.signers.Nonempty → #t.signers ≤ n → t.Has a → Streamed E p →
    (rate - loss t.signers a.position) * p ^ (t.extra.val + 1) ≤ genIdeal E t a

/-! ## The second form: no term for a heavy hint -/
/-- With random functions, a plain attempt is lucky except in the tails of the sums of noise: those of the lock and z
as a factor, and that of v as a term. -/
def SoundX (n : ℕ) (τ τv : ℝ) : Prop := Honestly fun E F T N C t I msg => ∀ a, N ≤ 128 → #t.signers ≤ n → a ∈ I →
  (1 - τ) * (rfPlain F T N C t I msg a - τv) ≤ rfLuck F T N C t I msg a
/-- On uniform residues, for one to n signers, the blocks pass, a challenge is good, the test accepts and the response
in the clear meets all tests of FIPS 204, the hint's included, with chance at least rate p ^ b. -/
def IdealX (n : ℕ) (rate : ℝ) : Prop := ∀ (E : Evaluator) (t : Task) p a, t.signers.Nonempty → #t.signers ≤ n → t.Has a →
  Streamed E p → rate * p ^ (t.extra.val + 1) ≤ genIdeal E t a
end Graupel.Luck
