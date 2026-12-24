import Graupel.Adaptive.Keygen.Statement.Lower
import Graupel.Adaptive.Keygen.Statement.Pads
/-! # Key generation under adaptive corruption, part (b): the guess leaves the term on key-only forgery

The forger oblivious makes no guess. All parties run their own code on dummy secrets, and the forger adds an offset under the
pads of round 23, so that the stored vector t is that of its challenge. The least honest party carries the offset. When this
party falls, one of its unread pads takes the offset to the next one. From the first store on, signing is simulated with no key.

The claim is for the game of Pads, over the ideal engine of Game, to which no claim leads from the lattice engine. So step 7 of the proof of Theorem B(b) in
proofs/adaptive-graupel.md and its terms are not here. The forger draws its dummy key given that both bits are 1, so the factor 1 / p_bit of that proof is not
here. It plants the seed ρ in the engine's first coin, so the search for ρ of that proof is not here.

*Limits.* The terms a₀, a₁ and a₂ bound the largest over the guesses. The factor exp (640 * 2 ^ (-11.7)) under the root costs 0.28
bit, where the factor of that proof costs 0.17 (computed). The factor T stays on longRate + 2 ^ (-20) times a second key-only term, and the gain rests on a small longRate
(Rare proves 1/39, and that proof takes 2 ^ (-13) from measured draws). All solvers take exact Gaussian draws, and they draw the coins of a party given its draws. No code for this is
written. On the tape of the samplers' bytes it is a draw of up to 20 table values given their weighted sum, about 2 ^ 76 table
draws at 127 parties by rejection (estimated), and on other tapes it can be a hard inversion. BackCosts counts calls alone. -/
noncomputable section
namespace Graupel.Adaptive.Keygen.Back
open Classical Finset Function Common Common.Lattice Common.Threshold Graupel.Falls
open Graupel.Keygen.Whole (Held Names Made Draw Place Point Padded View Halves Public Stream Coin handed honest lead checks price)
variable (T N : ℕ) (loads : Table → Prop) (D : Tape) {E : Evaluator} (F : Primitives E) (c : Count)

/-! ## Exact draws -/
open Graupel.Keygen.Whole in
/-- The draws of Table 3 of specs/graupel-keygen.md as exact Gaussians. -/
def exact : PMF Draw := do
  pure ⟨← gaussVec fun _ => Keygen.Whole.wide, ← gaussVec fun _ => 2 ^ 54 * gammaWidth, ← gaussVec maskWidth, ← gaussVec fun _ => secondWidth,
    ← gaussVec fun _ => thirdWidth, ← gaussVec fun _ => Keygen.Whole.wide, ← indep fun g => partsOf (gauss (errorWidth g))⟩
/-- Exact draws for each party, with coins that give them if the law of the tape has such coins. -/
def fitted : PMF (Party → Draw × D.Ω) := indep fun _ => exact.bind fun f => (given D.law (D.read · = f)).map (f, ·)
/-- The layer guess on such draws. It gives up once the adversary asks for a fall of h that Game would serve. -/
def guess (h : Party) (A : Keygen.Adversary T N loads D F c) : (solo T N h F c).Adversary := fun _ => do
  let y ← sample (fitted D); let x ← sample (unif (Party → Party → Point))
  let r ← (A ()).serve (fun z (k : Prop × Bool × Desk D) => (fun r => (r.1, k.1 ∨ z = .inl (.fall h) ∧ #k.2.2.fallen + 1 < T, r.2)) <$>
    guessing T N h F loads D z k.2) (False, false, ⟨fun j => (y j).2,
      .start (update (fun j => (y j).1) h ⟨0, 0, 0, 0, 0, 0, 0⟩) (update x h 0) 0, ∅⟩)
  pure (if r.2.1 then { r.1 with sig := ⟨[], 0, fun _ => false⟩ } else kept N h r.2.2.2.fallen r.1)
/-- The forger after the ideal key generation for the party h. -/
def forger (h : Party) (A : Pads.Adversary T N D F) : After.Adversary After.ideal F T N :=
  Solo.forger T N F c h (guess T N loads D F c h (Pads.padding T N loads D F c A))

/-! ## Key generation on dummy secrets -/
/-- What is added to the sums of round 23: δ to the secrets, and the digits of each claim's weighted sum on δ are taken off. -/
def offset (P : Public) (δ : Place → ℤ) : Padded := (fun
  | .secret p => δ p
  | .bare (.digit d) => -(Keygen.Checks.digit (∑ p, d.1.weight P.table P.bits P.weights (.secret p) * δ p).valMinAbs d.2 : ℤ)
  | _ => 0, 0, 0, 0)
/-- The least honest party adds o. At its fall, its pad with the next one takes o. -/
def carrier (o : Padded) (C : Finset Party) (i : Party) : Padded := if i = lead N C then o else 0
def carry (o : Padded) (i : Party) (k : Pads.Cover) : Pads.Cover := let C := insert i k.fallen
  { k with fallen := C, moved := if i = lead N k.fallen then update k.moved (i, lead N C) (k.moved (i, lead N C) + o) else k.moved }
/-- The choice that rounds the centre of Γ for s to an integer. Its sampler is never run. -/
def rounding (s : Pair) : Option IdealKeygen.Choice :=
  if e : ∃ v : PMF (Fin 3 → Parts), v.map (fun v => seedOf (0, v)) = unif GeneratorSeed then
    some ⟨⟨fun k => round (gammaCentre s k) - gammaCentre s k, fun k => (abs_sub_comm ..).trans_le ((abs_sub_round _).trans (by norm_num))⟩,
      e.choose, e.choose_spec⟩ else none
/-- The change to the table of the view v, the vector Γ and the shares y, from the halves b and the dummy secrets κ. -/
def settle (κ : Made) (b : Halves) (v : View) (Γ : Gamma) (y : Party → RQ) (keys : Party × Party → Key) (handle : Option Digest) :
    Tamper.Change := let d : Gamma := fun k => Γ k - round (gammaCentre κ.s k)
  { sk := v.table.bodiesSk - b.1, ok := v.table.bodiesOk - b.2, seed := 0
    gamma := if e : ∑ k, d k ^ 2 ≤ 11900 ^ 2 then ⟨d, e⟩ else ⟨0, by simp⟩
    whole := false, shares := fun j => y j - ringElement κ.ok, keys, handle }
/-- The total Γ on the view v, centred modulo the engine's prime. -/
def totalOf (d : Keygen.Whole.Drawn) (v : View) : Gamma := fun k => (d.bare (.gamma k) + v.shift (.bare (.gamma k))).valMinAbs
/-- The parties of Game and the ideal engine on the draws d, with signing passed below. -/
def acting (P : Public) (d : Keygen.Whole.Drawn) (b : Halves) : (x : Call T N F ⊕ Names) → Bool × Desk D →
    Below T N F (Tamper.Named (Call.Ans T N D F) Names x × Bool × Desk D)
  | .inr σ, (named, k) => if named then pure ((), named, k) else (fun u => ((), true, { k with run := { k.run with
      held := handed N k.fallen (mixed k.fallen σ u) d.whole, round := fun _ => 22 } })) <$> sample (unif (Party → Held))
  | .inl (.move x), k => (·, k) <$> if Open T N F k.2.run x then pass T N F x else pure (refusal T N F x)
  | .inl (.stream z), k => (·, k) <$> relay T N F P (.inr z)
  | .inl (.reply i r O u), (named, k) => if i ∉ honest N k.fallen then pure (none, named, k) else do
      let y ← (k.run.step T N k.fallen loads i r O u).via (relay T N F P); let v := k.run.view i
      if k.run.handle.isNone ∧ y.2.handle.isSome then call (Sum.inl (Sum.inl (Sum.inr
        (settle d.made b v (totalOf d v) (fun j => (y.2.secrets T N j v).share) y.2.keys y.2.handle))))
      pure (y.1.bind Sum.getLeft?, named, { k with run := y.2 })
  | .inl (.fall i), (named, k) => if N ≤ i.val then pure (none, named, k) else
      (·.elim (none, named, k) fun u => (some ({ k.run.inside T k.coins i with keys := if k.run.handle.isSome then
        u.1.secrets.keys else 0 }, if k.run.round i = 32 then u else blank T N i), named, { k with fallen := insert i k.fallen })) <$> pass T N F (.corrupt i)
/-- The public values for the table t: the four coins, of which the first gives ρ and the seed, and the answers on them. -/
def publics (t : Table) : PMF Public := do
  let ω ← given (unif Coin) fun ω => ω.bytes 10 = t.ρ ∧ ω.bytes 12 = t.seed
  pure ⟨update (← unif _) 0 ω, t.A, (t.halvesSk, t.halvesOk), ← unif _, ← unif _, ← unif _⟩
/-- The run on the dummy secrets κ. The result also has the set of fallen parties. -/
def dummyRun (κ : Made) (A : Pads.Adversary T N D F) (t : Table) : Below T N F (Forgery types × Finset Party) := do
  let P ← sample (publics t); let d : Keygen.Whole.Drawn := ⟨κ, ← sample (unif _), P.coin, ← sample (unif _), ← sample (unif _)⟩
  let b ← (rounding κ.s).elim (pure none) fun x => call (Sum.inl (Sum.inr x))
  let o := offset P (moved t.A t.t κ.s); let y ← sample (fitted D); let x ← sample (unif (Party → Party → Point))
  (fun r => (r.1, r.2.2.fallen)) <$> (aside (fun _ => unif Padded) (Prod.fst <$> (A ()).serve (Pads.answer T N D F (carry N o))
    (.start (carrier N o)))).serve (acting T N loads D F P d (b.getD 0)) (false, ⟨fun j => (y j).2, .start (fun j => (y j).1) x 0, ∅⟩)
def dummy (κ : Made) (A : Pads.Adversary T N D F) : After.Adversary After.ideal F T N :=
  fun y => aside Stream.dist (Prod.fst <$> dummyRun T N loads D F κ A y.1)
/-- **The key-only forger that makes no guess.** -/
def oblivious (A : Pads.Adversary T N D F) : Ladder.KeyOnly .rom := fun i => do
  let κ ← sample (given Made.law (·.bit = 1))
  (toForger c.late).run (fresh ((After.toCore exactly).run
    (central F T N (fun _ => ringElement κ.ok) (reseeded T N F (dummy T N loads D F κ A))))) i

/-! ## The claim -/
/-- A key-only forger's chance, as it enters the bound. -/
def core (K : Ladder.KeyOnly .rom) : ℝ := (if c.late then 2 ^ (1.21 : ℝ) else 1) * World.rom.nma65 true K + 2 ^ (-197 : ℝ)
/-- What stands in the place of the key-only term of part (a), for the terms a of the way back and the share y of one cell. -/
def back (a y : ℝ) : ℝ := 2 ^ (-158 : ℝ) + 2 ^ (0.0001 : ℝ) * (a + 2 ^ (-135 : ℝ) +
  Real.exp (2 ^ (-60 : ℝ)) * (Real.exp (640 * 2 ^ (-11.7 : ℝ)) * y) ^ (639 / 640 : ℝ))
/-- **Part (b).** Let a₀, a₁ and a₂ bound, for each guess, the chance of a collision, the terms on the table, the generator and
the lock, and the three terms of the way back. Then the factor T meets 1 / T on the term for the forger oblivious. -/
def WayBack : Prop := ∀ T N loads D (E : Evaluator) (F : Primitives E) c (A : Pads.Adversary T N D F) qH M ε a₀ a₁ a₂,
  2 ≤ T → T ≤ N → N ≤ 128 → 0 ≤ ε → IdealKeygen.Blind E → IdealKeygen.Correct E ε → Pads.Counted T N D F A qH M →
  (∀ h : Party, h.val < T → let B := forger T N loads D F c h A; let S := After.central F T N B
    After.advCollision F T N B ≤ a₀ ∧
    After.Ideal.table c.late S + After.advGenerator c.late After.drawn S + After.advLock c.late After.drawn S ≤ a₁ ∧
    advantage IdealKeygen.circular (toCircular c.late S) + advantage IdealKeygen.openingLwe (toOpening c.late S) +
      (longRate + 2 ^ (-20 : ℝ)) * core c (toLong c.late S) ≤ a₂) →
  let n := calls (qH + 9 * M) (M + 1)
  Pads.forge T N loads D F c A ≤ Real.exp (2 ^ (-70 : ℝ)) * T * (checks (qH + 9 * M) +
    price (bound n ε (a₀ + n / 2 ^ 256) a₁ (back a₂ (core c (oblivious T N loads D F c A) / T))))
/-- The same with x in place of the generator's term and y in place of the chance of both key-only forgers. -/
def WayBackWith (x : Generator.Blocks.Teller → ℝ) (y : Ladder.KeyOnly .rom → ℝ) : Prop :=
  ∀ T N loads D (E : Evaluator) (F : Primitives E) (c : Count) (A : Pads.Adversary T N D F) qH M ε a₀ a₁ a₂,
  let core (K : Ladder.KeyOnly .rom) := (if c.late then 2 ^ (1.21 : ℝ) else 1) * y K + 2 ^ (-197 : ℝ)
  2 ≤ T → T ≤ N → N ≤ 128 → 0 ≤ ε → IdealKeygen.Blind E → IdealKeygen.Correct E ε → Pads.Counted T N D F A qH M →
  (∀ h : Party, h.val < T → let B := forger T N loads D F c h A; let S := After.central F T N B
    After.advCollision F T N B ≤ a₀ ∧ After.Ideal.table c.late S + x ((After.Solver.generator After.drawn F T N c.late).run B ()) +
      After.advLock c.late After.drawn S ≤ a₁ ∧
    advantage IdealKeygen.circular (toCircular c.late S) + advantage IdealKeygen.openingLwe (toOpening c.late S) +
      (longRate + 2 ^ (-20 : ℝ)) * core (toLong c.late S) ≤ a₂) →
  let n := calls (qH + 9 * M) (M + 1)
  Pads.forge T N loads D F c A ≤ Real.exp (2 ^ (-70 : ℝ)) * T * (checks (qH + 9 * M) +
    price (bound n ε (a₀ + n / 2 ^ 256) a₁ (back a₂ (core (oblivious T N loads D F c A) / T))))
def FromStandard : Prop := ∀ x ∈ generatorTerms, (∀ y ∈ keyTerms, WayBackWith x y) ∧
  ∀ passes pre S, 814 ≤ passes → passes ≤ 2 ^ 64 → WayBackWith x (advStock passes pre S)
end Graupel.Adaptive.Keygen.Back
