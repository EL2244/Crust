import Graupel.Adaptive.Statement.Coins
/-! # Graupel under adaptive corruption: opening values with no share of an honest party

Each value that the signers open is a sum of noisy shares. Signer j applies a public linear map to its Shamir share of the
opening key, scales the result to the modulus m, adds noise from the table and rounds. This file states the whole step from
these sums to a simulator that holds no key and no share of an honest party. It draws a party's share uniformly when the
party is corrupted. This is Game 4 in section 4 of proofs/adaptive-graupel.md, on sums. Each request may add known offsets to the shares, as a
dealer does whose output the adversary alters.

The program stands for the rest of the game. It may know the key, and it sees shares only at corruptions. The simulator
is told each plaintext, the nonce's too, and the test ok may read the key. So the claim hides neither: it removes the
opening key and the honest shares from the box. The folder `Whole` takes the steps from the game to these sums, for
classical queries and a dealer whose output is not altered: padded messages show only these sums, and the bytes and pads
come from a random oracle that is programmed at each corruption. -/
noncomputable section
namespace Graupel.Adaptive
open Classical Finset Function Common
open scoped ENNReal
variable {α : Type}

/-- A request to open one value: the kind of noise, the modulus, the signers, the map ℓ that reads a share, the constant b
that the least signer adds, the plaintext t, scaled to the modulus, and the offsets on the shares. -/
structure Opening where (d : Noise) (m : ℕ) (S : Finset Party) (ℓ : RQ →ₗ[ZQ] ZQ) (b : ZQ) (t : ℝ) (offset : Party → RQ)
/-- The value modulo Q that signer j scales, for its dealt share v. -/
def Opening.part (x : Opening) (j : Party) (v : RQ) : ZQ :=
  x.ℓ (lagrange x.S j • (v + x.offset j)) + if IsLeast (x.S : Set Party) j then x.b else 0
/-- The sum of the signers' parts. With no offsets it is ℓ key + b. -/
def Opening.phase (key : RQ) (x : Opening) : ZQ := x.ℓ (key + ∑ j ∈ x.S, lagrange x.S j • x.offset j) + x.b
/-- The distance modulo m from the plaintext to the phase, scaled to the modulus. -/
def Opening.error (key : RQ) (x : Opening) : ℝ :=
  let y : ℝ := x.t - x.m * ((x.phase key).val / Q); |y - x.m * round (y / x.m)|
/-- The sum over the honest signers modulo m, or the dealt share of a corrupted party with the bytes of its noise. -/
abbrev Opened : Step 128 Opening Unit → Type | .close _ => ℤ | .corrupt .. => RQ × List (Option NoiseBytes)
/-- The shares that the dealer gives (`Graupel.deal`), for the coefficients a. -/
def shares (T : ℕ) (key : RQ) (a : Fin (T - 1) → RQ) (i : Party) : RQ :=
  key + ∑ k, ((i.val + 1 : ℕ) : ZQ) ^ (k.val + 1) • a k

variable (E : Evaluator) (ok : Opening → Prop)
/-- The real box, for the shares f. It keeps the corrupted parties, and for each value the honest signers with their bytes.
A request outside ok gets 0. -/
def shareBox (f : Party → RQ) : (z : Step 128 Opening Unit) → Finset Party × List (Finset Party × (Party → NoiseBytes)) →
    PMF (Opened z × Finset Party × List (Finset Party × (Party → NoiseBytes)))
  | .close x, (C, s) => if ok x then (unif (Party → NoiseBytes)).map fun u =>
      ((∑ j ∈ x.S \ C, smudge E x.d x.m (x.part j (f j)) (u j)) % x.m, C, (x.S \ C, u) :: s) else .pure (0, C, s)
  | .corrupt i _, (C, s) =>
      .pure ((f i, s.map fun a => if i ∈ a.1 then some (a.2 i) else none), insert i C, s.map fun a => (a.1.erase i, a.2))
/-- The simulator's handling of shares, over `explain`. It keeps the shares f that it has drawn and the earlier requests.
The centre of a sum is the plaintext less the parts of the corrupted signers. -/
def drawShares : (z : Step 128 Opening Unit) → (Party → Option RQ) × List Opening →
    Prog (Step 128 (Outline 128) (List ℤ)) Step.Reply (Opened z × (Party → Option RQ) × List Opening)
  | .close x, (f, s) => if ok x then (·, f, x :: s) <$> call (R := Step.Reply)
      (.close ⟨x.d, x.m, {j ∈ x.S | f j = none}, x.t - ∑ j ∈ x.S, (f j).elim 0 fun v => (x.m * ((x.part j v).val / Q) : ℝ)⟩)
    else pure (0, f, s)
  | .corrupt i _, (f, s) => do
    let v ← sample ((f i).elim (unif RQ) .pure)
    let u ← call (R := Step.Reply) (.corrupt i (s.map fun x => E.scaled x.d.bits x.m (x.part i v)))
    pure ((v, u), update f i (some v), s)

/-- **Openings need no honest share.** Take fewer than T corruptions in any adaptive order, signer sets of T or more
parties, and the static caps on the number of values and on their errors against the key. Then the mean of a test in the
real run, over the dealer's coefficients, is at most (1.02 · mean in the simulated run)^(1 - 1/a) for each order a up to
4,096. -/
def Unshared : Prop := ∀ (E : Evaluator) (T G : ℕ) [NeZero G] (key : RQ) (α : Type) (ok : Opening → Prop)
  (p : Prog (Step 128 Opening Unit) Opened α) (fin : α → ℝ≥0∞) (a : ℝ), 1 ≤ T → 8 ≤ G → (∀ x, ok x → T ≤ #x.S) →
  p.Calls (fun | .close _ => false | .corrupt .. => true) (T - 1) → Capped ok (·.d) (·.error key) p →
  (∀ b, fin b ≤ 1) → 1 < a → a ≤ 4096 →
  mean (unif _) (fun c => mean (lawWith (shareBox E ok (shares T key c)) p (∅, [])) fun r => fin r.1) ≤
    (.ofReal 1.02 * mean (explained G (Prod.fst <$> p.serve (drawShares E ok) (fun _ => none, []))) fin) ^ (1 - 1 / a)

end Graupel.Adaptive
