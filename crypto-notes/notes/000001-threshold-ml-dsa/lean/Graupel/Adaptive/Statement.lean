import Common.Dist
import Common.Tools.GaussTheta
import Adaptive.Statement.Views
/-! # Graupel under adaptive corruption: noise that is shown late, and the gate

Two of the facts that carry the proof of unforgeability from static to adaptive corruption in proofs/adaptive-graupel.md. Both are statistical,
and neither names a forger or a hard problem.

* Honest parties add Gaussian noise to their shares, and only the sum shows until a party is corrupted. A simulator can
  draw the sum first, and a party's part when it is asked for, with no knowledge of who stays honest. This file treats one
  sum of exact discrete Gaussians, and a corruption shows the drawn integer. In the folder `Statement`, `Box` treats whole
  runs, `Simulator` joins the steps at the protocol's widths, `Coins` adds the table sampler with its coins, `Shares` adds
  the Shamir shares, and `Centre` states the one step there that rests on a hard problem, the lock.
* The openings of commitments are masked under a key that adds up gate values. The key is uniform, given all gate values
  that were sent or shown at corruptions, until its party is corrupted or all other honest signers have sent on its digest.

No claim here reads the game `Graupel.Adaptive.scheme`. The folder `Whole` proves three bounds on forgery in that game,
for a dealer and classical calls. It holds the steps that these files leave out: padded messages show only sums, the random
oracles can be programmed at a corruption, and the key of an honest pair is guessed with small chance. -/
noncomputable section
namespace Graupel.Adaptive
open Classical Finset Common Common.Gauss
open scoped ENNReal
variable {N : ℕ}

/-! ## Draws at a corruption -/

/-- The parties that were corrupted, each with its draw, newest first. -/
abbrev Shown (N : ℕ) := List (Fin N × ℤ)
/-- The adversary sees the sum and the draws shown so far, and names the next party or stops. -/
abbrev Strategy (N : ℕ) := ℤ → Shown N → Option (Fin N)

/-- Up to k corruptions among the parties H, whose draws are y. The last party of H is never corrupted. -/
def shows (y : Fin N → ℤ) (next : Shown N → Option (Fin N)) : ℕ → Finset (Fin N) → Shown N → Shown N
  | 0, _, v => v
  | k + 1, H, v => match next v with
    | some i => if i ∈ H ∧ 2 ≤ #H then shows y next k (H.erase i) ((i, y i) :: v) else v
    | none => v
/-- The real draws, with exact Gaussians: party i draws around its centre c i at the width σ. The adversary sees the sum
over the honest parties H, and then the draws of the parties that it corrupts. -/
def real (σ : ℝ) (c : Fin N → ℝ) (H : Finset (Fin N)) (next : Strategy N) (k : ℕ) : PMF (ℤ × Shown N) :=
  (each N fun i => gauss σ (c i)).map fun y => (∑ i ∈ H, y i, shows y (next (∑ i ∈ H, y i)) k H [])

/-- Up to k corruptions (parties that fall), where step H R i draws the value of party i when the parties H are left and
their draws sum to R. -/
def falls (step : Finset (Fin N) → ℤ → Fin N → PMF ℤ) (next : Shown N → Option (Fin N)) :
    ℕ → Finset (Fin N) → ℤ → Shown N → PMF (Shown N)
  | 0, _, _, v => .pure v
  | k + 1, H, R, v => match next v with
    | some i => if i ∈ H ∧ 2 ≤ #H then (step H R i).bind fun x => falls step next k (H.erase i) (R - x) ((i, x) :: v)
      else .pure v
    | none => .pure v
/-- The width s_m = √(m σ² - υ²) that is left of the noise of m parties, when a part of width υ is drawn elsewhere. -/
def left (σ υ : ℝ) (m : ℕ) : ℝ := √(m * σ ^ 2 - υ ^ 2)
/-- One link of the chain, for m = #H parties: a draw of width σ s_(m-1) / s_m around c i + n_m σ² / s_m², where
n_m = R - (∑ c j + e) is the noise that is left. It reads the centres of other parties only through n_m. -/
def link (σ υ : ℝ) (c : Fin N → ℝ) (e : ℝ) (H : Finset (Fin N)) (R : ℤ) (i : Fin N) : PMF ℤ :=
  gauss (σ * left σ υ (#H - 1) / left σ υ #H) (c i + (R - (∑ j ∈ H, c j + e)) * σ ^ 2 / left σ υ #H ^ 2)
/-- The simulator: the sum first, around the sum of the centres moved by e, and then one link for each corruption. -/
def chain (σ υ : ℝ) (c : Fin N → ℝ) (e : ℝ) (H : Finset (Fin N)) (next : Strategy N) (k : ℕ) : PMF (ℤ × Shown N) :=
  (gauss (left σ υ #H) (∑ j ∈ H, c j + e)).bind fun R => (falls (link σ υ c e) (next R) k H R []).map (R, ·)

/-- A bound on the ratio of masses, both ways, between a sum of m draws of width σ and one draw of width σ √m. -/
def band (σ : ℝ) (m : ℕ) : ℝ :=
  ∏ i ∈ range (m - 1), (1 + delta (σ * √((i + 1) / (i + 2)))) / (1 - delta (σ * √((i + 1) / (i + 2))))
/-- A bound of second order in κ - 1 on the Rényi moment of order n of two distributions whose masses lie within the
ratio κ of each other. -/
def second (n : ℕ) (κ : ℝ) : ℝ := 1 + n * (n - 1) / 2 * (κ - 1) ^ 2 * κ ^ n
/-- **The chain gives the real draws.** For each order of corruptions that the adversary picks as it goes, the masses of
what it sees lie within a ratio near 1 both ways, and the Rényi moment pays only the square of the gap for each party. -/
def Draws : Prop := ∀ (N : ℕ) (σ : ℝ) (c : Fin N → ℝ) (H : Finset (Fin N)) (next : Strategy N) (k : ℕ),
  √2 ≤ σ → H.Nonempty →
  RatioLe (.ofReal (band σ #H ^ (2 * #H))) (real σ c H next k) (chain σ 0 c 0 H next k) ∧
  RatioLe (.ofReal (band σ #H ^ (2 * #H))) (chain σ 0 c 0 H next k) (real σ c H next k) ∧
  ∀ n : ℕ, 2 ≤ n → renyi n (real σ c H next k) (chain σ 0 c 0 H next k) ≤ .ofReal (second n (band σ #H ^ 2) ^ #H)

/-- A bound on the slope of the logarithm of the total Gaussian weight of the integers, at each width from α on. -/
def slope (α : ℝ) : ℝ := (2 * Real.pi * ∑' n : ℤ, |(n : ℝ)| * Real.exp (-2 * Real.pi ^ 2 * α ^ 2 * n ^ 2)) / (1 - delta α)
/-- **An error costs as much as at one honest party.** Moving the centre of the sum from e to e' costs the Rényi moment
of one draw of width √(σ² - υ²), whatever the number of parties and the order of corruptions, and a term for the
lattice, where α bounds all widths from below. -/
def Shift : Prop := ∀ (N : ℕ) (σ υ α a e e' : ℝ) (c : Fin N → ℝ) (H : Finset (Fin N)) (next : Strategy N) (k : ℕ),
  0 ≤ υ → υ < σ → 1 ≤ α → α ≤ σ * left σ υ 1 / left σ υ 2 → 1 < a → H.Nonempty →
  renyi a (chain σ υ c e H next k) (chain σ υ c e' H next k) ≤
    .ofReal (Real.exp (a * (a - 1) * (e - e') ^ 2 / (2 * (σ ^ 2 - υ ^ 2)) + #H * (2 * a * |e - e'| * slope α)))

/-- **The chain needs no centre of a party that stays honest.** The mass of a sum with its shown draws depends on the
centre of the sum, as a real number, and on the centres of the shown parties. `BoxBlind` is the form for whole runs, with
centres and replies modulo m. -/
def Blind : Prop := ∀ (N : ℕ) (σ υ e e' : ℝ) (c c' : Fin N → ℝ) (H : Finset (Fin N)) (next : Strategy N) (k : ℕ) (R : ℤ)
  (v : Shown N), ∑ j ∈ H, c j + e = ∑ j ∈ H, c' j + e' → (∀ x ∈ v, c x.1 = c' x.1) →
  chain σ υ c e H next k (R, v) = chain σ υ c' e' H next k (R, v)

/-! ## The gate

In the first round of signing a party hashes what it agrees to into a digest d (the view dg of proofs/adaptive-graupel.md). Each pair of
signers derives two gate values on d from its pair key by the PRF. A uniform tape stands for these values, so the PRF is a
random oracle that the adversary has not called under the key of an honest pair. The protocol masks the openings of party i
by a second random oracle at (d, i, key). The masked openings and that oracle's answers are no outputs here: until the
adversary calls it at the true key they are independent coins, which count among the coins of the environment. -/
variable {D Γ : Type} [DecidableEq D] [AddCommGroup Γ]

/-- Party j sends its gate values on the digest d, or party j is corrupted. -/
inductive Act (N : ℕ) (D : Type)
  | send (j : Fin N) (d : D)
  | corrupt (j : Fin N)
/-- t d i j is the value on the digest d that i and j both hold, which j sends and which enters the key of i. -/
abbrev Tape (N : ℕ) (D Γ : Type) := D → Fin N → Fin N → Γ
/-- An act shows some places of the tape. -/
def Act.Shows : Act N D → D → Fin N → Fin N → Prop
  | .send j d, d', _, j' => d' = d ∧ j' = j
  | .corrupt j, _, i', j' => i' = j ∨ j' = j
/-- A send shows the values that the sender gives to the others on its digest. A corruption shows all that the party
holds. -/
def gate : _root_.Adaptive.System (Act N D) (D → Fin N → Fin N → Option Γ) (Tape N D Γ) :=
  fun _ a t d i j => if a.Shows d i j then some (t d i j) else none
/-- What the adversary has seen of the gate: the acts with the places that they showed. -/
abbrev Seen (N : ℕ) (D Γ : Type) := List (Act N D × (D → Fin N → Fin N → Option Γ))
/-- The key under which the openings of party i on the digest d are masked, for the signers S. -/
def key (S : Finset (Fin N)) (t : Tape N D Γ) (d : D) (i : Fin N) : Γ := ∑ j ∈ S.erase i, t d i j
/-- Party i is honest, and so is another signer that has not sent on the digest d. -/
def Open (S : Finset (Fin N)) (as : List (Act N D)) (d : D) (i : Fin N) : Prop :=
  .corrupt i ∉ as ∧ ∃ j ∈ S.erase i, .corrupt j ∉ as ∧ .send j d ∉ as
/-- The guess g names a digest and a party that are open after v, where S d are the signers that the digest d names. -/
def Aims (S : D → Finset (Fin N)) (v : Seen N D Γ) (g : D × Fin N × Γ) : Prop := Open (S g.1) (v.map Prod.fst) g.1 g.2.1
/-- The guess g holds the true key. -/
def Hits (S : D → Finset (Fin N)) (t : Tape N D Γ) (g : D × Fin N × Γ) : Prop := key (S g.1) t g.1 g.2.1 = g.2.2
/-- **The gate stays shut.** After any adaptive run, and given any event A on what the adversary has seen, a guess at an
open digest is right with chance exactly one over the number of keys. So the key is uniform given these values. -/
def Gate : Prop := ∀ (N : ℕ) (D Γ : Type) [Fintype D] [DecidableEq D] [AddCommGroup Γ] [Fintype Γ] (S : D → Finset (Fin N))
  (env : _root_.Adaptive.Env (Act N D) (D → Fin N → Fin N → Option Γ)) (n : ℕ) (A : Seen N D Γ → Prop)
  (guess : Seen N D Γ → D × Fin N × Γ), let v t := _root_.Adaptive.view gate env t n
  Nat.card {t : Tape N D Γ // A (v t) ∧ Aims S (v t) (guess (v t)) ∧ Hits S t (guess (v t))} * Fintype.card Γ =
    Nat.card {t : Tape N D Γ // A (v t) ∧ Aims S (v t) (guess (v t))}
/-- **Many guesses.** The adversary makes the guesses asks v after it has seen v, at any times up to n and at most Q in
all. The chance that one of them hits a key while its digest is open is at most Q over the number of keys. With Q calls of
the masking oracle and keys of 32 bytes this is Q 2^-256. -/
def GateMany : Prop := ∀ (N : ℕ) (D Γ : Type) [Fintype D] [DecidableEq D] [AddCommGroup Γ] [Fintype Γ] (S : D → Finset (Fin N))
  (env : _root_.Adaptive.Env (Act N D) (D → Fin N → Fin N → Option Γ)) (n Q : ℕ) (asks : Seen N D Γ → List (D × Fin N × Γ)),
  let v t k := _root_.Adaptive.view gate env t k
  (∀ t : Tape N D Γ, ∑ k ∈ range (n + 1), (asks (v t k)).length ≤ Q) →
  Nat.card {t : Tape N D Γ // ∃ k ≤ n, ∃ g ∈ asks (v t k), Aims S (v t k) g ∧ Hits S t g} * Fintype.card Γ ≤
    Q * Fintype.card (Tape N D Γ)

end Graupel.Adaptive
