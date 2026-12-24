import Graupel.Adaptive.Statement.Simulator
import Graupel.Statement.Protocol
/-! # Graupel under adaptive corruption: the table sampler, with its coins shown at a corruption

A party of the protocol adds a weighted sum of 20 table draws to an integer C and rounds (`Graupel.smudge`). A corruption
shows the bytes that the draws read. This file puts this sampler into the real box. The simulator draws the remainder of
each rounding when the sum is asked for. At a corruption it gets the party's draw from the chain, which fixes the noise,
and then draws bytes that give this noise. The claim is the adaptive form of `Graupel.Smudging`.

The bytes are fresh and uniform here. In the protocol they come from a PRF whose key a corruption shows. The proof in proofs/adaptive-graupel.md takes the PRF
as a random oracle that is programmed at each corruption, for classical queries. The simulator is told the
centre t of each sum, so the claim hides no plaintext. -/
noncomputable section
namespace Graupel.Adaptive
open Classical Finset Common
open scoped ENNReal
variable {N : ℕ} {α X Y : Type}

/-- Ask for a sum, or corrupt a party and pass on y. -/
inductive Step (N : ℕ) (X Y : Type) | close (x : X) | corrupt (i : Fin N) (y : Y)
/-- The sum modulo m, or the bytes of the party's noise in each earlier sum. -/
abbrev Step.Reply : Step N X Y → Type | close _ => ℤ | corrupt .. => List (Option NoiseBytes)
/-- What is public of a sum: the kind of noise, the modulus, the honest parties, and the simulator's centre t. -/
structure Outline (N : ℕ) where (d : Noise) (m : ℕ) (H : Finset (Fin N)) (t : ℝ)
/-- A request for a sum, with the integer C i that party i gives to its sampler. -/
structure Sum (N : ℕ) extends Outline N where (C : Fin N → ℤ)

/-! ## The real box -/
/-- Each party reads fresh bytes, adds their noise to its integer and rounds. The box keeps the bytes of honest parties,
and a corruption shows them. A request outside ok, or with no honest party, gets 0. The last honest party of a sum is never
corrupted in the game, and the box shows nothing for it. -/
def tableBox (ok : Sum N → Prop) : (z : Step N (Sum N) Unit) → List (Finset (Fin N) × (Fin N → NoiseBytes)) →
    PMF (z.Reply × List (Finset (Fin N) × (Fin N → NoiseBytes)))
  | .close x, s => if ok x ∧ x.H.Nonempty then (unif (Fin N → NoiseBytes)).map fun u =>
      ((∑ i ∈ x.H, roundGrid x.d.bits (x.C i) (x.d.value (u i))) % x.m, (x.H, u) :: s) else .pure (0, s)
  | .corrupt i _, s => .pure (s.map fun a => if i ∈ a.1 ∧ 2 ≤ #a.1 then some (a.2 i) else none,
      s.map fun a => if 2 ≤ #a.1 then (a.1.erase i, a.2) else a)

/-! ## The simulator -/
/-- The kind of noise, as the static claim names it. -/
def kind : Noise → NoiseDraw | .wide => .wide | .narrow => .narrow | .lock => .place | .flood => .two
/-- Splits D into draws of width s whose sum with the weights k is D, where k 0 = 1. It draws the last one from the
Gaussian that completing the square gives, goes on with the rest, and solves for the first one. -/
def parts (s : ℝ) : (n : ℕ) → (Fin (n + 1) → ℕ) → ℤ → PMF (Fin (n + 1) → ℤ)
  | 0, _, D => .pure fun _ => D
  | n + 1, k, D =>
    let W : ℝ := ∑ j, (k j : ℝ) ^ 2
    (gauss (s * √((W - k (.last _) ^ 2) / W)) (k (.last _) * D / W)).bind fun x =>
      (parts s n (Fin.init k) (D - k (.last _) * x)).map (Fin.snoc · x)
/-- Bytes that give the noise D: the 20 draws, and for each of them uniform bytes among those that the table maps to it.
If a draw lies outside the table, its bytes are uniform. -/
def bytesFor (d : Noise) (D : ℤ) : PMF NoiseBytes :=
  (parts 13.2 19 (fun j => (kind d).weights.getD j 0) D).bind fun x => each 20 fun j => given (unif _) (tableScan · = x j)
/-- Bytes for each earlier sum, from its kind and remainders, the party's integer C and its draw y. -/
def bytesAll (i : Fin N) : List ((Noise × (Fin N → ℤ)) × ℤ × Option ℤ) → PMF (List (Option NoiseBytes))
  | [] => .pure []
  | (_, _, none) :: s => (bytesAll i s).map (none :: ·)
  | ((d, e), C, some y) :: s => (bytesFor d (2 ^ d.bits * y - C - e i)).bind fun u => (bytesAll i s).map (some u :: ·)
/-- The simulator, as a program over `simBox`. It is told the outline of a sum, and at a corruption the party's integers in
all earlier sums. It keeps the kinds and the remainders e. At a place of the lock it draws the hidden error V. -/
def explain (G : ℕ) [NeZero G] : (z : Step N (Outline N) (List ℤ)) → List (Noise × (Fin N → ℤ)) →
    Prog (Told N) Told.Reply (z.Reply × List (Noise × (Fin N → ℤ)))
  | .close x, s => do
    let e ← sample (each N fun _ => roundCoin x.d.bits)
    let V ← sample (if x.d = .lock then lockError G else .pure 0)
    let R ← call (R := Told.Reply) (.close (kind x.d).deviation (if x.d = .lock then 2 ^ 11 * 1.5 / 769 else 0) x.m x.H
      (wrap x.m (x.t + ∑ i ∈ x.H, (e i : ℝ) / 2 ^ x.d.bits + V)))
    pure (R, (x.d, e) :: s)
  | .corrupt i C, s => do
    let y ← call (R := Told.Reply) (.corrupt i (List.zipWith (fun a (c : ℤ) => ((c + a.2 i : ℤ) : ℝ) / 2 ^ a.1.bits) s C))
    (·, s) <$> sample (bytesAll i (s.zip (C.zip y)))
/-- The distribution of a program's result when this simulator answers. -/
def explained (G : ℕ) [NeZero G] (p : Prog (Step N (Outline N) (List ℤ)) Step.Reply α) : PMF α :=
  (lawWith simBox (p.serve (explain G) []) []).map fun r => r.1.1
/-- What the game passes on to the simulator: the outline with the centre modulo m, and the integers of a corrupted party.
The test ok stays in the game. -/
def outline (ok : Sum N → Prop) : (z : Step N (Sum N) Unit) → List (Fin N → ℤ) →
    Prog (Step N (Outline N) (List ℤ)) Step.Reply (z.Reply × List (Fin N → ℤ))
  | .close x, s => if ok x ∧ x.H.Nonempty then
      (·, x.C :: s) <$> call (R := Step.Reply) (.close { x.toOutline with t := wrap x.m x.t }) else pure (0, s)
  | .corrupt i _, s => (·, s) <$> call (R := Step.Reply) (.corrupt i (s.map (· i)))

/-! ## The claim -/
/-- The part of the error beyond the rounding of 128 centres. -/
def Sum.excess (x : Sum N) : ℝ := max 0 (|x.t - ∑ i ∈ x.H, (x.C i : ℝ) / 2 ^ x.d.bits| - 2 * 128 / 2 ^ x.d.bits)
/-- The caps of 2^60 attempts, for requests with the kind d x and the error err x. -/
def Capped {R : Step N X Y → Type} (ok : X → Prop) (d : X → Noise) (err : X → ℝ) (p : Prog (Step N X Y) R α) : Prop :=
  ∀ k : Noise, let weigh (w : X → ℝ) : Step N X Y → ℝ | .close x => if ok x ∧ d x = k then w x else 0 | .corrupt .. => 0
    Adds (weigh fun _ => 1) p (2 ^ 60 * sums (kind k)) ∧ Adds (weigh fun x => err x ^ 2) p (2 ^ 60 * squares (kind k))
/-- **Smudging under adaptive corruption.** For at most 128 parties with the table sampler, corruptions in any adaptive
order that show the coins, and the static caps, the mean of a test in the real run is at most
(1.02 · mean in the simulated run)^(1 - 1/a) for each order a up to 4,096. The box shows nothing for the last honest party
of a sum. The table costs a ratio under exp(10^-5), which the factor 1.02 holds. -/
def Sampled : Prop := ∀ (N G : ℕ) [NeZero G] (α : Type) (ok : Sum N → Prop) (p : Prog (Step N (Sum N) Unit) Step.Reply α)
  (fin : α → ℝ≥0∞) (a : ℝ), N ≤ 128 → 8 ≤ G → Capped ok (·.d) Sum.excess p → (∀ b, fin b ≤ 1) → 1 < a → a ≤ 4096 →
  mean (lawWith (tableBox ok) p []) (fun r => fin r.1) ≤
    (.ofReal 1.02 * mean (explained G (Prod.fst <$> p.serve (outline ok) [])) fin) ^ (1 - 1 / a)

end Graupel.Adaptive
