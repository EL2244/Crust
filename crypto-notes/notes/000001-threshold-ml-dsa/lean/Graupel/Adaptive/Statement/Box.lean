import Graupel.Adaptive.Statement
import Common.Oracle
/-! # Graupel under adaptive corruption: many sums in one run

A box holds all sums of noisy shares of a run. A program asks for sums and corrupts parties in any order, and a
corruption shows the party's draw in each earlier sum. The program stands for the rest of the game with the adversary in
it. The claims bound the Rényi moment of the whole run along three steps: from the real box to chains, from the true
centres to the simulator's, and to chains that keep a part of the noise hidden.

All boxes draw exact discrete Gaussians, show integers with no coins, and reduce nothing modulo m. Each request here holds
the centres of all parties, so none of these boxes is yet a simulator. `Statement/Simulator.lean` takes that last step and
joins the four. -/
noncomputable section
namespace Graupel.Adaptive
open Classical Finset Common
open scoped ENNReal
variable {N : ℕ} {α : Type}

/-- A request for one sum. The protocol's widths σ are about 7,888 and 1,315 (the two parts of the nonce), 4.251 (a place
of the lock) and 2.002 (the value v and the response), and υ is 3.995 at the lock and 0 at v and the response. At the nonce it is 0 in the claims `Whole`,
`Sampled` and `Unshared`, and 7,884 and 1,314 in the layer toSign of the folder `Whole`. -/
structure Value (N : ℕ) where
  /-- The width of each party's draw. -/
  σ : ℝ
  /-- The centre of each party's draw, which the party computes from its share of the key. -/
  c : Fin N → ℝ
  /-- The parties that are honest when the sum is asked for. -/
  H : Finset (Fin N)
  /-- The error: the simulator's centre less the sum of the centres over H. The real box does not read it. -/
  e : ℝ
  /-- The width of the hidden part of the noise. Among the boxes of this file only `hiddenBox` reads it. -/
  υ : ℝ
  /-- The distribution of the hidden part, read with υ. At the lock it is `lockError`. -/
  ν : PMF ℝ
  /-- The modulus of the values on the wire (q, 2^8 769^4, 2^11 or 2^8 q), or 0 for none. No box of this file reads it. -/
  m : ℕ
/-- The width is at least √2, and some party is honest. -/
def Value.Fits (x : Value N) : Prop := √2 ≤ x.σ ∧ x.H.Nonempty
/-- Party i has a part in the sum, and is not the last one. The last draw is the sum less the shown draws, so no draw is
kept back by this rule while sums are not reduced modulo m. -/
def Value.Falls (x : Value N) (i : Fin N) : Prop := i ∈ x.H ∧ 2 ≤ #x.H
/-- The request with party i taken out of the honest parties. -/
def Value.less (x : Value N) (i : Fin N) : Value N := { x with H := x.H.erase i }
/-- Ask for a sum, or corrupt a party. -/
inductive Ask (N : ℕ) | close (x : Value N) | corrupt (i : Fin N)
/-- The sum, or the party's draw in each earlier sum. -/
abbrev Ask.Reply : Ask N → Type | close _ => ℤ | corrupt _ => List (Option ℤ)

/-- The draws y of the parties H, and 0 elsewhere. -/
def only (H : Finset (Fin N)) (y : Fin N → ℤ) : Fin N → ℤ := fun j => if j ∈ H then y j else 0
/-- The real box: each party draws an exact Gaussian around its centre, and the box keeps the draws of the parties that
are still honest. A request outside ok gets 0 in each box. -/
def realBox (ok : Value N → Prop) : (z : Ask N) → List (Value N × (Fin N → ℤ)) → PMF (z.Reply × List (Value N × (Fin N → ℤ)))
  | .close x, s => if ok x then
      (each N fun i => gauss x.σ (x.c i)).map fun y => (∑ i ∈ x.H, y i, (x, only x.H y) :: s) else .pure (0, s)
  | .corrupt i, s => .pure (s.map fun a => if a.1.Falls i then some (a.2 i) else none,
      s.map fun a => if a.1.Falls i then (a.1.less i, only (a.1.H.erase i) a.2) else a)
/-- A corruption in a box that keeps, for each sum, what is left of it. -/
def fallAll (step : Value N → ℤ → Fin N → PMF ℤ) (i : Fin N) :
    List (Value N × ℤ) → PMF (List (Option ℤ) × List (Value N × ℤ))
  | [] => .pure ([], [])
  | (x, R) :: s => if x.Falls i then
      (step x R i).bind fun y => (fallAll step i s).map fun r => (some y :: r.1, (x.less i, R - y) :: r.2)
    else (fallAll step i s).map fun r => (none :: r.1, (x, R) :: r.2)
/-- A box that draws each sum from first, and each part from step. -/
def lateBox (ok : Value N → Prop) (first : Value N → PMF ℤ) (step : Value N → ℤ → Fin N → PMF ℤ) :
    (z : Ask N) → List (Value N × ℤ) → PMF (z.Reply × List (Value N × ℤ))
  | .close x, s => if ok x then (first x).map fun R => (R, (x, R) :: s) else .pure (0, s)
  | .corrupt i, s => fallAll step i s
/-- The box of chains, around the true centres or around the simulator's. -/
def chainBox (ok : Value N → Prop) (moved : Bool) := lateBox ok
  (fun x => gauss (left x.σ 0 #x.H) (∑ j ∈ x.H, x.c j + if moved then x.e else 0))
  fun x => link x.σ 0 x.c (if moved then x.e else 0) x.H
/-- The box of chains with a hidden part: it moves the centre of each sum by a draw from ν, and narrows the rest. -/
def hiddenBox (ok : Value N → Prop) : (z : Ask N) → List (Value N × ℤ) → PMF (z.Reply × List (Value N × ℤ))
  | .close x, s => if ok x then x.ν.bind fun V => (gauss (left x.σ x.υ #x.H) (∑ j ∈ x.H, x.c j + (x.e + V))).map
      fun R => (R, ({ x with e := x.e + V }, R) :: s) else .pure (0, s)
  | .corrupt i, s => fallAll (fun x => link x.σ x.υ x.c x.e x.H) i s
/-- The distribution of a program's result on a box that starts empty. -/
def result {S : Type} (box : (z : Ask N) → List S → PMF (z.Reply × List S)) (p : Prog (Ask N) Ask.Reply α) : PMF α :=
  (lawWith box p []).map Prod.fst
/-- On each path the prices of the sums that the program asks for multiply to at most B. Corruptions are free. -/
def Spends (ok : Value N → Prop) (price : Value N → ℝ) : Prog (Ask N) Ask.Reply α → ℝ≥0∞ → Prop
  | .ret _, B => 1 ≤ B
  | .draw _ k, B => ∀ b, Spends ok price (k b) B
  | .ask (.close x) k, B => ∃ B', (if ok x then .ofReal (price x) else 1) * B' ≤ B ∧ ∀ r, Spends ok price (k r) B'
  | .ask (.corrupt _) k, B => ∀ r, Spends ok price (k r) B

/-- **From the real draws to chains.** Each sum pays the square of a smoothing gap for each party. -/
def BoxDraws : Prop := ∀ (N : ℕ) (α : Type) (ok : Value N → Prop) (n : ℕ) (p : Prog (Ask N) Ask.Reply α) (B : ℝ≥0∞),
  (∀ x, ok x → x.Fits) → 2 ≤ n → Spends ok (fun x => second n (band x.σ N ^ 2) ^ N) p B →
  renyi n (result (realBox ok) p) (result (chainBox ok false) p) ≤ B
/-- **The errors leave.** Each sum pays for its error as one draw of width σ would, and a term for the lattice. -/
def BoxShift : Prop := ∀ (N : ℕ) (α : Type) (ok : Value N → Prop) (a : ℝ) (p : Prog (Ask N) Ask.Reply α) (B : ℝ≥0∞),
  (∀ x, ok x → x.Fits) → 1 < a →
  Spends ok (fun x => Real.exp (a * (a - 1) * x.e ^ 2 / (2 * x.σ ^ 2) + N * (2 * a * |x.e| * slope (x.σ / √2)))) p B →
  renyi a (result (chainBox ok false) p) (result (chainBox ok true) p) ≤ B

/-- The hidden part and a draw of the width s_m add to a draw of the full width σ √m, within the ratio κ both ways. The
narrowest link has a width of 1 or more. `LockSmooth` gives κ = 1 + 2^-59 at the lock. -/
def Value.Smooth (κ : ℝ) (x : Value N) : Prop := 0 ≤ x.υ ∧ x.υ < x.σ ∧ 1 ≤ x.σ * left x.σ x.υ 1 / left x.σ x.υ 2 ∧
  ∀ (m : ℕ) (u : ℝ), 1 ≤ m →
    RatioLe (.ofReal κ) (x.ν.bind fun V => gauss (left x.σ x.υ m) (u + V)) (gauss (left x.σ 0 m) u) ∧
    RatioLe (.ofReal κ) (gauss (left x.σ 0 m) u) (x.ν.bind fun V => gauss (left x.σ x.υ m) (u + V))
/-- The largest ratio of two norming sums of Gaussians of width s on the integers, at any centres. -/
def gap (s : ℝ) : ℝ := (1 + Gauss.delta s) / (1 - Gauss.delta s)
/-- The product of the gaps at s_j, s_(j+1) and σ s_j / s_(j+1) over the links from N parties down to m parties. -/
def drift (σ υ : ℝ) (N m : ℕ) : ℝ :=
  ∏ j ∈ Ico m N, gap (left σ υ j) * gap (left σ υ (j + 1)) * gap (σ * left σ υ j / left σ υ (j + 1))
/-- **A part of the noise may stay hidden.** Each sum pays the square of the gaps at each link. -/
def BoxHidden : Prop := ∀ (N : ℕ) (α : Type) (ok : Value N → Prop) (κ : ℝ) (n : ℕ) (p : Prog (Ask N) Ask.Reply α) (B : ℝ≥0∞),
  (∀ x, ok x → x.Fits ∧ x.Smooth κ) → 2 ≤ n →
  Spends ok (fun x => second n κ * ∏ m ∈ Ico 1 N, second n ((drift x.σ x.υ N m * κ) ^ 2)) p B →
  renyi n (result (chainBox ok true) p) (result (hiddenBox ok) p) ≤ B
/-- **The first and the third step as plain ratios**, both ways. At wide noise, such as the nonce's, the gaps are so small
that no Rényi divergence is needed. -/
def BoxRatio : Prop := ∀ (N : ℕ) (α : Type) (ok : Value N → Prop) (κ : ℝ) (p : Prog (Ask N) Ask.Reply α) (B : ℝ≥0∞), B ≠ ⊤ →
  ((∀ x, ok x → x.Fits) → Spends ok (fun x => (band x.σ N ^ 2) ^ N) p B →
    RatioLe B (result (realBox ok) p) (result (chainBox ok false) p) ∧
    RatioLe B (result (chainBox ok false) p) (result (realBox ok) p)) ∧
  ((∀ x, ok x → x.Fits ∧ x.Smooth κ) → Spends ok (fun x => κ * ∏ m ∈ Ico 1 N, (drift x.σ x.υ N m * κ) ^ 2) p B →
    RatioLe B (result (chainBox ok true) p) (result (hiddenBox ok) p) ∧
    RatioLe B (result (hiddenBox ok) p) (result (chainBox ok true) p))

end Graupel.Adaptive
