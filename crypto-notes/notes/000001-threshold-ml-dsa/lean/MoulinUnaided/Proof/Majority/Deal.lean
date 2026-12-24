import Moulin.Engine.Program
import MoulinUnaided.Proof.Majority.Field
/-! # Folding an inner product

The batched check reduces many multiplications to one inner product over F4, and shrinks that inner product in two
folds to a single product, in the manner of distributed zero-knowledge proofs. -/
open Common
noncomputable section
namespace Moulin.Engine.Maj
open Classical Finset
variable {G : Setup} {α β V : Type}

def rosterOf (t : Task G) : ℕ := match t.kind with | .make ρ => ρ | .batch _ home .. | .hand _ home .. => home
def most (t : Task G) : ℕ := (G.t (rosterOf t) - 1) / 2
def dealers (t : Task G) : List (Party G) := (t.old.sort (· ≤ ·)).take (2 * most t + 1)
def seeded (t : Task G) (i : Party G) : List (Party G) := let d := dealers t
  (d.drop (d.idxOf i + 1) ++ d.take (d.idxOf i)).take (most t + 1)
def Unseeded (t : Task G) (i j : Party G) : Prop := j ∈ dealers t ∧ j ≠ i ∧ j ∉ seeded t i
def dealerWeight (t : Task G) (i : Party G) : Fp := if i ∈ dealers t then weightAt (dealers t).toFinset node i 0 else 0
def listedValue [AddCommGroup V] [Module Fp V] (t : Task G) (l : Party G → V) : Option V :=
  let first := ((dealers t).take (most t + 1)).toFinset
  if ∀ j ∈ dealers t, through first node l (node j) = l j then some (through first node l (0 : Fp)) else none

abbrev Cross := Fin 192 × Cell
structure Plan (G : Setup) where
  (L : Layout G) (dealt : List Spot) (multiplied checked squares : List Cross)
  (run : (Fin 192 → Cell → Fp) → Rounds G (Option Results))
variable (P : Plan G)
def Plan.left (p : Cross) : Spot := ((P.L.pairs.getD p.1 0).1, p.2)
def Plan.right (p : Cross) : Spot := ((P.L.pairs.getD p.1 0).2, p.2)
/-- The ceiling of n / c. -/
def per (n c : ℕ) : ℕ := (n + c - 1) / c
def Plan.k1 : ℕ := let n := P.checked.length
  2 ^ (((List.range 17).argmin fun j => 2 ^ j + per n (2 ^ j)).getD 0)
def Plan.k2 : ℕ := per P.checked.length P.k1
def Plan.dealings (t : Task G) : ℕ := per (P.dealt.length + 12 + 8 * P.k1 + 8 * P.k2) (most t + 1)

abbrev Dealing := Fin 2097152
/-- The sums that the coordinator returns in one fold. -/
abbrev Sums := Fin 6400 → F4
abbrev Pads := (Var → Fp) × Sums × Sums
abbrev Arc := (Dealing → Fp) × (Dealing → Fp) × Pads
structure Own (G : Setup) where
  (keys : Party G → Arc × Arc) (handed : Party G → Dealing → Fp) (lo : Inputs) (given : Engine.Dealt)
variable (t : Task G) (i : Party G) (o : Own G)

def Own.curve (x : Fp) : Dealing → Fp := through (seeded t i).toFinset node (fun j => (o.keys j).1.1) x
def Plan.entry (j : Party G) (g : Dealing) : Fp :=
  if i ∈ dealers t ∧ Unseeded t i j ∧ g.val < P.dealings t then o.curve t i (node j) g + (o.keys j).1.2.1 g else 0
def Own.got (j : Party G) : Dealing → Fp :=
  if j = i then o.curve t i (node i) else if Unseeded t j i then o.handed j - (o.keys j).2.2.1 else (o.keys j).2.1
def Own.point (n : ℕ) : Fp := if i ∈ dealers t then
  ∑ j ∈ (dealers t).toFinset, node j ^ (n % (most t + 1)) * nth (o.got t i j) (n / (most t + 1)) else 0
def Plan.cell (x : Spot) : Fp := if x ∈ P.dealt then o.point t i (P.dealt.idxOf x) else 0
def Plan.quad (n : ℕ) : F4 := elem4 fun c => o.point t i (P.dealt.length + n + c)
def Own.pad [AddCommGroup V] (read : Pads → V) : V :=
  ∑ j ∈ t.old.erase i, if i < j then read (o.keys j).1.2.2 else -read (o.keys j).2.2.2
def Plan.shares : Var → Fp
  | .inl x => if x ∈ P.dealt then dealerWeight t i * P.cell t i o x + o.pad t i (·.1 (.inl x)) else 0
  | .inr p => if p ∈ P.multiplied then
      dealerWeight t i * (P.cell t i o (P.left p) * P.cell t i o (P.right p)) + o.pad t i (·.1 (.inr p)) else 0
def shareOf (σ : Var → Fp) (f : Form) : Fp := f.on σ + if ∀ j ∈ t.old, i ≤ j then f.2 else 0
def Plan.seals (j : Option (Party G)) : Engine.Dealt := t.to.elim 0 fun ρ =>
  (fun p => shareOf t i (P.shares t i o) (base P.L t p) + ∑ e ∈ range (G.t ρ - 1), j.elim 0 node ^ (e + 1) * nth o.lo.1 e p,
   fun l => (o.lo.2.2 l : Fq) + ∑ e ∈ range (G.t ρ - 1), j.elim 0 nodeq ^ (e + 1) * nth o.lo.2.1 e l)

/-- The claim that the inner product of x and y is z. -/
structure Claim where (x y : ℕ → F4) (z : F4)
def weigh (r : F4) (l : List (Form × Fp)) (v : Var) : F4 := ∑ k : Fin l.length, l[k].1.1 v • r ^ (k.val + 1)
def Plan.weighed (a : Spot → Fp) (r : F4) (l : List (Form × Fp)) : Claim where
  x n := P.checked[n]?.elim 0 fun p => a (P.left p) • weigh r l (.inr p)
  y n := P.checked[n]?.elim 0 fun p => algebraMap Fp F4 (a (P.right p))
  z := ∑ k : Fin l.length, (l[k].2 - l[k].1.2) • r ^ (k.val + 1) - (P.dealt.map fun x => a x • weigh r l (.inl x)).sum
/-- One fold. The vectors x and y are cut into len pieces of size entries, and piece j stands at the point «at» j. The
inner product of the two interpolating polynomials has degree 2 len - 2, so it is fixed by 2 len - 1 points. Point
number first is not opened, since the claimed value z fixes it. -/
structure Round where (len size first : ℕ) («at» : ℕ → Fp)
variable (R : Round) (c : Claim)
/-- Entry n of the polynomial through the pieces of v, at r. -/
def Round.ext (v : ℕ → F4) (r : F4) (n : ℕ) : F4 := through (range R.len) R.at (fun j => v (j * R.size + n)) r
/-- The inner product H of the two interpolating polynomials, at r. -/
def Round.H (r : F4) : F4 := ∑ n ∈ range R.size, R.ext c.x r n * R.ext c.y r n
/-- H less the mask ρ, at opened point number m. -/
def Round.masked (ρ : ℕ → F4) (m : ℕ) : F4 := R.H c (algebraMap Fp F4 (R.at (if m < R.first then m else m + 1))) - ρ m
/-- A share of H at point number n, from the opened sums τ and the shared masks ρ. -/
def Round.opened (ρ : ℕ → F4) (τ : Sums) (n : ℕ) : F4 := let H (m : ℕ) := nth τ m + ρ m
  if n < R.first then H n else if n = R.first then c.z - ∑ m ∈ Ico R.first (R.len - 1), H m else H (n - 1)
/-- The shorter claim at the random point r. -/
def Round.folded (ρ : ℕ → F4) (τ : Sums) (r : F4) : Claim where
  x n := if n < R.size then R.ext c.x r n else 0
  y n := if n < R.size then R.ext c.y r n else 0
  z := through (range (2 * R.len - 1)) R.at (R.opened c ρ τ) r
def Plan.second : Round := let w : Fp := 7 ^ ((Moulin.P - 1) / (2 * P.k1))
  ⟨P.k1, P.k2, 0, fun n => if n < P.k1 then w ^ (2 * n) else w ^ (2 * (n - P.k1) + 1)⟩
def Plan.fourth : Round := ⟨P.k2 + 1, 1, 1, Nat.cast⟩
/-- The claim with a random pair (x₀, y₀) in front, which hides the last product when it opens. -/
def Claim.cons (x₀ y₀ : F4) : Claim := ⟨fun | 0 => x₀ | n + 1 => c.x n, fun | 0 => y₀ | n + 1 => c.y n, c.z⟩
structure Dealt where (cell : Spot → Fp) (quad : ℕ → F4)
def Plan.points : Dealt := ⟨P.cell t i o, P.quad t i o⟩
variable (a : Dealt)
def Dealt.coin (v : ℕ) : F4 := a.quad (4 * v)
def Dealt.mask2 (m : ℕ) : F4 := a.quad (12 + 4 * m)
def Plan.x₀ : F4 := a.quad (8 * P.k1 + 4)
def Plan.y₀ : F4 := a.quad (8 * P.k1 + 8)
def Plan.mask4 (m : ℕ) : F4 := a.quad (8 * P.k1 + 12 + 4 * m)
def Plan.claim1 (l : List (Form × Fp)) (r₀ : F4) : Claim := P.weighed a.cell r₀ l
def Plan.claim3 (l : List (Form × Fp)) (r₀ : F4) (τ₂ : Sums) (r₁ : F4) : Claim :=
  (P.second.folded (P.claim1 a l r₀) a.mask2 τ₂ r₁).cons (P.x₀ a) (P.y₀ a)
def Plan.claim5 (l : List (Form × Fp)) (r₀ : F4) (τ₂ : Sums) (r₁ : F4) (τ₄ : Sums) (r₂ : F4) : Claim :=
  P.fourth.folded (P.claim3 a l r₀ τ₂ r₁) (P.mask4 a) τ₄ r₂
def Own.weighted (step : Pads → Sums) (v : ℕ → F4) : Sums :=
  fun m => if m.val < 2 * R.len - 2 then dealerWeight t i • v m + o.pad t i (step · m) else 0
end Moulin.Engine.Maj
