import Cost.Statement.ShortKeys
import Flurry.Statement.GridGame
/-! # Flurry's leak machine, with a counted reduction

Flurry's *leak machine* holds a Gaussian secret `s`, the piece of a key, and gives a player hints `c s + r` as it goes. It keeps the *precision* that may
still leak. `Flurry.Bridge` bounds a player's chance at the true image of `s` by ML-DSA-65's MLWE and its chance at a uniform vector. The bound is one-sided and has a
factor, 1.61 at the larger budget and 1.0034 at the smaller one, so it serves small chances alone (at the larger budget it is void from 0.62 on). Its reduction `Machine.toMlwe` keeps a distribution on real
vectors, which no computer does. Here one program of the step machine stands for it at the rows of the specification, and the bound pays a term for
inexact arithmetic. The program never refuses a call, so it serves only players whose calls are all taken with a margin to spare (`Keeps`). It depends
on the budget (the larger or the smaller one), and is fixed before the oracles, the price of the hash and the player. In the proof it keeps one
vector in the basis of the roots of `X^256 + 1` to 768 binary places, as on a grid of `Flurry.OnGrid` with 512 places, and it draws each Gaussian from
weights that it computes by a series for the exponential.

The player calls `H` alone and asks for hints classically. Its own work is not counted. So of Flurry's solver `toKey` this file counts the part that
serves hints, and not the simulator `toLeak` with its further random functions and tables. No claim here puts the program into a bound on Flurry, and the
reduction with one target is not served. A player must make further random functions itself, and for a quantum player that step lies outside Lean.

**Premises.** `H` is a random oracle, and the matrix is uniform and drawn apart from its seed. MLWE is hard for programs of this length with
constants, fixed before the matrix. The solver calls `H` at its toll, and that it makes `H` itself, as a solver of the plain problem must, has no
term. A uniform number below a bound is drawn exactly at the price of its bits, which coins give on average. In superposition a unit is four
gates, and the kind and length of a query are classical. -/
noncomputable section
namespace Cost.Leak
open Classical Common Flurry Val Circuit Cost.Ladder Function
open Data (code)

/-- The leak machine at the rows, which does not depend on the group. A piece keeps the widths 25 and 6 at the larger budget, and 25 and 7.5 at the smaller one. -/
def machine (large : Bool) : Machine := (Rows.setting large 0 0 0 ∅).machine 25 (if large then 6 else 7.5)
instance : Data Ask := ⟨fun x => code (x.T, x.k, x.c)⟩
abbrev Reply := Two (fun _ : Bytes => Out) fun _ : Ask => Option Pair
instance : ∀ x, Nonempty (Reply x) | .inl _ => inferInstanceAs (Nonempty Out) | .inr _ => ⟨none⟩
/-- The calls that the program serves: up to 128 makers and nonces, and a challenge with entries `-1`, `0` and `1`. -/
def Small (x : Ask) : Prop := x.T ≤ 128 ∧ x.k ≤ 128 ∧ ∀ i, |x.c i| ≤ 1
/-- At most `v` calls for hints on each path, each of them small. The budget does not bound `v`, since hints on the challenge 0 cost nothing. -/
def Capped (D : Hinted Prop) (v : ℕ) : Prop := ∀ A t,
  Law.Calls Sum.isRight (D A t) v ∧ Law.Calls (Sum.elim (fun _ => false) fun x => decide (¬ Small x)) (D A t) 0
/-- On each path, with the table of `H` so far and any hints, the leak machine takes each call and keeps the precision `b` at `μ` or more. -/
def Keeps (M : Machine) (μ : ℝ) : Beside (fun _ : Ask => Option Pair) Prop → (Bytes → Option Out) → Precision → Prop
  | .ret _, _, _ => True
  | .draw p k, T, b => ∀ x ∈ p.support, Keeps M μ (k x) T b
  | .ask (.inl y) k, T, b => ∀ o, (∀ o' ∈ T y, o' = o) → Keeps M μ (k o) (update T y (some o)) b
  | .ask (.inr x) k, T, b => M.Takes x b ∧ (M.less x b - μ • (1 : Precision)).PosSemidef ∧ ∀ z, Keeps M μ (k (some z)) T (M.less x b)

variable (O : Oracles) (N : Reduction)
abbrev around : Layer (Mat × Vec 6 Fq) Reply Prop Instance O.R Prop := N.layer O.library Sum.isLeft
/-- The price of a query of `n` bits: its toll and `2 n + 2` steps, and in superposition twice the call and six units. So adversary and
program pay about 3 times the call if each query is absorbed anew (2.4 times classically, at `g = 2^13`). Kept states of the sponge are not counted. -/
def Passes (s : Val) : Prop :=
  N.Quick Reply O.R O.library Sum.isLeft O.ρ O.ρ (fun y => O.toll (code y).size + 2 * (code y).size + 2) s ∧
  ∀ (L : Lent) a t, ∀ x ∈ called L O.g none t, Wired L a O.g N (.known (num 0)) t (fun d => (x.back d).1 + 3) s
/-- Around `D`, on instances of at most `2^18` bits (all are), the program takes at most `T` steps of its own, answers each query by at most one call
below, and hands `D` values of at most `2^19 + ρ` bits. -/
def Runs (D : Mat × Vec 6 Fq → Beside (fun _ : Ask => Option Pair) Prop) (T : ℕ) : Prop :=
  N.Costs Instance Prop O.R O.library Sum.isLeft O.ρ (2 ^ 19 + O.ρ) D (2 ^ 18) T (Passes O N) ∧
  Law.Pointwise Sum.isLeft Sum.isLeft 1 (around O N).host
/-- The advantage of the program around `D`, in a world with any further random oracles, which `D` cannot call. -/
def solved (D : Hinted Prop) (ν : (z : O.Z) → PMF (O.V z)) : ℝ :=
  (World.romWith ν).mlwe65 fun a t => (around O N).run (uncurry D) (a, t)
/-- The term for inexact arithmetic: the cost of the grid, and `2^-490` for the start and for each hint. -/
def inexact (v : ℕ) : ℝ := cutting 512 v (2 ^ 15) + (v + 1) / 2 ^ 490
/-- The term is small for up to `2^64` hints. -/
def TermSmall : Prop := ∀ v ≤ 2 ^ 64, inexact v ≤ 1 / 2 ^ 329

/-- **The bridge, counted.** A program of at most `2^20` symbols passes each query on unchanged. Around a player with at most `v` small calls it takes
at most `2^46 + v 2^44` steps beside the price of each query, `2^108` at `2^64` hints. If an advantage is at most the work over `2^λ`, the sum over `2^40` keys is
then about `2^(148.7 - λ)` in steps. For `v ≤ 2^64` and a player that keeps the margin `2^-26`, its advantage is that of `Machine.toMlwe` up to
`inexact v`, so it stands in the bound of `Flurry.Bridge`. -/
def Bridged : Prop := ∀ large, let M := machine large; ∃ N : Reduction, N.size ≤ 2 ^ 20 ∧ N.ans = .comp .ask .fst ∧
  ∀ (O : Oracles) (D : Hinted Prop) (v : ℕ), Capped D v → Runs O N (uncurry D) (2 ^ 46 + v * 2 ^ 44) ∧
    (v ≤ 2 ^ 64 → (∀ A t, Keeps M (1 / 2 ^ 26) (D A t) (fun _ => none) M.first) → ∀ ν,
      |World.rom.mlwe65 (M.toMlwe D) - solved O N D ν| ≤ inexact v ∧
      M.chance True D ≤ rounding v * splitting M.a1 M.a2 * (solved O N D ν + inexact v + rounding v * M.chance False D))
/-- **Flurry's own player keeps the margin.** With fewer than `T` corrupt parties on the rows, the simulator meets `Keeps` around any adversary, for
each key. That it meets `Capped` in groups of up to 128 parties is `Flurry.SmallCalls`. -/
def SimulatorKeeps : Prop := ∀ large N T U (C : Finset (Fin N)), C.card < T → T ≤ N → N < q → ∀ (E : Event (Rows.setting large N T U C)) 𝒜 τ A t,
  Keeps (machine large) (1 / 2 ^ 26) (toLeak E 𝒜 τ A t) (fun _ => none) (machine large).first
/-- **Quantum players.** `Bridged` covers their shadows. Around them each program that meets `Runs` is a quantum program with the same queries and
layers, meets `Passes` in each state that can occur, and makes at most `T/g + h` classical calls (a loose count for the program of `Bridged`, which calls `H` for the player alone). In the usual model, for a player whose routines make
`j` calls, it makes at most `2 j` queries and layers for each of its own. -/
def Lifts : Prop := ∀ (O : Oracles) (N : Reduction) (A : Quantum.Attacker (Mat × Vec 6 Fq) (Bytes ⊕ Ask) Reply Prop) (T j q d h : ℕ) (i : Instance),
  0 < O.g → A.Caps Sum.isLeft j q d h → Runs O N A.shadow T →
    Superposed.Lifted Prop O.R O.library N Sum.isLeft A i (fun _ => true) 1 j q d ∧
    Superposed.Lives Prop O.R O.library O.ρ (fun _ => true) N Sum.isLeft A i (Passes O N) (T / O.g + h) ∧
    Superposed.Unrolls Prop O.R O.library O.ρ Sum.isLeft N Sum.isLeft A i (2 * j * q) (2 * j * d) (T / O.g + h)
end Cost.Leak
