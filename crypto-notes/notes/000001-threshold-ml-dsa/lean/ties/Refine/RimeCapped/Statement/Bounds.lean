import Refine.RimeCapped.Statement.Keys
/-! # Energy, sound pairs and the counts that calls reach

These definitions are on the functions of the specification alone, and no claim says what the counts bound. -/
noncomputable section
namespace Refine.RimeCapped
open Finset Fips204

/-- The quadratic form of the symmetric matrix whose entries on and below the diagonal are those of A. -/
def form (n : ℕ) (A : ℕ → ℕ → ℤ) (v : ℕ → ℝ) : ℝ := ∑ a ∈ range n, ∑ b ∈ range n, A (max a b) (min a b) * v a * v b
/-- The energy that the responses to the pairs l spend on a vector v, with the weight w x i on coefficient i for the pair x. -/
def spent (φ : Fns) (l : List Pair) (w : Pair → ℕ → ℤ) (v : ℕ → ℝ) : ℝ := (l.map fun x =>
  ∑ i ∈ range 256, w x i * (∑ b ∈ range 256, turn (φ.challenge x.1) i b * v b) ^ 2).sum
/-- A pair with a hash of 48 bytes, a challenge that passes, and m distinct places in each row. -/
def Pair.Sound (φ : Fns) (m : ℕ) (x : Pair) : Prop := x.1.length = 48 ∧ (∃ z ∈ φ.ball x.1, Passes z) ∧ x.2.Nodup ∧
  (∀ p ∈ x.2, p < 1536) ∧ ∀ r < 6, (inRow x.2 r).length = m
/-- The time that a reading of the clocks grants: none after the end date, and no more than the date shows since the start and
since the date that the process passed when it made the counts. That this date is true is the caller's duty. -/
def Counts.seen (c : Counts) (now : Now) : ℕ := match c.way with
  | .clock start stop => if now.late ≤ stop then min (min now.elapsed (now.late - start)) (now.late - c.made) else 0
  | .disk => 0
/-- What a life of counts has seen: the answered pairs, the number of passed Opens, and the most time that a reading granted. -/
structure Past where (pairs : List Pair) (opens elapsed : ℕ)
/-- The counts that calls reach from zero. On disk a life goes on through loads of the newest record. By a clock each process
has a life of its own. -/
inductive Reached (φ : Fns) : Counts → Past → Prop
  | zero {gid i ρ way} (made) : ρ ∈ rows → gid.length = 64 → Reached φ (.zero gid i ρ way made) ⟨[], 0, 0⟩
  | «open» {c l} (cm now) : Reached φ c l → Reached φ (c.open φ cm now).2
      ⟨l.pairs, l.opens + if (c.open φ cm now).1.toBool then 1 else 0, max l.elapsed (c.seen now)⟩
  | answer {c l} (cm now) (x : List (ℕ × Pair)) : Reached φ c l → (∀ y ∈ x, y.2.Sound φ c.ρ.m) → Reached φ (c.answer φ cm x now).2
      ⟨l.pairs ++ if (c.answer φ cm x now).1.toBool then x.map (·.2) else [], l.opens, max l.elapsed (c.seen now)⟩
  | close {c l} (cm) : Reached φ c l → Reached φ (c.close cm) l
  | hold {c l} (reply) : Reached φ c l → Reached φ (c.hold φ reply).2 l
  | release {c l} (h) : Reached φ c l → Reached φ (c.release φ h).2 l
  | load {c l c'} (reply) : Reached φ c l → c.way = .disk →
      Counts.read φ c.gid c.i c.ρ (c.hold φ reply).1.head (Matrices.bytes c.matrices) = .ok c' → Reached φ c' l
/-- The attempts of a state whose flag is set give sound pairs, and answer the challenge of their hash. -/
def Flagged.Sound (φ : Fns) (f : Flagged) : Prop :=
  ∀ j < f.owner.ρ.K, ∀ z ∈ f.ready j, Pair.Sound φ f.owner.ρ.m (z.ctilde, z.I) ∧ φ.ball z.ctilde = some z.c
end Refine.RimeCapped
