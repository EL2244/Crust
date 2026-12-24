import Refine.RimeCappedLevers.Statement.Coordinator
/-! # Energy, sound pairs and the counts that calls reach

These definitions are on the functions of specs/rime-capped-levers.md alone, at the rows for both files that World names, and no claim says what the counts bound. -/
noncomputable section
namespace Refine.RimeCappedLevers
open Finset Rust Fips204 RimeCapped
open RimeCappedAny (KeepsLedger)

/-- The energy that the responses to the pairs l spend on a vector v, with the weight w x i on coefficient i for the pair x. -/
def spent (φ : Fns) (l : List Pair) (w : Pair → ℕ → ℤ) (v : ℕ → ℝ) : ℝ := (l.map fun x =>
  ∑ i ∈ range 256, w x i * (∑ b ∈ range 256, turn (charged φ x.1) i b * v b) ^ 2).sum
/-- A pair with a fit value of 48 bytes, and m distinct places in each scored row. -/
def Sound (φ : Fns) (m : ℕ) (x : Pair) : Prop := x.1.length = 48 ∧ (fit φ x.1).isSome ∧ x.2.Nodup ∧
  (∀ p ∈ x.2, 256 ≤ p ∧ p < 1536) ∧ ∀ s < 5, (inRow x.2 (s + 1)).length = m
/-- The time that a reading of the clocks grants: none after the end date, and no more than both clocks have run since the counts
were made. -/
def Counts.seen (c : Counts) (now : Now) : ℕ := match c.way with
  | .clock _ stop => if now.late ≤ stop then min (now.reading - c.since.reading) (now.late - c.since.late) else 0
  | .disk => 0
/-- The counts that calls reach from zero. On disk a life goes on through loads of the newest record. By a clock each process
has a life of its own. -/
inductive Reached (φ : Fns) : Counts → Past → Prop
  | zero {gid i ρ} : ρ ∈ rows → gid.length = 64 → Reached φ (.zero gid i ρ .disk) ⟨[], 0, 0⟩
  | byClock {gid i ρ way now c} : ρ ∈ rows → gid.length = 64 → Counts.byClock gid i ρ way now = .ok c → Reached φ c ⟨[], 0, 0⟩
  | «open» {c l} (cm now) : Reached φ c l → Reached φ (c.open φ cm now).2
      ⟨l.pairs, l.opens + if (c.open φ cm now).1.toBool then 1 else 0, max l.elapsed (c.seen now)⟩
  | answer {c l} (cm now) (x : List (ℕ × Pair)) : Reached φ c l → (∀ y ∈ x, Sound φ c.ρ.m y.2) → Reached φ (c.answer φ cm x now).2
      ⟨l.pairs ++ if (c.answer φ cm x now).1.toBool then x.map (·.2) else [], l.opens, max l.elapsed (c.seen now)⟩
  | stamp {c l} : Reached φ c l → Reached φ c.stamp l
  | close {c l} (cm) : Reached φ c l → Reached φ (c.close cm) l
  | hold {c l} (reply) : Reached φ c l → Reached φ (c.hold φ reply).2 l
  | rewrite {c l} : Reached φ c l → Reached φ (c.rewrite φ).2 l
  | release {c l} (h) : Reached φ c l → Reached φ (c.release φ h).2 l
  | load {c l c'} (reply) : Reached φ c l → c.way = .disk →
      Counts.read φ c.gid c.i c.ρ (c.hold φ reply).1.head (Matrices.bytes c.matrices) = .ok c' → Reached φ c' l
/-- The attempts of a state whose flag is set give sound pairs, and answer the c' of their value. -/
def Flagged.Sound (φ : Fns) (f : Flagged) : Prop :=
  ∀ j < f.owner.ρ.K, ∀ z ∈ f.ready j, RimeCappedLevers.Sound φ f.owner.ρ.m (z.ctilde, z.I) ∧ fit φ z.ctilde = some z.c
end Refine.RimeCappedLevers
