import LowerBounds.Copies.Statement.Budget
/-! # The shared budget with challenges from a random oracle

In `Budget` each attempt meets a challenge that is drawn afresh. Here all challenges come from one function `H`, drawn first
with independent values and shared by all processes. A process may query `H` at any points and decide from the answers.
An attempt names a point `p`, as `(μ, w₁)` in ML-DSA, and meets the challenge `H p`. The bounds of `Budget` hold with one more
term: the chance that an attempt names a point that was queried or used before. The points are numbered `0, .., P - 1`.
The attacker does not see the queries. Code of corrupt parties that queries `H` counts among the processes.

The first query at a point must be read as the attempt, since a process that queries its own point before its attempt is
never fresh. No claim bounds the added chance, which depends on the entropy of the messages. The two hashes of FIPS 204,
to a seed and from the seed to a challenge, are one oracle here. -/
noncomputable section
namespace LowerBounds.Copies
open Classical Finset Common LowerBounds.Leak
open scoped ENNReal NNReal

/-- A program that queries the oracle of challenges. -/
abbrev Asking (P : ℕ) := Prog (Fin P) fun _ => Poly

/-- The result of a program under the oracle `H`, with the list of points that it queried. -/
def logged {P : ℕ} {α : Type} (H : Fin P → Poly) : Asking P α → PMF (α × List (Fin P))
  | .ret a => PMF.pure (a, [])
  | .draw p k => p.bind fun b => logged H (k b)
  | .ask x k => (logged H (k (H x))).map fun r => (r.1, x :: r.2)

/-- One step of a run: what the attacker sees, the points that the process queried, and the point of its attempt. -/
abbrev Entry (Out : Type) (ℓ P : ℕ) := Seen Out ℓ × List (Fin P) × Option (Fin P)

/-- A key with its processes, as `Capped`, whose code queries the oracle and names a point for each attempt. -/
structure Hashed (Ω K ι St In Out : Type) (ℓ P : ℕ) where
  start : PMF Ω
  key : Ω → Vec ℓ ℤ
  first : Ω → ι → St
  record : Ω → K
  who : ℕ → ι
  act : ℕ → St → In → Asking P (St × Out × Option (Vec ℓ ℤ × Fin P))
  learn : St → Poly → St
  chal : PMF Poly

variable {Ω K ι W St In Out : Type} {ℓ P : ℕ}

/-- The responses in a run. -/
def responses (h : List (Entry Out ℓ P)) : List (Poly × Vec ℓ ℤ) := samples (h.map Prod.fst)

/-- The points that were queried or named by an attempt. -/
def used (h : List (Entry Out ℓ P)) : List (Fin P) := h.flatMap fun e => e.2.1 ++ e.2.2.toList

/-- Each of the first `Q` attempts names a point that was neither queried in its step nor used in an earlier one. -/
def Fresh (Q : ℕ) (h : List (Entry Out ℓ P)) : Prop :=
  ∀ h₀ e, h₀ ++ [e] <+: h → (responses h₀).length < Q → ∀ p ∈ e.2.2, p ∉ e.2.1 ∧ p ∉ used h₀

namespace Hashed
variable (S : Hashed Ω K ι St In Out ℓ P)

/-- The network under the key `s` and the oracle `H`. An attempt at `p` shows `c = H p` and `y + c s`. -/
def net (s : Vec ℓ ℤ) (H : Fin P → Poly) : Net ι St In (Entry Out ℓ P) where
  who := S.who
  step t st m := (logged H (S.act t st m)).map fun r => match r.1.2.2 with
    | none => (r.1.1, (r.1.2.1, none), r.2, none)
    | some (y, p) => (S.learn r.1.1 (H p), (r.1.2.1, some (H p, y + scale (H p) s)), r.2, some p)

/-- The key and the run of `n` steps under the attacker `A`, which reads its record and what is shown. -/
def play (A : K → List (Seen Out ℓ) → In) (n : ℕ) : PMF (Vec ℓ ℤ × List (Entry Out ℓ P)) :=
  S.start.bind fun ω => (each P fun _ => S.chal).bind fun H =>
    ((S.net (S.key ω) H).run (fun h => A (S.record ω) (h.map Prod.fst)) n (S.first ω, [])).map fun x => (S.key ω, x.2)

/-- The number of responses that process `i` has given. -/
def answers (i : ι) (h : List (Entry Out ℓ P)) : ℕ :=
  (h.mapIdx fun t e => if S.who t = i ∧ e.1.2.isSome then 1 else 0).sum

/-- The class of `Capped.Short`, under every oracle. -/
structure Short (v : ℝ≥0) (η B : ℕ) : Prop where
  key : ∀ ω, size (S.key ω) ≤ η
  nonce : ∀ H t st m, ∀ r ∈ (logged H (S.act t st m)).support, ∀ a ∈ r.1.2.2, size a.1 ≤ B
  square : ∀ H t st m k, mean (logged H (S.act t st m)) (fun r => r.1.2.2.elim 0 fun a => .ofReal ((a.1 k : ℝ) ^ 2)) ≤
    v * (logged H (S.act t st m)).toOuterMeasure {r | r.1.2.2.isSome}

variable (π : Worlds ι W) (B : K → W → List (Option (Seen Out ℓ)) → In) (quiet : In) (n : ℕ)

/-- The run in which all worlds are played at once. -/
def together : PMF (Vec ℓ ℤ × List (Entry Out ℓ P)) := S.play (fun k => π.merged S.who (B k)) n

/-- The number of responses that process `i` gives when its world is played alone. -/
def lone (i : ι) : PMF ℕ := (S.play (fun k => π.alone S.who (B k) quiet i) n).map fun z => S.answers i z.2

/-- The chance that the estimate from the first `Q` responses in the run of all worlds is the key. -/
def win (est : Estimate ℓ) (Q : ℕ) : ℝ≥0∞ :=
  (S.together π B n).toOuterMeasure {z | est ((responses z.2).take Q) = z.1}

/-- The chance that one of the first `Q` attempts in the run of all worlds names a point that was used before. -/
def stale (Q : ℕ) : ℝ≥0∞ := (S.together π B n).toOuterMeasure {z | ¬ Fresh Q z.2}
end Hashed

/-- **`Q` responses at new points give the key**, under any attacker. -/
def OracleRecovery : Prop :=
  ∀ (Ω K ι St In Out : Type) (ℓ P Q n η B : ℕ) (v : ℝ≥0) (ε : ℝ≥0∞) (est : Estimate ℓ)
    (S : Hashed Ω K ι St In Out ℓ P) (A : K → List (Seen Out ℓ) → In), S.Short v η B → Ceiling S.chal v η B est Q ε →
    (S.play A n).toOuterMeasure
      {z | Q ≤ (responses z.2).length ∧ Fresh Q z.2 ∧ est ((responses z.2).take Q) ≠ z.1} ≤ ε

/-- **The shared budget for sure counts, with a random oracle.** -/
def OracleSure : Prop :=
  ∀ (Ω K ι W St In Out : Type) [Fintype ι] (ℓ P Q n η B : ℕ) (v : ℝ≥0) (ε : ℝ≥0∞) (est : Estimate ℓ)
    (S : Hashed Ω K ι St In Out ℓ P) (π : Worlds ι W) (A : K → W → List (Option (Seen Out ℓ)) → In) (quiet : In)
    (X : ι → ℕ), S.Short v η B → Ceiling S.chal v η B est Q ε → Q ≤ ∑ i, X i →
    1 ≤ S.win π A n est Q + ∑ i, (S.lone π A quiet n i).toOuterMeasure {x | x < X i} + ε + S.stale π A n Q

/-- **The shared budget for mean counts, with a random oracle.** -/
def OracleMean : Prop :=
  ∀ (Ω K ι W St In Out : Type) [Fintype ι] (ℓ P Q n η B c : ℕ) (v : ℝ≥0) (ε : ℝ≥0∞) (est : Estimate ℓ)
    (S : Hashed Ω K ι St In Out ℓ P) (π : Worlds ι W) (A : K → W → List (Option (Seen Out ℓ)) → In) (quiet : In),
    S.Short v η B → Ceiling S.chal v η B est Q ε →
    ∑ i, mean (S.lone π A quiet n i) (fun x => (min x c : ℕ)) ≤
      Q + Fintype.card ι * c * (S.win π A n est Q + ε + S.stale π A n Q)
end LowerBounds.Copies
