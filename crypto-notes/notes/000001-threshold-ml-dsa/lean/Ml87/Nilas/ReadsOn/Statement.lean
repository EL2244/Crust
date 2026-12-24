import Ml87.Nilas.Statement.Rows
import Ml87.Fips204.ReadsOn.Statement
-- A copy of `Nilas.ReadsOn.Statement` at the constants of ML-DSA-87.
/-! # Nilas where SampleInBall reads on

The bounds hold for every run that agrees with the model's up to a short answer of H (`Ml87/Fips204/ReadsOn`). -/
noncomputable section
namespace Nilas.ReadsOn
open Common ShortLived Classical _root_.ReadsOn

/-- The place of H among the game's oracles. -/
def hash (IK : Type) (b : ℕ) : HashAt (Point.law (IK := IK) (b := b)) :=
  ⟨(· matches .h _), fun | .h _, o => o | _, _ => 0,
    fun | .h _, _ => PMF.map_id _ | .list _, e | .share .., e | .key .., e | .turn _, e | .nonce .., e | .spin .., e => nomatch e⟩
/-- The step. `calls` is the count of all calls in a run that `Nilas.Bound` uses, those of the identity keys among them. -/
def Step : Prop := ∀ (P : Params) (I : SigScheme Bytes fun _ => Out) (n q qS U m qI : ℕ) (𝒜 : Adversary P I),
  Bounded I qI → Counted P I 𝒜 q qS U m →
  Within (hash I.PK P.b) (game P I n 𝒜) (chance P I n 𝒜 + calls P n q qS m qI / 2 ^ 331)
/-- The bound of `Nilas.AtRows`. The new term is at most 2^-203. -/
def Lead : Prop := ∀ w ∈ rows, ∀ (T L n q qS U m : ℕ) (𝒜 : Adversary (rowParams w T) (stock L)),
  Counted _ _ 𝒜 q qS U m → calls (rowParams w T) n q qS m (2 * L + 4) ≤ 2 ^ 128 → U ≤ 2 ^ 40 →
  Within (hash _ _) (game _ _ n 𝒜)
    (outer w T L n 𝒜 m + 1.004 * lattice w T L n U 𝒜 + 1 / 2 ^ 203 + calls (rowParams w T) n q qS m (2 * L + 4) / 2 ^ 331)
/-- The same bound for the game with the whole verifier. -/
def Verified : Prop := ∀ w ∈ rows, ∀ (T L n q qS U m : ℕ) (𝒜 : Adversary (rowParams w T) (stock L)),
  Counted _ _ 𝒜 q qS U m → calls (rowParams w T) n q qS m (2 * L + 4) ≤ 2 ^ 128 → U ≤ 2 ^ 40 →
  Within (hash _ _) (Nilas.Verified.game _ _ n 𝒜)
    (outer w T L n 𝒜 m + 1.004 * lattice w T L n U 𝒜 + 1 / 2 ^ 203 + calls (rowParams w T) n q qS m (2 * L + 4) / 2 ^ 331)
/-- `Nilas.game` in three parts, with the matrix and the identity keys in the state. -/
def parts (P : Params) (I : SigScheme Bytes fun _ => Out) (n : ℕ) : Game ((Rho × Mat) × List I.PK) (Move.Reply (P := P) (I := I)) (Output I) :=
  .on (σ := ((Rho × Mat) × List (I.PK × I.SK)) × State P I) Point.law
    (do let a ← sample (unif (Rho × Mat)); let keys := List.ofFn (← each n fun _ => onH P I I.keygen)
        pure ((a, keys.map (·.1)), (a, keys), ⟨keys, [], fun _ => none, 0, []⟩))
    (fun x s => (fun r => (r.1, s.1, r.2)) <$> (host P I s.1.1 x s.2).via (signing P I s.1.2)) fun o s => (decide ·) <$> wins P I s.1.1 o s.2
/-- The step for each adversary with gains v, where `own` counts the game's calls, and the bound of `Nilas.AtRowsQuantum`. -/
def Quantum : Prop :=
  (∀ (P : Params) (I : SigScheme Bytes fun _ => Out) (n qS U m qI : ℕ) (𝒜 : Adversary P I) (v : Gains),
    Bounded I qI → Moves P I 𝒜 qS U m → v.Bounds Move.isOracle 𝒜 → (parts P I n).chance 𝒜 = chance P I n 𝒜 ∧
    WithinGames (parts P I n) (hash I.PK P.b) Move.isOracle 𝒜 (chance P I n 𝒜 + max 0 (v.search 1 (own P n qS m qI) (1 / 2 ^ 331)))) ∧
  ∀ w ∈ rows, ∀ (T L n q d h qS U m N : ℕ)
    (𝒜 : Quantum.Attacker ((Rho × Mat) × List (stock L).PK) (Move (rowParams w T) (stock L)) Move.Reply (Output (stock L))),
    𝒜.Caps Move.isOracle 1 q d h → Moves _ _ 𝒜.shadow qS U m →
    q + h + own (rowParams w T) n qS m (2 * L + 4) ≤ N → d ≤ q → U ≤ N → N ≤ 2 ^ 256 →
    WithinGames (parts _ _ n) (hash _ _) Move.isOracle 𝒜.shadow (outer w T L n 𝒜.shadow m + 1.006 * lattice w T L n U 𝒜.shadow +
      N ^ 3 / 2 ^ 506 + U * (d + 1) * N / 2 ^ 359 + max 0 ((Gains.quantum q d h).search 1 (own (rowParams w T) n qS m (2 * L + 4)) (1 / 2 ^ 331)))
/-- The answers that count as short are those of H. -/
def Marks : Prop := ∀ (IK : Type) (b : ℕ) y o, o ∈ (hash IK b).short (.h y) ↔ o ∈ Fips204.LongBall.short
end Nilas.ReadsOn
