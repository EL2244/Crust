import Ml87.Nilas.Statement.RowsU
-- A copy of `Nilas.Statement.FewU` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # Theorem B for a verifier whose list repeats no key more than `R` times

The premise `Ranked R` speaks of the adversary's outputs. Here it moves into the win: the verifier takes only a list that holds
no key more than `R` times, and the claims hold for every adversary. For a list of distinct keys `R = 1`, so SelfTargetMSIS-87
(two calls of `H`) stands once for each identity key. The reductions run the adversary with such outputs dropped,
which costs one pass over its list. The win tests one vouch, as in `Nilas.Bound`. `Nilas.Witness.Few` carries the bound to the whole
verifier and shows that the dropped shadow of a quantum adversary is again such a shadow. -/
noncomputable section
namespace Nilas.U
open Common ShortLived Classical
variable (P : Params) (I : SigScheme Bytes fun _ => Out) (R : ℕ)

variable {I} in
/-- The output's list holds no key more than `R` times. -/
def Few (o : Output I) : Prop := ∀ k, o.L.keys.count k ≤ R
variable {P I} in
/-- The adversary, with each other output given a list that is not well formed. -/
def few (𝒜 : Adversary P I) : Adversary P I := fun i =>
  (fun o => if Few R o then o else { o with L := { o.L with n := 0 } }) <$> 𝒜 i
/-- The game of `Nilas.Bound`, where a win also needs such a list. -/
def gameFew (n : ℕ) (𝒜 : Adversary P I) : Code I.PK P.b Prop := do
  let a ← sample (unif (Rho × Mat))
  let keys := List.ofFn (← each n fun _ => onH P I I.keygen)
  let r ← ((𝒜 (a, keys.map (·.1))).serve (Nilas.host P I a) ⟨keys, [], fun _ => none, 0, []⟩).via (signing P I keys)
  if Few R r.1 then wins P I a r.1 r.2 else pure False
def chanceFew (n : ℕ) (𝒜 : Adversary P I) : ℝ := (lazy Point.law (gameFew P I R n 𝒜) (fun _ => none) True).toReal

/-- **Theorem B with the premise in the win**, against classical adversaries. -/
def BoundFew : Prop := ∀ (P : Params) (I : SigScheme Bytes fun _ => Out) [Inhabited I.Sig] (W : Widths) (σ0 : ℝ × ℝ)
  (eS μ : ℝ) (n R q qS U w qI : ℕ) (𝒜 : Adversary P I), (signer P).Fit W eS μ → Many.Splits (signer P) W σ0 →
  Bounded I qI → Counted P I 𝒜 q qS U w → chanceFew P I R n 𝒜 ≤ classicalSide P I U W σ0 eS μ n R q qS w qI (few R 𝒜)
/-- **At the rows**, with the terms of `AtRows`. -/
def AtRowsFew : Prop := ∀ w ∈ rows, ∀ (T L n R q qS U m : ℕ) (𝒜 : Adversary (rowParams w T) (stock L)),
  Counted _ _ 𝒜 q qS U m → calls (rowParams w T) n q qS m (2 * L + 4) ≤ 2 ^ 128 → U ≤ 2 ^ 40 →
  chanceFew _ _ R n 𝒜 ≤ outer w T L n (few R 𝒜) m + (1 + 1 / 2 ^ 23) * lattice w T L n R U (few R 𝒜) + 1 / 2 ^ 203 +
    R * n / 2 ^ 149 + n / 2 ^ 240
/-- **At the rows, against quantum adversaries**, with the terms of `AtRowsQuantum`. Dropping an output is a classical last
step on the adversary's own registers, with no call. -/
def AtRowsFewQuantum : Prop := ∀ w ∈ rows, ∀ (T L n R q d h qS U m C N : ℕ)
  (𝒜 : Quantum.Attacker ((Rho × Mat) × List (stock L).PK) (Move (rowParams w T) (stock L)) Move.Reply (Output (stock L))),
  𝒜.Caps Move.isOracle 1 q d h → Moves _ _ 𝒜.shadow qS U m →
  h + own (rowParams w T) n qS m (2 * L + 4) + 30000 * (U + 1) ≤ C → q + C ≤ N → d ≤ q → U ≤ 2 ^ 40 → N ≤ 2 ^ 256 →
  chanceFew _ _ R n 𝒜.shadow ≤ outer w T L n (few R 𝒜.shadow) m + 1.002 * lattice w T L n R U (few R 𝒜.shadow) +
    N ^ 3 / 2 ^ 505 + U * (d + 1) * N / 2 ^ 359 + R * n / 2 ^ 149 + n * ((d + C) * N ^ 2) / 2 ^ 496
end Nilas.U
