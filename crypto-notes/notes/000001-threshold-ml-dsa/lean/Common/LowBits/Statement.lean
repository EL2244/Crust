import Common.Hardness
import Common.Regularity.Statement
/-! # The low part of the public vector is no secret

Security proofs for ML-DSA give the forger all of `t = 2^d t₁ + t₀`, while the standard's public key holds `t₁` alone.
This file states that `t₀` does not help a forger who may ask for signatures, since it can be computed from them.

Each signature shows `u = c t₀ + r₀` over the integers, where the signer's test keeps `|r₀| ≤ B = γ₂ - β - 1`. So `t₀`
satisfies the linear inequalities `|u - c x| ≤ B`. After enough signatures it is the only real point that does, and a
linear program finds it. This needs no randomness of the challenges. So there are claims for fixed functions in place of
`H` and ExpandA, with a term for atypical keys that is a premise on these functions, and claims for a random `H`.

The games are those of `Common.Hardness`: keys and nonces are ideal draws, the signer's loop has a bound `L`, and messages
are the strings `M'` of whole bytes. The deterministic signer, a loop with no bound and pre-hashed messages are outside.
The reduction ends in a game with signing queries, also where the forger asks for none. At `N = 2^38` it reads `2^49.7`
bytes of signatures and solves six systems of `2^47` inequalities in 256 unknowns. No claim counts this time. -/
noncomputable section
namespace Common.LowBits
open Classical Finset Regularity
open scoped BigOperators
variable {α : Type}

/-- What one signature shows: the challenge `c` and the vector `u`. -/
structure Row where (c : Fin 256 → ℤ) (u : Vec 6 ℤ)
/-- The row of the signature `s`, from the verifier's own values `v = A z - c 2^d t₁` and `w₁ = UseHint(h, v)`. The
argument `t1` is `2^d t₁`. -/
def Row.of (A : Mat) (t1 : Vec 6 Fq) (s : Sig) (c : Fin 256 → ℤ) : Row :=
  let v := A.app s.z - scale c t1
  ⟨c, centred fun k => v k - 523776 * (useHint (s.h k) (v k)).val⟩
/-- The real vector `x` satisfies the inequalities of all rows. -/
def Fits (rows : List Row) (x : Vec 6 ℝ) : Prop := ∀ r ∈ rows, ∀ k, |r.u k - scale r.c x k| ≤ 261691
/-- A solver for systems of linear inequalities. If the challenges are short and exactly one real point fits, an integer
one, it returns that point. An exact solver of linear programs does this in polynomial time. By Cramer's rule and
Hadamard's bound, so does one that meets each inequality up to `2^-724` and rounds. -/
structure Solver where
  solve : List Row → Vec 6 ℤ
  finds : ∀ rows x, (∀ r ∈ rows, ∑ i, r.c i ^ 2 ≤ 49) → (∀ y, Fits rows y ↔ y = fun k => ((x k : ℤ) : ℝ)) → solve rows = x

section Reduction
variable (W : World) (pre : Bytes)
/-- A program that calls the world's oracles and the signer. -/
abbrev Asker := Prog (W.Q ⊕ Bytes) (Two W.R fun _ => Option Sig)
/-- A forger starts from `ρ`, `A` and what the game shows of `t`. -/
abbrev Forger (α : Type) := (Rho × Mat) × Vec 6 Fq → Asker W α
/-- The fixed prefix `pre` (the context field of FIPS 204, say) and 64 random bytes. -/
def message : PMF Bytes := (fun m => pre ++ List.ofFn m) <$> unif Dig
/-- Asks for a signature on a random message, and reads its row. -/
def probe (k : (Rho × Mat) × Vec 6 Fq) : Asker W (Option Row) := do
  let m ← sample (message pre)
  let answer : Option Sig ← call (R := Two W.R fun _ => Option Sig) (Sum.inr m)
  answer.elim (pure none) fun s => do
    let o ← (W.hash s.ct).via fun y => call (R := Two W.R fun _ => Option Sig) (Sum.inl y)
    pure (some (.of k.1.2 k.2 s (sampleInBall o)))
/-- The reduction gets `2^d t₁`. It probes `N` times, solves for `t₀`, and runs `𝒜` once on `2^d t₁ + t₀`. -/
def reduce (S : Solver) (N : ℕ) (𝒜 : Forger W α) : Forger W α := fun k => do
  let rows ← each N fun _ => probe W pre k
  𝒜 (k.1, k.2 + modq (S.solve (List.ofFn rows).reduceOption))
/-- The signer's own failure rate: on a random message it gives up after `L` attempts, or its challenge is zero. -/
def fail (χ : PMF Pair) (L : ℕ) : ℝ := W.Pr do
  let a ← W.matrix; let s ← sample χ; let m ← sample (message pre)
  (← Stock.sign W.hash 55 L a s m).elim (pure True) fun σ => do pure (sampleInBall (← W.hash σ.ct) = 0)
/-- The same rate for one key. -/
def failKey (L : ℕ) (a : Rho × Mat) (s : Pair) : ℝ := W.Pr do
  let m ← sample (message pre)
  (← Stock.sign W.hash 55 L a s m).elim (pure True) fun σ => do pure (sampleInBall (← W.hash σ.ct) = 0)
/-- The share of keys whose signer fails on more than half of all messages, or whose matrix has `L 2^27 fine A > 1`. -/
def atypical (χ : PMF Pair) (L : ℕ) : ℝ := W.Pr do
  let a ← W.matrix; let s ← sample χ
  pure (1 / 2 < failKey W pre L a s ∨ 1 < L * 2 ^ 27 * fine a.2)
end Reduction

/-- A bound on the chance that `N` probes leave more than one solution, for a matrix with `L 2^27 fine A ≤ 1` and a key whose signer answers
with a nonzero challenge on at least half of the messages that are `pre` and 64 more bytes. Each probe excludes a given direction with chance at least `1 / (25 · 10^6)`. A direction
that is left is fixed up to sign by at most 255 of the `256 N` rows, in one of six ring elements. The bound passes 1 below
about `2^37.5` probes. -/
def cone (N : ℕ) : ℝ := 12 * (256 * N + 1) ^ 255 * (1 - 1 / 25000000) ^ (N - 255)
/-- Keys with coefficients in `[-4, 4]`, such as `Stock.key`, also after a test on `s` alone. `ForAnyKeys` allows tests
that read `ρ` or `t`. -/
def Short (χ : PMF Pair) : Prop := ∀ s ∈ χ.support, size s.1 ≤ 4 ∧ size s.2 ≤ 4
/-- Forging with `t₀` given is no easier than forging with `t₁` alone, in the ordinary and the strong game, up to the
signer's failure rate, a term `irregular` for the matrix, the cone and a guess of a probed message. -/
def Holds (W : World) (L : ℕ) (irregular : ℝ) : Prop :=
  ∀ (χ : PMF Pair) (pre : Bytes) (S : Solver) (N : ℕ) (𝒜 : Forger W (Bytes × Sig)), Short χ →
  let loss := 2 * fail W pre χ L + irregular + cone N + N / 2 ^ 512
  (W.mldsa true χ L 55).euf W.env 𝒜 ≤ (W.mldsa false χ L 55).euf W.env (reduce W pre S N 𝒜) + loss ∧
  (W.mldsa true χ L 55).suf W.env 𝒜 ≤ (W.mldsa false χ L 55).suf W.env (reduce W pre S N 𝒜) + loss

/-- For all fixed functions in place of `H` and ExpandA. No claim bounds `fail` or the mean of `fine` for the standard's
own functions. `ForTypicalKeys` is sharper. -/
def ForFixedHash : Prop := ∀ H expandA L, Holds (.plain H expandA) L (𝔼 rho, min 1 (L * 2 ^ 27 * fine (expandA rho)))
/-- The form for fixed functions that pays for atypical keys alone. -/
def ForTypicalKeys : Prop := ∀ H expandA χ (L : ℕ) pre S N (𝒜 : Forger (.plain H expandA) (Bytes × Sig)), Short χ →
  let W := World.plain H expandA
  let loss := atypical W pre χ L + cone N + N / 2 ^ 512
  (W.mldsa true χ L 55).euf W.env 𝒜 ≤ (W.mldsa false χ L 55).euf W.env (reduce W pre S N 𝒜) + loss ∧
  (W.mldsa true χ L 55).suf W.env 𝒜 ≤ (W.mldsa false χ L 55).suf W.env (reduce W pre S N 𝒜) + loss
/-- In the random oracle model, alone or beside further oracles, where `A` is uniform. The three claims that follow have
no term `fail`. -/
def ForRandomOracle : Prop := ∀ L, Holds .rom L (L / 2 ^ 368) ∧
  ∀ (Z : Type) (V : Z → Type) (ν : (z : Z) → PMF (V z)), Holds (.romWith ν) L (L / 2 ^ 368)
/-- For stock keys in the random oracle model, no term on the signer is left. FIPS 204 advises no bound on the loop,
and asks for `L ≥ 814` where there is one. No count of calls of `H` enters, so `Quantum/LowBits` applies the claim to
quantum forgers. -/
def ForStockKeys : Prop := ∀ L, 814 ≤ L → L ≤ 2 ^ 64 →
  let Tight (W : World) : Prop := ∀ (pre : Bytes) (S : Solver) (N : ℕ) (𝒜 : Forger W (Bytes × Sig)),
    let loss := 1 / 2 ^ 200 + cone N + N / 2 ^ 512
    W.euf65 true L 𝒜 ≤ W.euf65 false L (reduce W pre S N 𝒜) + loss ∧
    W.suf65 true L 𝒜 ≤ W.suf65 false L (reduce W pre S N 𝒜) + loss
  Tight .rom ∧ ∀ (Z : Type) (V : Z → Type) (ν : (z : Z) → PMF (V z)), Tight (.romWith ν)
/-- The low part of the key has a squared norm above `1.34 · 10^10`, about 1.56 times its mean, or the matrix has `fine A > 2^-190`. For stock keys
and a uniform matrix this has chance at most `2^-204` (`Rare`). -/
def Unusual (a : Rho × Mat) (s : Pair) : Prop := 13400000000 < ∑ k, low (image a.2 s) k ^ 2 ∨ 1 / 2 ^ 190 < fine a.2
def Rare : Prop := World.rom.Pr (do let a ← World.rom.matrix; let s ← sample Stock.key; pure (Unusual a s)) ≤ 1 / 2 ^ 204
/-- For a random `H` and any distribution of the seed and the matrix, such as a fixed ExpandA on a uniform seed. This is
the world of `Fips204/Statement/Derived`. The share of unusual keys is a premise on the matrix. -/
def ForAnyMatrix : Prop := ∀ (Z : Type) (V : Z → Type) (ν : (z : Z) → PMF (V z)) (law : PMF (Rho × Mat)) χ L pre S N,
  Short χ → 814 ≤ L → L ≤ 2 ^ 64 → let W : World := { World.romWith ν with matrix := sample law }
  ∀ 𝒜 : Forger W (Bytes × Sig),
  let loss := (W.Pr do let a ← W.matrix; let s ← sample χ; pure (Unusual a s)) + 1 / 2 ^ 205 + cone N + N / 2 ^ 512
  (W.mldsa true χ L 55).euf W.env 𝒜 ≤ (W.mldsa false χ L 55).euf W.env (reduce W pre S N 𝒜) + loss ∧
  (W.mldsa true χ L 55).suf W.env 𝒜 ≤ (W.mldsa false χ L 55).suf W.env (reduce W pre S N 𝒜) + loss
/-- ML-DSA-65 with the seed, the matrix and the key drawn together from `κ`, as after a test that reads `ρ` or `t`. -/
def jointly (W : World) (full : Bool) (κ : PMF ((Rho × Mat) × Pair)) (L : ℕ) : SigScheme W.Q W.R :=
  { W.mldsa full Stock.key L 55 with
    keygen := (fun k => ((k.1, shown full (image k.1.2 k.2)), k)) <$> sample κ }
/-- For any such distribution of short keys, under fixed functions and under a random `H`. -/
def ForAnyKeys : Prop := ∀ (κ : PMF ((Rho × Mat) × Pair)) (L : ℕ) pre S N,
  (∀ k ∈ κ.support, size k.2.1 ≤ 4 ∧ size k.2.2 ≤ 4) →
  let Loses (W : World) (bad : Rho × Mat → Pair → Prop) (ε : ℝ) : Prop := ∀ 𝒜 : Forger W (Bytes × Sig),
    let loss := (W.Pr do let k ← sample κ; pure (bad k.1 k.2)) + ε + cone N + N / 2 ^ 512
    (jointly W true κ L).euf W.env 𝒜 ≤ (jointly W false κ L).euf W.env (reduce W pre S N 𝒜) + loss ∧
    (jointly W true κ L).suf W.env 𝒜 ≤ (jointly W false κ L).suf W.env (reduce W pre S N 𝒜) + loss
  (∀ H expandA, Loses (.plain H expandA)
    (fun a s => 1 / 2 < failKey (.plain H expandA) pre L a s ∨ 1 < L * 2 ^ 27 * fine a.2) 0) ∧
  (814 ≤ L → L ≤ 2 ^ 64 → Loses .rom Unusual (1 / 2 ^ 205) ∧
    ∀ (Z : Type) (V : Z → Type) (ν : (z : Z) → PMF (V z)), Loses (.romWith ν) Unusual (1 / 2 ^ 205))

/-- A forger that asks for no signature, as a forger that may. -/
def silent (W : World) (ℬ : (Rho × Mat) × Vec 6 Fq → W.Prog α) : Forger W α := fun k =>
  (ℬ k).via fun y => call (R := Two W.R fun _ => Option Sig) (Sum.inl y)
/-- A forgery from the key alone wins the game with a signer. So the claims above bound key-only forgery with `t₀` given
by EUF-CMA with `t₁` alone and `N` signing queries. -/
def KeyOnly : Prop := ∀ (W : World) full χ L ℬ, W.nma full χ 55 ℬ = (W.mldsa full χ L 55).euf W.env (silent W ℬ)
/-- The reduction asks for `N` more signatures than `𝒜`. -/
def Asks : Prop := ∀ (W : World) pre S N (𝒜 : Forger W (Bytes × Sig)) n,
  (∀ k, (𝒜 k).Calls Sum.isRight n) → ∀ k, (reduce W pre S N 𝒜 k).Calls Sum.isRight (n + N)
/-- It makes `N` more calls to the oracles than `𝒜`, if a hash is one call. Fixed functions take no call. -/
def Hashes : Prop := ∀ (W : World) pre S N (𝒜 : Forger W (Bytes × Sig)) n, (∀ x, (W.hash x).Calls (fun _ => true) 1) →
  (∀ k, (𝒜 k).Calls Sum.isLeft n) → ∀ k, (reduce W pre S N 𝒜 k).Calls Sum.isLeft (n + N)
/-- Each new request begins with the prefix, so the probes keep the format of the interface that the prefix names. -/
def Keeps : Prop := ∀ (W : World) pre S N (𝒜 : Forger W (Bytes × Sig)) n,
  let foreign : W.Q ⊕ Bytes → Bool := Sum.elim (fun _ => false) fun m => decide (¬ pre <+: m)
  (∀ k, Law.Calls foreign (𝒜 k) n) → ∀ k, Law.Calls foreign (reduce W pre S N 𝒜 k) n
/-- With `2^38` probes the cone term vanishes. -/
def Count : Prop := cone (2 ^ 38) ≤ 1 / 2 ^ 256
/-- The whole loss of `ForStockKeys` is then under `2^-199`. -/
def Total : Prop := 1 / 2 ^ 200 + cone (2 ^ 38) + (2 ^ 38 : ℕ) / 2 ^ 512 ≤ 1 / 2 ^ 199
end Common.LowBits
