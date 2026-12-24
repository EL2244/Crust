import Mathlib

/-!
# A short nonce cannot be jointly secret for free

Statements only; `LowerBounds.Joint.Main` proves each claim.

Schnorr's nonce is a sum of pieces modulo the group order. It is uniform, so one honest piece hides all of it. A nonce
coordinate `Y` of ML-DSA is short: it never leaves an interval of width `W`, well below the modulus `q`. It cannot wrap
around the modulus, so a congruence that it satisfies is an equation over the integers, and then the parties must split
the variance of `Y` among them.

The *hidden variance* of party `h` is the mean variance of `Y` given all that the other parties hold. It measures what
no predictor can do, efficient or not. A small value is an attack only where a real coalition can run the predictor, in
feasible time and without the honest party's keys. The theorems hold for views cut at any moment at which the pieces are
fixed. The claims on calls count entropy and are read before a commitment to the nonce opens, since `w₁` shows 6,144 bits.
The claims on variance keep their content after it.

The coalition is unbounded and holds all long-term material and the hash. So only fresh coins hide anything: a nonce that
dealt, stored or encrypted material fixes has hidden variance 0, and the nonce of FIPS 204, expanded from the key and 256
bits of `rnd`, hides at most 256 bits. "The standard's nonce" below means an ideal uniform draw on its range. Short seeds
that a PRG expands, OT extension and encryption are ways out, since no real coalition can run the predictor there.

* `ClaimOrder`, `ClaimNoWrap`, `ClaimDegree`: independent inputs. Hidden variances sum to at most the order of `Y`
  times `Var(Y)`, and a short value that is congruent to terms of at most `D` inputs has order at most `D`.
* `ClaimProtocol`, `ClaimClipped`, `ClaimStockWidth`: the same for protocols of any number of rounds, for a nonce that
  leaves its interval now and then, and at the sizes of ML-DSA-65.
* `ClaimPairwise`: pairwise correlations with no message hide at most twice the variance in all.
* `ClaimCallsBox`, `ClaimCalls`, `ClaimStockCalls`: with ideal two-party calls, such as oblivious transfers, hiding
  the nonce costs calls in every attempt.
* `ClaimUniformSum`, `ClaimParity`, `ClaimOpenedSquare`: the ways out, each a value that every party hides in full.
-/

noncomputable section
open Finset

namespace LowerBounds.Joint

/-! ## Finite distributions -/

/-- Independent inputs: input `i` takes values in the finite type `X i` with weights `p i`. -/
structure Inputs {ι : Type*} (X : ι → Type*) [∀ i, Fintype (X i)] where
  p : ∀ i, X i → ℝ
  nonneg : ∀ i x, 0 ≤ p i x
  sum_one : ∀ i, ∑ x, p i x = 1

/-- Inputs that are uniform on a finite set `G`. -/
def uniformInputs (ι G : Type*) [Fintype G] [Nonempty G] : Inputs (fun _ : ι => G) :=
  ⟨fun _ _ => 1 / Fintype.card G, fun _ _ => by positivity, fun _ => by simp⟩

namespace Inputs
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {X : ι → Type*} [∀ i, Fintype (X i)] (P : Inputs X)

/-- The weight of an outcome: the product of the weights of its inputs. -/
def wt (ω : ∀ i, X i) : ℝ := ∏ i, P.p i (ω i)
/-- The mean of `f`. -/
def mean (f : (∀ i, X i) → ℝ) : ℝ := ∑ ω, P.wt ω * f ω
/-- The variance of `f`. -/
def var (f : (∀ i, X i) → ℝ) : ℝ := P.mean fun ω => (f ω - P.mean f) ^ 2
/-- `Eₕ f = E[f | all inputs but h]`: the average of `f` over input `h` alone. -/
def avg (h : ι) (f : (∀ i, X i) → ℝ) (ω : ∀ i, X i) : ℝ := ∑ x, P.p h x * f (Function.update ω h x)
/-- The hidden variance of input `h`: `E Var(f | all inputs but h)`. -/
def hiddenVar (f : (∀ i, X i) → ℝ) (h : ι) : ℝ := P.mean fun ω => (f ω - P.avg h f ω) ^ 2
/-- The Hoeffding part of `f` on the set `U`: apply `1 - Eᵢ` for each input `i` in `U` and `Eᵢ` for each other input
(these operators commute). It depends on the inputs in `U` alone and has mean zero in each of them. -/
def part (U : Finset ι) (f : (∀ i, X i) → ℝ) : (∀ i, X i) → ℝ :=
  (univ : Finset ι).toList.foldl (fun g i => if i ∈ U then g - P.avg i g else P.avg i g) f
/-- `f` has order at most `D`: its parts on more than `D` inputs vanish. -/
def OrderLe (D : ℕ) (f : (∀ i, X i) → ℝ) : Prop := ∀ U : Finset ι, D < U.card → P.part U f = 0
end Inputs

open Classical in
/-- `E[f | g]` at `ω`, on a finite space with weights `w`: the mean of `f` over the points where `g` has the value
`g ω`. -/
def condMean {Ω T : Type*} [Fintype Ω] (w : Ω → ℝ) (g : Ω → T) (f : Ω → ℝ) (ω : Ω) : ℝ :=
  (∑ ω' ∈ univ.filter (fun ω' => g ω' = g ω), w ω' * f ω') / ∑ ω' ∈ univ.filter (fun ω' => g ω' = g ω), w ω'

/-- `E Var(f | g)`. -/
def condVar {Ω T : Type*} [Fintype Ω] (w : Ω → ℝ) (g : Ω → T) (f : Ω → ℝ) : ℝ :=
  ∑ ω, w ω * (f ω - condMean w g f ω) ^ 2

open Classical in
/-- The conditional entropy `H(f | g)` in bits. -/
def condEnt {Ω T V : Type*} [Fintype Ω] (w : Ω → ℝ) (g : Ω → T) (f : Ω → V) : ℝ :=
  -∑ ω, w ω * Real.logb 2 ((∑ ω' ∈ univ.filter (fun ω' => g ω' = g ω ∧ f ω' = f ω), w ω') /
    ∑ ω' ∈ univ.filter (fun ω' => g ω' = g ω), w ω')

/-- `f` never leaves an interval of width `W`. -/
def Width {Ω : Type*} (W : ℝ) (f : Ω → ℝ) : Prop := ∃ a, ∀ ω, a ≤ f ω ∧ f ω ≤ a + W

/-- `Y` is congruent modulo `q` to a sum of terms `φₑ`, one for each set `e` of at most `D` parties, where `φₑ` reads
only what the parties in `e` see (`see ω i` is what party `i` sees at the outcome `ω`). The terms and the modulus are
real, and the congruence is up to an integer multiple of `q`. At `D = 1` this is a sum of pieces. -/
def CongDeg {ι Ω : Type*} [Fintype ι] {V : ι → Type*} (see : Ω → ∀ i, V i) (q : ℝ) (D : ℕ) (Y : Ω → ℝ) : Prop :=
  ∃ φ : Finset ι → Ω → ℝ, (∀ e ω ω', (∀ i ∈ e, see ω i = see ω' i) → φ e ω = φ e ω') ∧
    (∀ e, D < e.card → φ e = 0) ∧ ∀ ω, ∃ k : ℤ, Y ω = ∑ e, φ e ω + q * k

/-! ## Independent inputs -/

/-- **The order lemma.** A function of independent inputs is the sum of its parts, distinct parts are orthogonal, and
the hidden variances sum to `∑_U |U| E f_U²`. So they sum to at most the order of `f` times its variance. -/
def ClaimOrder : Prop :=
  ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {X : ι → Type} [∀ i, Fintype (X i)] (P : Inputs X) (f : (∀ i, X i) → ℝ),
    ∑ U, P.part U f = f ∧ (∀ U U', U ≠ U' → P.mean (P.part U f * P.part U' f) = 0) ∧
    ∑ h, P.hiddenVar f h = ∑ U : Finset ι, U.card * P.mean (fun ω => P.part U f ω ^ 2) ∧
    ∀ D, P.OrderLe D f → ∑ h, P.hiddenVar f h ≤ D * P.var f

/-- **The no-wrap lemma.** A value of width `W` that is congruent modulo `q` to terms of at most `D` inputs each has
order at most `D`, if `2^D W < q`. -/
def ClaimNoWrap : Prop :=
  ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {X : ι → Type} [∀ i, Fintype (X i)] (P : Inputs X) (q W : ℝ) (D : ℕ)
    (Y : (∀ i, X i) → ℝ), Width W Y → CongDeg id q D Y → 2 ^ D * W < q → P.OrderLe D Y

/-- **Degree `D`, with a rounding error.** Let `Y` have width `W`, and let `Y - η` be congruent to terms of at most `D`
inputs each, with `|η| ≤ E₀` and `2^D (W + 2 E₀) < q`. Then the hidden variances of the `T` inputs sum to at most
`D Var(Y) + T E₀²`. The error `η` covers rounding, as in a homomorphic evaluation of degree `D`. -/
def ClaimDegree : Prop :=
  ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {X : ι → Type} [∀ i, Fintype (X i)] (P : Inputs X)
    (q W E₀ : ℝ) (D : ℕ) (Y η : (∀ i, X i) → ℝ),
    Width W Y → (∀ ω, |η ω| ≤ E₀) → CongDeg id q D (Y - η) → 2 ^ D * (W + 2 * E₀) < q →
    ∑ h, P.hiddenVar Y h ≤ D * P.var Y + Fintype.card ι * E₀ ^ 2

/-! ## Protocols -/

/-- One step of a protocol among parties `ι` with coins `X i`; a coordinator counts as a party. A party's history lists
what it has received, newest first. In `send i j m`, party `i` sends `j` a message computed from its coins and history.
In `call i j a b`, parties `i` and `j` call an ideal two-party function `f`: `i` gives `a`, `j` gives `b`, and `j`
alone receives `f a b`. -/
inductive Step (ι : Type) (X : ι → Type) (M A B : Type) : Type
  | send (i j : ι) (m : X i → List M → M)
  | call (i j : ι) (a : X i → List M → A) (b : X j → List M → B)

/-- A protocol for each value `κ` of the key: `K` holds all long-term material and public data, with weights `key`, and
the coins are fresh and independent of it. `steps κ` lists the steps, the latest first. The list depends on the key and not
on the coins, so expected counts of steps are means over keys, and a protocol that retries is counted at its longest run.
A coordinator counts as a party. -/
structure Protocol (ι : Type) (X : ι → Type) [∀ i, Fintype (X i)] (K : Type) [Fintype K] (M A B : Type) where
  key : K → ℝ
  key_nonneg : ∀ κ, 0 ≤ key κ
  key_sum : ∑ κ, key κ = 1
  coins : Inputs X
  f : A → B → M
  steps : K → List (Step ι X M A B)

section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {X : ι → Type} [∀ i, Fintype (X i)] {K : Type} [Fintype K]
  {M A B : Type}

/-- The histories after a list of steps. -/
def histories (f : A → B → M) : List (Step ι X M A B) → (∀ i, X i) → ι → List M
  | [], _ => fun _ => []
  | .send i j m :: P, ω =>
      Function.update (histories f P ω) j (m (ω i) (histories f P ω i) :: histories f P ω j)
  | .call i j a b :: P, ω =>
      Function.update (histories f P ω) j
        (f (a (ω i) (histories f P ω i)) (b (ω j) (histories f P ω j)) :: histories f P ω j)

/-- The number of calls between `h` and another party of `U`. -/
def callsWithin (U : Finset ι) (h : ι) : List (Step ι X M A B) → ℕ
  | [] => 0
  | .send .. :: P => callsWithin U h P
  | .call i j _ _ :: P => (if i ≠ j ∧ i ∈ U ∧ j ∈ U ∧ (i = h ∨ j = h) then 1 else 0) + callsWithin U h P

/-- Each call between two parties of `U` is charged to one of them: to the sender if `χ` says `true`, else to the
receiver. The rule `χ` reads the place of the step and its two ends. This counts the calls charged to `h` as a sender
and as a receiver. -/
def charged (U : Finset ι) (χ : ℕ → ι → ι → Bool) (h : ι) : List (Step ι X M A B) → ℕ × ℕ
  | [] => 0
  | .send .. :: P => charged U χ h P
  | .call i j _ _ :: P =>
      (if i ≠ j ∧ i ∈ U ∧ j ∈ U then
        if χ P.length i j then (if i = h then (1, 0) else 0) else (if j = h then (0, 1) else 0)
      else 0) + charged U χ h P

namespace Protocol
variable (π : Protocol ι X K M A B)
/-- The weight of a key and coins. -/
def wt (z : K × ∀ i, X i) : ℝ := π.key z.1 * π.coins.wt z.2
/-- What party `i` sees at the end: the key, its coins and its history. -/
def see (z : K × ∀ i, X i) (i : ι) : K × X i × List M := (z.1, z.2 i, histories π.f (π.steps z.1) z.2 i)
/-- What all parties but `h` see, with the whole key. -/
def others (h : ι) (z : K × ∀ i, X i) : K × ∀ i : {i // i ≠ h}, K × X i × List M := (z.1, fun i => π.see z i)
/-- The hidden variance `Vₕ = E Var(Y | the key and what all but h see)`. -/
def hiddenVar (Y : (K × ∀ i, X i) → ℝ) (h : ι) : ℝ := condVar π.wt (π.others h) Y
/-- The mean of `g` over keys and coins. -/
def mean (g : (K × ∀ i, X i) → ℝ) : ℝ := ∑ z, π.wt z * g z
/-- The variance of `Y` over keys and coins. -/
def var (Y : (K × ∀ i, X i) → ℝ) : ℝ := π.mean fun z => (Y z - π.mean Y) ^ 2
/-- No two parties call the ideal function: the protocol has messages alone. -/
def Plain : Prop := ∀ κ h, callsWithin univ h (π.steps κ) = 0
/-- The expected number of calls between `h` and another party of `U`. -/
def calls (U : Finset ι) (h : ι) : ℝ := ∑ κ, π.key κ * callsWithin U h (π.steps κ)
end Protocol
end

/-- **Any rounds, degree `D`.** In a protocol of messages alone, let `Y` have width `W` and be congruent modulo `q` to
terms that each read what at most `D` parties see, with `2^D W < q`. Then the hidden variances sum to at most
`D Var(Y)`, so in any set `S` of signers one hides at most `D Var(Y) / |S|`. -/
def ClaimProtocol : Prop :=
  ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {X : ι → Type} [∀ i, Fintype (X i)] {K : Type} [Fintype K] {M A B : Type}
    (π : Protocol ι X K M A B) (q W : ℝ) (D : ℕ) (Y : (K × ∀ i, X i) → ℝ),
    π.Plain → Width W Y → CongDeg π.see q D Y → 2 ^ D * W < q →
    ∑ h, π.hiddenVar Y h ≤ D * π.var Y ∧ ∀ S : Finset ι, S.Nonempty → ∃ h ∈ S, π.hiddenVar Y h ≤ D * π.var Y / S.card

/-- The point of `[a, a + W]` nearest to `y`. -/
def clip (a W y : ℝ) : ℝ := max a (min y (a + W))

open Classical in
/-- **A nonce that leaves its interval now and then.** In a protocol of messages alone, let an integer `Y` be congruent to a sum of integer pieces, let
`2 W < q`, and let `ε` be the chance that `Y` lies outside `[a, a + W]`. Then the hidden variances of `Y`, clipped to
that interval, sum to at most its variance plus `4 T ε W²`. -/
def ClaimClipped : Prop :=
  ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {X : ι → Type} [∀ i, Fintype (X i)] {K : Type} [Fintype K] {M A B : Type}
    (π : Protocol ι X K M A B) (q : ℤ) (a W : ℝ) (Y : (K × ∀ i, X i) → ℤ) (y : ∀ i, K × X i × List M → ℤ),
    π.Plain → 0 ≤ W → 2 * W < q → (∀ z, Y z ≡ ∑ i, y i (π.see z i) [ZMOD q]) →
    ∑ h, π.hiddenVar (fun z => clip a W (Y z)) h ≤ π.var (fun z => clip a W (Y z)) +
      4 * Fintype.card ι * π.mean (fun z => if a ≤ Y z ∧ Y z ≤ a + W then 0 else 1) * W ^ 2

/-- **At ML-DSA-65.** With `q = 8380417`, a nonce in the standard's range `(-2^19, 2^19]` is covered up to degree 2,
and a nonce of width at most `1047552`, which is 99.9% of that range, up to degree 3. -/
def ClaimStockWidth : Prop :=
  ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {X : ι → Type} [∀ i, Fintype (X i)] {K : Type} [Fintype K] {M A B : Type}
    (π : Protocol ι X K M A B) (D : ℕ) (Y : (K × ∀ i, X i) → ℝ), π.Plain → CongDeg π.see 8380417 D Y →
    (D ≤ 2 ∧ Width (2 ^ 20 - 1) Y ∨ D ≤ 3 ∧ Width 1047552 Y) →
    ∀ S : Finset ι, S.Nonempty → ∃ h ∈ S, π.hiddenVar Y h ≤ D * π.var Y / S.card

/-! ## Pairwise correlations with no message -/

/-- Party `i` has a seed in `X i`. Each edge `e` joins at most two parties, has fresh coins in `U e`, and gives each of
its ends an output in `R` computed from the seeds of its ends and its coins. The distribution of what a party receives
does not depend on its partner's seed. This is the ideal form of OT, OLE and VOLE correlations whose inputs the two
seeds fix. The types of coins are their supports. -/
structure Pairwise (ι E : Type) [Fintype ι] [DecidableEq ι] [Fintype E] [DecidableEq E]
    (X : ι → Type) [∀ i, Fintype (X i)] (U : E → Type) [∀ e, Fintype (U e)] (R : Type) where
  seeds : Inputs X
  coins : Inputs U
  coins_pos : ∀ e u, 0 < coins.p e u
  ends : E → Finset ι
  two : ∀ e, (ends e).card ≤ 2
  one_edge : ∀ e e' i j, i ∈ ends e → i ∈ ends e' → j ∈ ends e → j ∈ ends e' → i ≠ j → e = e'
  /-- what edge `e` gives party `i` -/
  out : ∀ e, ι → (∀ j, X j) → U e → R
  reads_ends : ∀ e i u j, j ∉ ends e → ∀ x a, out e i (Function.update x j a) u = out e i x u
  silent : ∀ e i, i ∉ ends e → ∀ x x' u u', out e i x u = out e i x' u'
  hides_seed : ∀ e i, i ∈ ends e → ∀ x x', x i = x' i → ∀ φ : R → ℝ,
    ∑ u, coins.p e u * φ (out e i x u) = ∑ u, coins.p e u * φ (out e i x' u)

namespace Pairwise
variable {ι E : Type} [Fintype ι] [DecidableEq ι] [Fintype E] [DecidableEq E] {X : ι → Type} [∀ i, Fintype (X i)]
  {U : E → Type} [∀ e, Fintype (U e)] {R : Type} (C : Pairwise ι E X U R)
/-- The weight of seeds and coins. -/
def wt (z : (∀ i, X i) × ∀ e, U e) : ℝ := C.seeds.wt z.1 * C.coins.wt z.2
/-- What party `i` sees: its seed and the outputs of the edges. -/
def see (z : (∀ i, X i) × ∀ e, U e) (i : ι) : X i × (E → R) := (z.1 i, fun e => C.out e i z.1 (z.2 e))
/-- The hidden variance of party `h`. -/
def hiddenVar (Y : ((∀ i, X i) × ∀ e, U e) → ℝ) (h : ι) : ℝ :=
  condVar C.wt (fun z (i : {i // i ≠ h}) => C.see z i) Y
end Pairwise

/-- **Pairwise correlations.** If an integer `Y` of width `W` is congruent to a sum of pieces, each computed from what
one party sees, and `4 W < q`, the hidden variances sum to at most twice the mean square of `Y` about any centre `c`,
so to at most `2 Var(Y)`. -/
def ClaimPairwise : Prop :=
  ∀ {ι E : Type} [Fintype ι] [DecidableEq ι] [Fintype E] [DecidableEq E] {X : ι → Type} [∀ i, Fintype (X i)]
    {U : E → Type} [∀ e, Fintype (U e)] {R : Type} (C : Pairwise ι E X U R) (q : ℤ) (W c : ℝ)
    (Y : ((∀ i, X i) × ∀ e, U e) → ℤ) (y : ∀ i, X i × (E → R) → ℤ),
    (∀ z, Y z ≡ ∑ i, y i (C.see z i) [ZMOD q]) → Width W (fun z => (Y z : ℝ)) → 4 * W < q →
    ∑ h, C.hiddenVar (fun z => Y z) h ≤ 2 * ∑ z, C.wt z * (Y z - c) ^ 2

/-! ## The price in oblivious transfers -/

/-- What one call of `f` hides. The receiver, who knows `b` and `f a b`, is left with at most `L_A` values of `a`, and the
sender with at most `L_B` values of `b`. A bit OT has `(2, 2)`, an OT of `l`-bit strings `(2^l, 2)`, an OLE over `𝔽_q` has
`(q, q)`, and a VOLE of length `l` has `(q^l, q)`. -/
def Hides {M A B : Type} [Fintype A] [Fintype B] [DecidableEq M] (f : A → B → M) (LA LB : ℕ) : Prop :=
  0 < LA ∧ 0 < LB ∧ (∀ b m, (univ.filter fun a => f a b = m).card ≤ LA) ∧ Fintype.card B ≤ LB

section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {X : ι → Type} [∀ i, Fintype (X i)] {K : Type} [Fintype K]
  {M A B : Type}
/-- A nonce of `n` integer coordinates, each of width `W` and congruent modulo `q` to a sum of pieces. -/
def Protocol.ShortSum (π : Protocol ι X K M A B) {n : ℕ} (q W : ℤ) (Y : (K × ∀ i, X i) → Fin n → ℤ) : Prop :=
  (∃ y : ∀ i, K × X i × List M → Fin n → ℤ, ∀ z k, Y z k ≡ ∑ i, y i (π.see z i) k [ZMOD q]) ∧
    ∀ k, Width W fun z => (Y z k : ℝ)
/-- The entropy of the nonce in the eyes of all but `h`, less the expected bits of the calls charged to `h`. -/
def Protocol.net (π : Protocol ι X K M A B) {n : ℕ} (LA LB : ℕ) (U : Finset ι) (χ : K → ℕ → ι → ι → Bool)
    (Y : (K × ∀ i, X i) → Fin n → ℤ) (h : ι) : ℝ :=
  condEnt π.wt (π.others h) Y - ∑ κ, π.key κ *
    ((charged U (χ κ) h (π.steps κ)).1 * Real.logb 2 LA + (charged U (χ κ) h (π.steps κ)).2 * Real.logb 2 LB)
end

/-- **Hiding a nonce costs calls: widths add.** Let a nonce of `n` coordinates be a short sum of pieces, `2 W < q`. Fix
`m` parties and charge each call among them to one side. The net entropy of `h`, per coordinate, is that of a uniform
value on `2^(net / n)` points, and these numbers of points sum to at most `W + m`. A nonce that looks uniform on its
`W + 1` points to all but `i` leaves almost no room for `j`, so calls must pay for nearly all that `j` hides. Width and
congruence must hold in every run. A value that may leave its box is covered only by `ClaimCallsClipped`, which asks less. -/
def ClaimCallsBox : Prop :=
  ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {X : ι → Type} [∀ i, Fintype (X i)] {K : Type} [Fintype K] {M A B : Type}
    [Fintype A] [Fintype B] [DecidableEq M] (π : Protocol ι X K M A B) (LA LB n : ℕ) (q W : ℤ)
    (Y : (K × ∀ i, X i) → Fin n → ℤ) (U : Finset ι) (χ : K → ℕ → ι → ι → Bool),
    0 < n → Hides π.f LA LB → π.ShortSum q W Y → 2 * W < q →
    ∑ h ∈ U, (2 : ℝ) ^ (π.net LA LB U χ Y h / n) ≤ W + U.card

/-- **The same for variances.** With `σ²` the mean variance of the coordinates, the entropy powers of the net entropies
sum to at most `σ² + m/12`. A nonce that looks Gaussian of variance `σ²` to every coalition has entropy power `σ²` for
each of the `m` parties, and calls must pay for the excess. -/
def ClaimCalls : Prop :=
  ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {X : ι → Type} [∀ i, Fintype (X i)] {K : Type} [Fintype K] {M A B : Type}
    [Fintype A] [Fintype B] [DecidableEq M] (π : Protocol ι X K M A B) (LA LB n : ℕ) (q W : ℤ)
    (Y : (K × ∀ i, X i) → Fin n → ℤ) (U : Finset ι) (χ : K → ℕ → ι → ι → Bool),
    0 < n → Hides π.f LA LB → π.ShortSum q W Y → 2 * W < q →
    ∑ h ∈ U, (2 : ℝ) ^ (2 * π.net LA LB U χ Y h / n) / (2 * Real.pi * Real.exp 1) ≤
      (∑ k, π.var fun z => Y z k) / n + U.card / 12

/-- **At ML-DSA-65.** An ideal uniform draw on the standard's range has 1,280 coordinates of 20 fresh bits. Let it be held
as a sum of pieces modulo `q` and lack at most `Λ` of its 25,600 bits in the eyes of all but `i` and of all but `j`. Then the expected number `N` of bit
OTs between `i` and `j` has `2^(-Λ/1280) + 2^(-(Λ + N)/1280) ≤ 1 + 2^(-20)`. At `Λ ≤ 10` this asks for 9,590 of them in
each attempt, 7.5 for each coordinate. Views end before the commitment opens: `w₁` shows 6,144 bits. -/
def ClaimStockCalls : Prop :=
  ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {X : ι → Type} [∀ i, Fintype (X i)] {K : Type} [Fintype K] {M A B : Type}
    [Fintype A] [Fintype B] [DecidableEq M] (π : Protocol ι X K M A B) (Y : (K × ∀ i, X i) → Fin 1280 → ℤ)
    (i j : ι) (Λ : ℝ), i ≠ j → Hides π.f 2 2 → π.ShortSum 8380417 (2 ^ 20 - 1) Y →
    25600 - Λ ≤ condEnt π.wt (π.others i) Y → 25600 - Λ ≤ condEnt π.wt (π.others j) Y →
    (2 : ℝ) ^ (-Λ / 1280) + 2 ^ (-(Λ + π.calls {i, j} i) / 1280) ≤ 1 + 1 / 2 ^ 20 ∧
      (Λ ≤ 10 → 9590 ≤ π.calls {i, j} i)

/-! ## Ways out -/

/-- **A value that wraps.** If the inputs are uniform on a finite group and `Y` is any function of their sum, every
input hides all of `Var(Y)`. So a uniform residue modulo `q` (a sum of pieces, of width `q`) is jointly secret, and so
are its top bits; but those are no longer a sum of pieces. -/
def ClaimUniformSum : Prop :=
  ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (G : Type) [AddCommGroup G] [Fintype G] (g : G → ℝ) (h : ι),
    (uniformInputs ι G).hiddenVar (fun ω => g (∑ i, ω i)) h = (uniformInputs ι G).var (fun ω => g (∑ i, ω i))

/-- `Δ` times the parity of the bits `b`. -/
def parity {ι : Type} [Fintype ι] (Δ : ℝ) (b : ι → Bool) : ℝ :=
  Δ * ((univ.filter fun i => b i = true).card % 2 : ℕ)

/-- **The width condition is sharp.** For fair bits, `Δ` times their parity has width `Δ`, is congruent modulo `2^D Δ`
to terms of at most `D` bits each, and every bit hides all of its variance `Δ²/4`. So with `2^D W = q` the bound of
`ClaimDegree` fails for more than `D` parties. -/
def ClaimParity : Prop :=
  ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (D : ℕ) (Δ : ℝ), 0 ≤ Δ →
    Width Δ (parity (ι := ι) Δ) ∧ CongDeg id (2 ^ D * Δ) D (parity (ι := ι) Δ) ∧
    ∀ h : ι, (uniformInputs ι Bool).hiddenVar (parity Δ) h = Δ ^ 2 / 4 ∧ (uniformInputs ι Bool).var (parity Δ) = Δ ^ 2 / 4

/-- The sign of `a` against a chosen root `r (a²)` of its square. -/
def rootSign {F : Type} [Field F] [DecidableEq F] (r : F → F) (a : F) : ℤ :=
  if a = 0 then 0 else if a = r (a ^ 2) then 1 else -1

/-- **An opened square.** Let `a` be the sum of uniform pieces in a field of odd order, and let `a²` be opened. The sign
`a / r(a²)` has width 2 and is the sum of the pieces `ωᵢ / r(a²)`, each computed from one piece and the opened value; yet
every party hides all of it. The opened value is no message of a single party, so `ClaimProtocol` does not apply. -/
def ClaimOpenedSquare : Prop :=
  ∀ {ι F : Type} [Fintype ι] [DecidableEq ι] [Field F] [Fintype F] [DecidableEq F] (r : F → F),
    (2 : F) ≠ 0 → (∀ a, r (a ^ 2) ^ 2 = a ^ 2) →
    (∀ ω : ι → F, (rootSign r (∑ i, ω i) : F) = ∑ i, ω i / r ((∑ j, ω j) ^ 2)) ∧
    ∀ h : ι, condVar (uniformInputs ι F).wt (fun ω => ((∑ i, ω i) ^ 2, fun i : {i // i ≠ h} => ω i))
        (fun ω => rootSign r (∑ i, ω i)) = (uniformInputs ι F).var (fun ω => rootSign r (∑ i, ω i)) ∧
      (uniformInputs ι F).var (fun ω => rootSign r (∑ i, ω i)) = 1 - 1 / Fintype.card F

end LowerBounds.Joint
