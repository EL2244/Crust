import LowerBounds.Common.Entropy

/-!
# The size of a private linear store

There are `N` parties and a threshold `T`, and `m = N - T + 1`. A *slot* has one secret for each party. A dealer gives
each party a list of residues in a field, from which each set of `T` parties forms additive shares of a target with no
message. The claims bound the number of residues from below and meet the bound.

What the model takes and leaves.
* Sums and privacy are exact, on every list of secrets and against unbounded parties. Nothing here bounds a store with an
  error, however small.
* Secrets have finitely many values. The lower bounds take any joint distribution in which each list of secrets has
  positive chance, so independent secrets are a case. For squares the secrets range over the whole field.
* All residues lie with the parties, and a form does not read the party's secret. Public residues, residues at a
  coordinator and shares `x i · ρ` lie outside. The count of residues leaves out the party's own secret.
* Privacy reads the residues of a coalition, and not the honest shares that open. The last two parts of `AtLeast` speak of
  these shares. That a slot is spent once is not in the model.
* Finished coins take `2 ≤ T`. At `T = 1` a party computes its target alone, and the bound is false.
* The least stores are shown to exist. The size of their public forms and the work of the dealer are not counted.
* Not in Lean: the chance that random vectors serve, a store that meets the bound for uniform shares, what opened shares
  leak, the price of pads, privacy beside `T` parties, targets of a degree between 2 and `T`, residues that are expanded
  from seeds, and sizes in bytes.
-/

noncomputable section

namespace LowerBounds.CoinStores

open Finset LowerBounds.Entropy
open scoped Classical

/-- `A` and `B` are independent given `G`, under the weights `w`. -/
def IndepGiven {Ω α β γ : Type} [Fintype Ω] (w : Ω → ℝ) (A : Ω → α) (B : Ω → β) (G : Ω → γ) : Prop :=
  ∀ a b g, mass w (fun ω => (A ω, B ω, G ω)) (a, b, g) * mass w G g =
    mass w (fun ω => (A ω, G ω)) (a, g) * mass w (fun ω => (B ω, G ω)) (b, g)

/-- A linear store for `q` slots. Party `i` has a secret in `Y i` for each slot and holds `d i` residues of the vector
`U r + ψ x`, for a public matrix `U`, masks `r` and any function `ψ` of all secrets `x`. For each slot and each set `S` of
`T` parties, each member forms a public linear form in its residues plus a function of its own secrets, and these
shares sum to the target of `S` on the secrets of the slot. -/
structure LinearStore (F : Type) [Field F] {N : ℕ} (Y : Fin N → Type) (T q : ℕ)
    (target : Finset (Fin N) → (∀ i, Y i) → F) where
  /-- the number of residues of each party -/
  d : Fin N → ℕ
  /-- the number of masks -/
  masks : ℕ
  U : Matrix (Σ i, Fin (d i)) (Fin masks) F
  ψ : (∀ i, Fin q → Y i) → (Σ i, Fin (d i)) → F
  /-- the linear form of a party, for a slot and a set -/
  form : Fin q → Finset (Fin N) → ∀ i, Fin (d i) → F
  /-- the function of its own secrets that a party adds -/
  own : Fin q → Finset (Fin N) → ∀ i, (Fin q → Y i) → F
  sums : ∀ l S, S.card = T → ∀ x r,
    ∑ i ∈ S, (∑ c, form l S i c * (U.mulVec r + ψ x) ⟨i, c⟩ + own l S i (x i)) = target S fun i => x i l

namespace LinearStore

variable {F : Type} [Field F] [Fintype F] {N : ℕ} {Y : Fin N → Type} [∀ i, Fintype (Y i)] {T q : ℕ}
  {target : Finset (Fin N) → (∀ i, Y i) → F} (s : LinearStore F Y T q target)

/-- A dealing: all secrets, and the masks. -/
abbrev Dealing : Type := (∀ i, Fin q → Y i) × (Fin s.masks → F)

/-- The chance of a dealing: secrets from `ν`, and uniform masks apart from them. -/
def weight (ν : (∀ i, Fin q → Y i) → ℝ) (ω : s.Dealing) : ℝ := ν ω.1 / Fintype.card (Fin s.masks → F)

/-- The residues of party `i`. -/
def residues (ω : s.Dealing) (i : Fin N) (c : Fin (s.d i)) : F := (s.U.mulVec ω.2 + s.ψ ω.1) ⟨i, c⟩

/-- The share of party `i` for slot `l` and set `S`. -/
def share (ω : s.Dealing) (l : Fin q) (S : Finset (Fin N)) (i : Fin N) : F :=
  ∑ c, s.form l S i c * s.residues ω i c + s.own l S i (ω.1 i)

/-- The store is *private*: for each coalition `C` of `T - 1` parties, the secrets outside `C` are independent of the
residues of `C`, given the secrets of `C`. All slots are read together. -/
def Private (ν : (∀ i, Fin q → Y i) → ℝ) : Prop :=
  ∀ C : Finset (Fin N), C.card = T - 1 →
    IndepGiven (s.weight ν) (fun ω (i : {i // i ∉ C}) => ω.1 i) (fun ω (i : C) => s.residues ω i) fun ω (i : C) => ω.1 i

/-- In some sets `S l` of `T` parties that hold `H`, the shares of `H` are uniform given their sum in each slot, all secrets
and the residues of all parties outside `H`. Such shares can open with no pads. The condition is sufficient for this, and
for `q ≥ 1` it needs `|H| ≤ T`. -/
def SharesUniform (ν : (∀ i, Fin q → Y i) → ℝ) (H : Finset (Fin N)) : Prop :=
  ∃ S : Fin q → Finset (Fin N), (∀ l, (S l).card = T ∧ H ⊆ S l) ∧
    ∀ (z z' : Fin q → H → F), (∀ l, ∑ i, z l i = ∑ i, z' l i) → ∀ known,
      let view := fun ω : s.Dealing =>
        (fun l (i : H) => s.share ω l (S l) i, ω.1, fun i : {i // i ∉ H} => s.residues ω i)
      mass (s.weight ν) view (z, known) = mass (s.weight ν) view (z', known)

end LinearStore

/-- The count `d* = (C(N, g) - C(T - 1, g)) / m`. -/
def least (N T g : ℕ) : ℚ := ((N.choose g : ℚ) - (T - 1).choose g) / (N - T + 1)

/-- **The lower bound.** In a private linear store for `q` slots, each `m` parties hold at least `q d*` residues in the
mean. If they hold just this many, then the secrets and the residues of the others fix their residues, and so their
shares. If their shares are uniform in the sense of `SharesUniform`, they hold `q (m - 1)` residues more in all. -/
def AtLeast (F : Type) [Field F] [Fintype F] {N : ℕ} (Y : Fin N → Type) [∀ i, Fintype (Y i)] (T g : ℕ)
    (target : Finset (Fin N) → (∀ i, Y i) → F) : Prop :=
  ∀ (q : ℕ) (s : LinearStore F Y T q target) (ν : (∀ i, Fin q → Y i) → ℝ), IsProb ν → (∀ x, 0 < ν x) → s.Private ν →
    ∀ H : Finset (Fin N), H.card = N - T + 1 →
      q * least N T g ≤ (∑ i ∈ H, s.d i : ℚ) / (N - T + 1) ∧
      (q * least N T g = (∑ i ∈ H, s.d i : ℚ) / (N - T + 1) → ∀ ω ω' : s.Dealing, ω.1 = ω'.1 →
        (∀ i ∉ H, s.residues ω i = s.residues ω' i) → ∀ i ∈ H, s.residues ω i = s.residues ω' i) ∧
      (s.SharesUniform ν H → q * (least N T g + (N - T) / (N - T + 1)) ≤ (∑ i ∈ H, s.d i : ℚ) / (N - T + 1))

/-- **The store.** For each number `q` of slots there is a linear store with `⌈q d*⌉` residues at each party that is
private under each distribution of the secrets. -/
def Met (F : Type) [Field F] [Fintype F] {N : ℕ} (Y : Fin N → Type) [∀ i, Fintype (Y i)] (T g : ℕ)
    (target : Finset (Fin N) → (∀ i, Y i) → F) : Prop :=
  ∀ q : ℕ, ∃ s : LinearStore F Y T q target, (∀ i, s.d i = ⌈q * least N T g⌉₊) ∧ ∀ ν, IsProb ν → s.Private ν

/-- The target of *squares*: the square of the sum of the secrets of `S`. -/
def square {F : Type} [Field F] {N : ℕ} (S : Finset (Fin N)) (x : Fin N → F) : F := (∑ i ∈ S, x i) ^ 2

/-- The mixed difference of `f` over the parties of `S`, between the lists of secrets `a` and `b`. -/
def mixed {F : Type} [Field F] {N : ℕ} {Y : Fin N → Type} (S : Finset (Fin N)) (a b : ∀ i, Y i)
    (f : (∀ i, Y i) → F) : F :=
  ∑ A ∈ S.powerset, (-1) ^ A.card * f fun i => if i ∈ A then a i else b i

/-- The target of each set of `T` reads only the secrets of this set. -/
def Reads {F : Type} {N : ℕ} {Y : Fin N → Type} (T : ℕ) (target : Finset (Fin N) → (∀ i, Y i) → F) : Prop :=
  ∀ S, S.card = T → ∀ x x', (∀ i ∈ S, x i = x' i) → target S x = target S x'

/-- The target of each set of `T` has a nonzero mixed difference over all its members. -/
def Mixes {F : Type} [Field F] {N : ℕ} {Y : Fin N → Type} (T : ℕ) (target : Finset (Fin N) → (∀ i, Y i) → F) : Prop :=
  ∀ S, S.card = T → ∃ a b, mixed S a b (target S) ≠ 0

/-- **Theorem 4 of proofs/lower-bounds/coin-stores.md for squares, the bound,** with `g = 2`. -/
def SquaresAtLeast : Prop :=
  ∀ (P N T : ℕ) [Fact P.Prime], 2 ≤ T → T + 2 ≤ N → N < P → AtLeast (ZMod P) (fun _ : Fin N => ZMod P) T 2 square

/-- **Theorem 4 of proofs/lower-bounds/coin-stores.md for finished coins, the bound,** with `g = T`. -/
def CoinsAtLeast : Prop :=
  ∀ (P N T : ℕ) [Fact P.Prime] (Y : Fin N → Type) [∀ i, Fintype (Y i)] (target : Finset (Fin N) → (∀ i, Y i) → ZMod P),
    2 ≤ T → T ≤ N → Reads T target → Mixes T target → AtLeast (ZMod P) Y T T target

/-- **Theorem 4 of proofs/lower-bounds/coin-stores.md, the stores.** They exist if `P > C(N, m)`, for each number of slots. The premise `P > m d* C(N, m)` implies
this, since `m d* ≥ 1` (`Counts`). The store for finished coins serves any target. -/
def StoresExist : Prop :=
  ∀ (P N T : ℕ) [Fact P.Prime], 2 ≤ T → T ≤ N → N.choose (N - T + 1) < P →
    Met (ZMod P) (fun _ : Fin N => ZMod P) T 2 square ∧
    ∀ (Y : Fin N → Type) [∀ i, Fintype (Y i)] (target : Finset (Fin N) → (∀ i, Y i) → ZMod P), Met (ZMod P) Y T T target

/-- **Coins from sums of bits are finished coins.** Let each party hold `n` bits, and let the coin be a function `E` of
their sums modulo 2 over the set. A flip of bit `k` at each member gives the mixed difference `2^(T-1)` times a step of
`E`. So for odd `P` a coin that is not constant has the two properties of a finished coin. -/
def BitsAreCoins : Prop :=
  ∀ (P N T n : ℕ) [Fact P.Prime] (E : (Fin n → ZMod 2) → ZMod P), 1 ≤ T →
    let target := fun (S : Finset (Fin N)) (x : Fin N → Fin n → ZMod 2) => E (∑ i ∈ S, x i)
    (∀ (S : Finset (Fin N)) (b : Fin N → Fin n → ZMod 2) (k : Fin n), S.card = T →
      mixed S (fun i => b i + Pi.single k 1) b (target S) =
        2 ^ (T - 1) * (E (∑ i ∈ S, b i) - E (∑ i ∈ S, b i + Pi.single k 1))) ∧
    (P ≠ 2 → (∃ u v, E u ≠ E v) → Reads T target ∧ Mixes T target)

/-- **The counts.** We have `m d* ≥ 1`, and for squares `d* = (N + T - 2)/2`. At 17 of 25 the counts are 20 and 120,175. The
bound for uniform shares is `20 + 8/9` for squares, so 21 for one slot. The number `P = 240 · 2^13 · 8380417 + 1` is prime
and over `m d* C(N, m)` for both targets. -/
def Counts : Prop :=
  (∀ N T g : ℕ, 1 ≤ g → g ≤ T → T ≤ N → 1 ≤ (N - T + 1) * least N T g) ∧
  (∀ N T : ℕ, 1 ≤ T → T ≤ N → least N T 2 = (N + T - 2) / 2) ∧
  least 25 17 2 = 20 ∧ least 25 17 17 = 120175 ∧ ⌈least 25 17 2 + 8 / 9⌉₊ = 21 ∧
  (240 * 2 ^ 13 * 8380417 + 1 : ℕ).Prime ∧
  9 * least 25 17 2 * Nat.choose 25 9 < 240 * 2 ^ 13 * 8380417 + 1 ∧
  9 * least 25 17 17 * Nat.choose 25 9 < 240 * 2 ^ 13 * 8380417 + 1

end LowerBounds.CoinStores

end
