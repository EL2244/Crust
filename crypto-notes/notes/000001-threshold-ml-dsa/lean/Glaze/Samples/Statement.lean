import Glaze.Lasting.Statement.Columns

/-!
# Commitments by one sample: lines, the column test, claims and digits

A prover commits to a value by one sample. A verifier holds 20 secret digits toward this prover, one for each column, and
rounds the sample to one key under each digit. For an honest prover, key = tag + digit · value, but for a chance under `2^-64.7` for a place and column. This file holds Lemmas X4,
X5, X6 and X7 (a) on commitments by one sample: the keys of a corrupt prover's sample fix one value at most, and a false
claim on values passes for few digits.

What the model takes and leaves.
* Lemmas X4 to X6 are on one corrupt prover and one honest verifier, and a place has one sample.
* Keys have the form of `Place.key` at all digits that still fit. `KeyClaim` is the arithmetic of this form. Its content is
  one own secret and one long tag for all these digits, which proofs/glaze-lasting-samples.md takes from its Lemma X1 (b).
* The *value* is the slope of a long line. It need not be the `w₀` that the sample decodes to (at `f = 1/2` it is
  `w₀ + 1/2`), and a place may have none. No claim says that a sample is well formed.
* Weights are one uniform draw, from an ideal hash or toss. What a claim quantifies outside the chance is fixed before this
  draw, and what it quantifies inside may be chosen after it. Each bound is for one draw and one verifier, so hashed
  weights take the count of hash calls as a factor. A hash of sums is read as the list of sums on which it was made, which
  takes the stops of section 4 of that file at collisions and at a hash that no query made.
* That file takes `|f| ≤ 1/2` and `D ≤ 32`. The claims hold for each real `f` and each `D`.
* In Lemma X7 (a) corruption is static, digits are uniform and independent, and all else reads them through verdicts
  alone. Tests run one after another, a failure marks at once, and a failed test in a set-up counts as a mark. All coins
  are fixed, and coins that are independent of the digits make a mixture. Messages of one pair that are tested in one act
  count as one message, so a party may reveal no more than that some test of the act failed.
* The abort is an online guess of 100 of the 220 bits. The factor that Theorem X15 of that file puts on it is outside.
* `PassedClaim` gives the premises on the sets `G` in a play. No claim joins weights, digits and messages in one game (one
  witness does so for the column test and one draw of the weights), and none says that a reduction can decide the abort.
* Lemma X7 (b), on lost marks, is in `Statement.Lost`. Not in Lean: Lemmas X1 to X3 (long keys, the chance of a false mark, hiding), the
  field of degree 4, all later lemmas, quantum queries and adaptive corruption.
-/

noncomputable section

namespace Glaze.Samples

open Finset Polynomial
open Glaze.Lasting (chance)
open scoped Classical

/-- The prime of 44 bits. -/
abbrev P : ℕ := 240 * 2 ^ 13 * 8380417 + 1
/-- The prime of 132 bits. -/
abbrev Q : ℕ := 2 ^ 132 - 10239

/-- One of the 2,048 digits. -/
abbrev Digit : Type := Fin 2048
/-- The digit as an integer of `[-1024, 1024)`. -/
def dig (δ : Digit) : ℤ := (δ : ℕ) - 1024
/-- One of the 20 columns. -/
abbrev Column : Type := Fin 20

/-! ## Keys and lines -/

/-- What the sample `cm` and the own secret `os` fix at a place: `cm - [os] ≡ ce w₀ + x` and `f = x / ce`. -/
structure Place (p : ℕ) where
  w₀ : ZMod p
  f : ℝ

namespace Place

variable {p : ℕ} (a : Place p)

/-- The key at the digit `δ`, for the number `θ` that the long tag and the counter fix. -/
def key (θ : ℝ) (δ : Digit) : ZMod p := dig δ * a.w₀ + (⌊dig δ * a.f + θ⌋ : ℤ)

/-- `L` is a line of slope `σ` for `θ`: the key less `σ` times the digit is constant on it. -/
def Line (θ : ℝ) (σ : ZMod p) (L : Finset Digit) : Prop := ∃ k, ∀ δ ∈ L, a.key θ δ - σ * dig δ = k

/-- `w` is a value of the place: for some `θ` a line of slope `w` holds over 64 digits. -/
def Value (w : ZMod p) : Prop := ∃ θ L, a.Line θ w L ∧ 64 < L.card

/-- The place has the value `w`, and each set `G c` is a line of this slope for the number `θ c` of its column. -/
def Straight (θ : Column → ℝ) (G : Column → Finset Digit) (w : ZMod p) : Prop := a.Value w ∧ ∀ c, a.Line (θ c) w (G c)

end Place

/-- **The key.** The verifier reduces `δ cm - [lk] + sh` modulo `Q₂ = p ce` and takes the quotient by `ce`. If the long key is
`δ os - lt` at this place, the key has the form above with `θ = (lt + sh) / ce`. -/
def KeyClaim : Prop :=
  ∀ (p : ℕ) (ce cm os w₀ x lk lt sh : ℤ) (δ : Digit), 0 < ce →
    cm - os ≡ ce * w₀ + x [ZMOD p * ce] → lk ≡ dig δ * os - lt [ZMOD p * ce] →
    (((dig δ * cm - lk + sh) % (p * ce) / ce : ℤ) : ZMod p) = Place.key ⟨w₀, x / ce⟩ ((lt + sh) / ce) δ

/-- **Lemma X4 (the heavy slope).** If lines of two slopes hold `s` and `s'` digits, then `(s - 1)(s' - 1) < 4094`. So a place
has one value at most. -/
def SlopeClaim : Prop :=
  ∀ p : ℕ, p.Prime → 2 ^ 22 < p → ∀ a : Place p,
    (∀ θ θ' σ σ' L L', σ ≠ σ' → a.Line θ σ L → a.Line θ' σ' L' → ((L.card : ℤ) - 1) * (L'.card - 1) < 4094) ∧
    ∀ w w', a.Value w → a.Value w' → w = w'

/-! ## The column test -/

/-- **Lemma X5 (the column test).** The test has `V` places for values, `n` lanes and `n` places for masks. Places, numbers
`θ` and the digits `Δ` of the verifier are fixed before the weights `χ`. Then the prover picks `u` and its sums `y`. The sets `G`
hold the digits of the verifier, and at each of their digits the sum of keys under the same weights, less the digit
times `u`, is `y`. Except with
chance `2^19.4 p^-n`: if `G` holds over `2^120` vectors, all places are straight and `u` is true on their values. -/
def ColumnClaim : Prop :=
  ∀ (p V n : ℕ) [Fact p.Prime], 2 ^ 22 < p →
    ∀ (a : Fin V ⊕ Fin n → Place p) (θ : Fin V ⊕ Fin n → Column → ℝ) (Δ : Column → Digit),
    chance (fun χ : Fin n → Fin V → ZMod p =>
      ∃ (u : Fin n → ZMod p) (y : Column → Fin n → ZMod p) (G : Column → Finset Digit),
        (∀ c, Δ c ∈ G c) ∧
        (∀ c, ∀ δ ∈ G c, ∀ l, ∑ v, χ l v * (a (.inl v)).key (θ (.inl v) c) δ + (a (.inr l)).key (θ (.inr l) c) δ
          - dig δ * u l = y c l) ∧
        2 ^ 120 < ∏ c, (G c).card ∧
        ¬ ∃ w : Fin V ⊕ Fin n → ZMod p,
          (∀ i, (a i).Straight (θ i) G (w i)) ∧ ∀ l, u l = ∑ v, χ l v * w (.inl v) + w (.inr l)) ≤
      2 ^ (19.4 : ℝ) / p ^ n

/-! ## Claims on values -/

/-- Digits, keys and tags join modulo `Q` with the factors `2^(11 c)`. -/
def joinQ (x : Column → ZMod Q) : ZMod Q := ∑ c, 2 ^ (11 * c.val) * x c

/-- **Lemma X6 (a).** Let all places be straight on `G`, and let the claim `∑ γ w = ρ` be false on the values. For each sum
`y` of the prover, the verifier's sum is `y` at `2^88 + 1` vectors of `G` at most. -/
def LinearClaim : Prop :=
  ∀ (V : ℕ) (a : Fin V → Place Q) (θ : Fin V → Column → ℝ) (G : Column → Finset Digit) (w γ : Fin V → ZMod Q)
    (ρ y : ZMod Q), (∀ v, (a v).Straight (θ v) G (w v)) → ∑ v, γ v * w v ≠ ρ →
    ((Fintype.piFinset G).filter fun Δ =>
      ∑ v, γ v * joinQ (fun c => (a v).key (θ v c) (Δ c)) - joinQ (fun c => dig (Δ c)) * ρ = y).card ≤ 2 ^ 88 + 1

/-- The field `F_P[X] / (X^5 - 2)`. -/
abbrev K : Type := AdjoinRoot (X ^ 5 - C 2 : (ZMod P)[X])
/-- The class of `X`. -/
def root : K := AdjoinRoot.root _
/-- The element with five given coordinates. -/
def pack (x : Fin 5 → ZMod P) : K := ∑ i, x i • root ^ i.val
/-- Digits, keys and tags join in `K` with the factors `2^(11 (c mod 4)) X^⌊c/4⌋`. -/
def joinK (x : Column → ZMod P) : K := ∑ c, (2 ^ (11 * (c.val % 4)) * x c) • root ^ (c.val / 4)

/-- The check of polynomial claims `f` at degree `D`, on the weights `χ`, the joined digit `d`, the joined keys `k` of the values and
`k'` of the masks, five for each power of `d`: the verifier's side of its equation. -/
def side {V n : ℕ} (D : ℕ) (f : Fin n → MvPolynomial (Fin V) (ZMod P)) (χ : Fin n → K) (d : K) (k : Fin V → K)
    (k' : Fin (D - 1) → Fin 5 → K) : K :=
  ∑ l, χ l * ∑ e ∈ range (D + 1), MvPolynomial.aeval k (MvPolynomial.homogeneousComponent e (f l)) * d ^ (D - e) +
    ∑ s, (∑ i, root ^ i.val * k' s i) * d ^ s.val

/-- **Lemma X6 (b).** `K` is a field, and five uniform coordinates give a uniform element. The places `a` of the values and
the polynomials `f` of degree at most `D` are fixed before the weights. Counters, masks, the sets `G` and the coefficients
`U₀, …, U_(D-1)` may follow them. Except with chance `P^-5`: if all places are straight on `G` and some `f l` is false on the
values, the check passes at `32 D` vectors of `G` at most. -/
def PolynomialClaim : Prop :=
  IsField K ∧ Function.Bijective pack ∧
  ∀ (V n D : ℕ) (a : Fin V → Place P) (f : Fin n → MvPolynomial (Fin V) (ZMod P)), (∀ l, (f l).totalDegree ≤ D) →
    chance (fun χ : Fin n → Fin 5 → ZMod P =>
      ∃ (θ : Fin V → Column → ℝ) (a' : Fin (D - 1) → Fin 5 → Place P) (θ' : Fin (D - 1) → Fin 5 → Column → ℝ)
        (G : Column → Finset Digit) (U : Fin D → K) (w : Fin V → ZMod P),
        (∀ v, (a v).Straight (θ v) G (w v)) ∧ (∀ s i, ∃ μ, (a' s i).Straight (θ' s i) G μ) ∧
        (∃ l, MvPolynomial.eval w (f l) ≠ 0) ∧
        32 * D < ((Fintype.piFinset G).filter fun Δ =>
          side D f (fun l => pack (χ l)) (joinK fun c => dig (Δ c)) (fun v => joinK fun c => (a v).key (θ v c) (Δ c))
            (fun s i => joinK fun c => (a' s i).key (θ' s i c) (Δ c)) =
          ∑ e, U e * (joinK fun c => dig (Δ c)) ^ e.val).card) ≤ 1 / P ^ 5

/-! ## The abort on digits -/

/-- A message names a pair. It passes if each digit lies in the set of its column and the vector of digits lies in the set
of each claim. All sets are free. -/
structure Message (Pair : Type) where
  pair : Pair
  column : Column → Finset Digit
  claims : List (Finset (Column → Digit))

/-- The verdicts so far (newest first), the marked pairs, the sets `G` of each pair, and whether the game has aborted. -/
structure State (Pair : Type) where
  verdicts : List Bool
  marked : Set Pair
  G : Pair → Column → Finset Digit
  abort : Prop

/-- No verdict, no mark, all digits fit, and no abort. -/
def start {Pair : Type} : State Pair := ⟨[], ∅, fun _ _ => univ, False⟩

/-- One message, picked by the strategy `plan` from the verdicts so far, against the digits `Δ`. A marked pair is refused with no
test, and a failure marks the pair. A pass narrows `G`, and it aborts if `G` then holds `2^120` vectors at most, or if some
claim of the message passes at `2^120` vectors of `G` at most. The file proofs/glaze-lasting-samples.md asks the latter only of claims on straight places. -/
def step {Pair : Type} (plan : List Bool → Message Pair) (Δ : Pair → Column → Digit) (s : State Pair) : State Pair :=
  let m := plan s.verdicts
  if m.pair ∈ s.marked then ⟨false :: s.verdicts, s.marked, s.G, s.abort⟩
  else if (∀ c, Δ m.pair c ∈ m.column c) ∧ ∀ C ∈ m.claims, Δ m.pair ∈ C then
    let G := fun c => s.G m.pair c ∩ m.column c
    ⟨true :: s.verdicts, s.marked, Function.update s.G m.pair G,
      s.abort ∨ ∏ c, (G c).card ≤ 2 ^ 120 ∨ ∃ C ∈ m.claims, (Fintype.piFinset G ∩ C).card ≤ 2 ^ 120⟩
  else ⟨false :: s.verdicts, insert m.pair s.marked, s.G, s.abort⟩

/-- **Lemma X7 (a).** The game ever aborts with chance at most `2^-100` times the number of pairs of a verifier and a prover.
The file proofs/glaze-lasting-samples.md takes `Rs m` verifiers, for `m = N - T + 1` honest parties in each of `Rs` started set-ups, and `T - 1` provers. -/
def AbortClaim : Prop :=
  ∀ (verifiers provers : ℕ) (plan : List Bool → Message (Fin verifiers × Fin provers)),
    chance (fun Δ : Fin verifiers × Fin provers → Column → Digit => ∃ t, ((step plan Δ)^[t] start).abort) ≤
      verifiers * provers / 2 ^ 100

/-- **After a pass.** In a play the digits lie in `G`, the sets `G` only shrink, and an abort stays. After a pass with no abort,
`G` lies in the sets of the message and holds over `2^120` vectors, and each claim of the message passes at over `2^120` of
them. A straight place stays straight as `G` shrinks. These are the premises on `G` of `ColumnClaim`, if the sets of the
message hold only digits that meet its sums. If the set of a claim is the set at which its check passes, then by the counts
of Lemma X6 the claim is not false on straight places: always for a linear claim, and off the event of chance `P^-5` for
polynomial claims with `D ≤ 32` that are fixed before the weights, along with the samples that they read. -/
def PassedClaim : Prop :=
  (∀ (Pair : Type) (plan : List Bool → Message Pair) (Δ : Pair → Column → Digit) (t : ℕ),
    let s := (step plan Δ)^[t] start
    let m := plan s.verdicts
    let s' := step plan Δ s
    (∀ q c, Δ q c ∈ s'.G q c ∧ s'.G q c ⊆ s.G q c) ∧ (s.abort → s'.abort) ∧
    (s'.verdicts.head? = some true → ¬ s'.abort → (∀ c, s'.G m.pair c ⊆ m.column c) ∧ 2 ^ 120 < ∏ c, (s'.G m.pair c).card ∧
      ∀ C ∈ m.claims, 2 ^ 120 < (Fintype.piFinset (s'.G m.pair) ∩ C).card)) ∧
  ∀ (p : ℕ) (a : Place p) (θ : Column → ℝ) (G G' : Column → Finset Digit) (w : ZMod p),
    (∀ c, G' c ⊆ G c) → a.Straight θ G w → a.Straight θ G' w

/-- **The figures.** Both moduli are primes over `2^22`. For each draw of the weights, the column test errs with at most
`2^-200.1` on five lanes at `P` and `2^-244` on two at `Q`, and the check of polynomials with at most `2^-219.5`. The counts of Lemma X6 lie under the
bound of the abort. After at most `2^10` set-ups the abort has chance under `2^-82.8` at 17 of 25, and at most `2^-82` for
`N ≤ 32`. -/
def Figures : Prop :=
  (P.Prime ∧ 2 ^ 22 < P) ∧ (Q.Prime ∧ 2 ^ 22 < Q) ∧
  (2 : ℝ) ^ (19.4 : ℝ) / P ^ 5 ≤ 2 ^ (-200.1 : ℝ) ∧ (2 : ℝ) ^ (19.4 : ℝ) / Q ^ 2 ≤ 2 ^ (-244 : ℝ) ∧
  (1 : ℝ) / P ^ 5 ≤ 2 ^ (-219.5 : ℝ) ∧ 2 ^ 88 + 1 ≤ 2 ^ 120 ∧ 32 * 32 ≤ 2 ^ 120 ∧
  (∀ Rs ≤ 2 ^ 10, ((Rs * 9 : ℕ) * (16 : ℕ) / 2 ^ 100 : ℝ) < 2 ^ (-82.8 : ℝ)) ∧
  ∀ N T Rs : ℕ, 1 ≤ T → T ≤ N → N ≤ 32 → Rs ≤ 2 ^ 10 →
    ((Rs * (N - T + 1) : ℕ) * (T - 1 : ℕ) / 2 ^ 100 : ℝ) ≤ 2 ^ (-82 : ℝ)

end Glaze.Samples

end
