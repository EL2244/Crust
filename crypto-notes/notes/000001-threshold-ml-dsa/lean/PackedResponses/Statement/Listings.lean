import Common.Tools.GaussReject
/-! # Second listings: the new steps of Theorem 2

The steps in the proof of Theorem 2 of proofs/packed-responses.md that Rime's proof lacks, each alone: the fresh shift (the bound of Lemma 4
(d)), the stakes of Game 9, the index and the coins of Game 10, the late trial and the masses of the two flips. The last claim
is about the paragraph beyond the cap. No game joins these steps. -/
noncomputable section
namespace PackedResponses
open Classical Finset Function Common
open scoped ENNReal
variable {β : Type}

/-- **Lemma 4 (d),** second half. Steer takes one of at most 2^48 choices, whose offsets read the matrix. Under one choice, two
sums that give one string differ by at most 2 γ₂ + 2^10 at each place. That the shift is new is given here by its law.
For a shift y uniform on [-4, 4]^1280, the largest chance that a string comes out, over all opened
sums w and all strings, has a mean under 2^-830 over the matrix. -/
def FreshShift : Prop := ∀ (Choice β : Type) [Fintype Choice] (read : Mat → Choice → Vec 6 Fq → β), Fintype.card Choice ≤ 2 ^ 48 →
  (∀ A k u u', read A k u = read A k u' → size (centred (u - u')) ≤ 523776 + 2 ^ 10) →
  mean (unif Mat) (fun A => ⨆ (w : Vec 6 Fq) (x : β),
    (boxInt 5 (-4) 8).toOuterMeasure {y | ∃ k, read A k (w + A.app (modq y)) = x}) < 1 / 2 ^ 830

/-- **The stakes of Game 9.** The adversary opens listings, each named by any i. A listing draws fresh values v, which it sees,
with a stake of at least 1 whose mean is at most r. After n listings or fewer it exposes any set of them. The product of the
exposed stakes has a mean of at most r^n, so of at most exp(J Q_a G) for r = 1 + G and J listings of each of Q_a attempts. -/
def Stakes : Prop := ∀ (I V : Type) (ν : I → PMF V) (stake : I → V → ℝ≥0∞) (r : ℝ≥0∞), (∀ i v, 1 ≤ stake i v) →
  (∀ i, mean (ν i) (stake i) ≤ r) → 1 ≤ r → ∀ (A : Prog I (fun _ => V) (Finset ℕ)) (n : ℕ), A.Calls (fun _ => true) n →
  mean (lawWith (fun i log => (fun v => (v, log ++ [stake i v])) <$> ν i) A []) (fun x => ∏ k ∈ x.1, x.2.getD k 1) ≤ r ^ n

/-- The index e: each of 1, …, J with the chance r, and 0 otherwise. It has this law if J r ≤ 1. -/
def index (J : ℕ) (r : ℝ≥0∞) : PMF (Fin (J + 1)) :=
  (biased (J * r)).bind fun b => if h : b = true ∧ 0 < J then Fin.succ <$> @unif (Fin J) _ ⟨⟨0, h.2⟩⟩ else pure 0
/-- The h coins of the honest workers, each with the bias p. -/
def coins (h : ℕ) (p : ℝ≥0∞) : PMF (Fin h → Bool) := each h fun _ => biased p
/-- The coins at an exposure on the list number ℓ: all are 1 if e = ℓ, and else they are drawn given that not all are 1. -/
def coinsAt {J : ℕ} (h : ℕ) (p : ℝ≥0∞) (ℓ e : Fin (J + 1)) : PMF (Fin h → Bool) :=
  if e = ℓ then pure fun _ => true else given (coins h p) fun b => ∃ i, b i = false
/-- **Game 10, the coins, and the two flips.** Under the cap J p^h ≤ 1 the index has the stated law. For one attempt, and a past
that is drawn apart from e, which proofs/packed-responses.md argues, the coins are independent with the bias p whichever list the past names.
The masses of e = ℓ and of e ≠ ℓ with the coin i alone at 0
stand as p to 1 - p, and those of e = ℓ and e = 0 as p^h to 1 - J p^h. -/
def Coins : Prop := ∀ (J h : ℕ) (p : ℝ≥0∞), p ≤ 1 → J * p ^ h ≤ 1 →
  (index J (p ^ h) 0 = 1 - J * p ^ h ∧ ∀ ℓ : Fin J, index J (p ^ h) ℓ.succ = p ^ h) ∧
  (∀ (β : Type) (past : PMF (β × Fin J)),
    ((index J (p ^ h)).bind fun e => past.bind fun x => (x, ·) <$> coinsAt h p x.2.succ e) =
      past.bind fun x => (x, ·) <$> coins h p) ∧
  ∀ (ℓ : Fin J) (i : Fin h), let joint := (index J (p ^ h)).bind fun e => (e, ·) <$> coinsAt h p ℓ.succ e
    joint.toOuterMeasure {x | x.1 = ℓ.succ} * (1 - p) = p * joint.toOuterMeasure {x | x.1 ≠ ℓ.succ ∧ x.2 = fun j => j ≠ i} ∧
    joint.toOuterMeasure {x | x.1 = ℓ.succ} * (1 - J * p ^ h) = p ^ h * joint.toOuterMeasure {x | x.1 = 0}

/-- The tuple of a listing: the shift, the byte and the eight values. -/
abbrev Tuple (S V : Type) := S × Fin 256 × (Fin 8 → V)
section
variable {S V : Type} [Fintype S] [Nonempty S] [Fintype V] [Nonempty V] (pick : Tuple S V → Option (Fin 8))
/-- One late trial on the kept value v. It puts v at a uniform index of a uniform tuple. -/
def trial (v : V) : PMF (Fin 8 × Tuple S V) :=
  (fun x : Fin 8 × Tuple S V => (x.1, x.2.1, x.2.2.1, update x.2.2.2 x.1 v)) <$> unif _
/-- Late trials until the pick is the drawn index, as a conditional law. No program joins it to the cap of 2^19 trials. -/
def late (v : V) : PMF (Tuple S V) := Prod.snd <$> given (trial v) fun x => pick x.2 = some x.1
end
/-- **Game 10, the image.** The image is fixed, so the pick is any function of the tuple, but that at the byte 0 it is the first
value that passes the filter. A tuple with a pick may be dropped and drawn again by late trials on the picked value: the law
stays uniform. On a value that passes the filter a trial succeeds with a chance of at least 2^-11, and 2^19 trials fail with a
chance under 2^-369. The number of trials, with none for a tuple that has no pick, has a mean of at most 8. -/
def LateTrial : Prop := (1 - 1 / 2 ^ 11 : ℝ) ^ 2 ^ 19 < 1 / 2 ^ 369 ∧
  ∀ (S V : Type) [Fintype S] [Nonempty S] [Fintype V] [Nonempty V] (pick : Tuple S V → Option (Fin 8)),
  let rate (v : V) := (trial v).toOuterMeasure {x | pick x.2 = some x.1}
  ((unif (Tuple S V)).bind fun t => (pick t).elim (pure t) fun i => late pick (t.2.2 i)) = unif _ ∧
  mean (unif (Tuple S V)) (fun t => (pick t).elim 0 fun i => (rate (t.2.2 i))⁻¹) ≤ 8 ∧
  ∀ filter : V → Prop, (∀ s (c : Fin 8 → V) i, filter (c i) → (∀ j < i, ¬ filter (c j)) → pick (s, 0, c) = some i) →
    ∀ v, filter v → 1 / 2 ^ 11 ≤ rate v

/-- **Beyond the cap.** If a simulator holds a response for each of J listings with a chance of at least r, it holds two or more
with a chance of at least (J r - 1) / (J - 1). At J = 2 this is J r - 1. -/
def BeyondCap : Prop := ∀ (Ω : Type) (μ : PMF Ω) (J : ℕ) (E : Fin J → Set Ω) (r : ℝ), 2 ≤ J →
  (∀ ℓ, r ≤ (μ.toOuterMeasure (E ℓ)).toReal) →
  (J * r - 1) / (J - 1) ≤ (μ.toOuterMeasure {ω | ∃ ℓ ℓ', ℓ ≠ ℓ' ∧ ω ∈ E ℓ ∧ ω ∈ E ℓ'}).toReal
end PackedResponses
