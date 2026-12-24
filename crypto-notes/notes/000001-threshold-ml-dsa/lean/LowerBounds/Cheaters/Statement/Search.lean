import Common.Tools.Mean
/-! # Searching for a clean signer set with no evidence

Some `j` of the `N` parties spoil every session that they join, and a failed session shows nothing else: not who
spoiled it. A *rule* picks the next signer set of size `T` from the sets that failed so far, at random if it likes. It
stops at the first set that holds no spoiler.

* `UniformDraws`: sets drawn uniformly and independently need `C(N, T) / C(N - j, T)` sessions on average.
* `EveryRule`: with the spoilers at uniformly random places, a session rules out at most `C(N - T, j)` of the `C(N, j)`
  places. So every rule needs at least `(R + 1) / 2` sessions on average, for `R = C(N, j) / C(N - T, j)`, the count of uniform
  draws. At `j = N - T` exactly one set is clean, and `R = C(N, T)`.

A clean set always succeeds, sets have exactly `T` members, and the count is of sessions, not of time.

**Way out.** Evidence: a failure that names one spoiler lets a rule that avoids the named parties finish within
`j + 1` sessions (the witnesses show this). -/
noncomputable section
namespace LowerBounds.Cheaters
open Classical Common Finset
open scoped ENNReal

/-- The signer sets: sets of `T` of the `N` parties. -/
abbrev SignerSet (N T : ℕ) := {S : Finset (Fin N) // S.card = T}

/-- A rule reads the sets that failed, newest first, and draws the next set. -/
abbrev Rule (N T : ℕ) := List (Finset (Fin N)) → PMF (SignerSet N T)

/-- Whether the search is still going after `n` more sessions, from the failed sets `h`, when the spoilers are `J`: a
session fails exactly when its set meets `J`. -/
def survives {N T : ℕ} (rule : Rule N T) (J : Finset (Fin N)) : ℕ → List (Finset (Fin N)) → PMF Bool
  | 0, _ => PMF.pure true
  | n + 1, h => (rule h).bind fun S =>
      if Disjoint S.1 J then PMF.pure false else survives rule J n (S.1 :: h)

/-- The mean number of sessions up to and including the first clean one: the sum over `n` of the chance that the
first `n` sessions all fail. -/
def meanSessions {N T : ℕ} (rule : Rule N T) (J : Finset (Fin N)) : ℝ≥0∞ :=
  ∑' n, survives rule J n [] true

/-- There are sets of `T ≤ N` parties, so that uniform draws make sense. -/
theorem signerSet_nonempty {N T : ℕ} (h : T ≤ N) : Nonempty (SignerSet N T) :=
  ⟨⟨univ.filter (fun i : Fin N => (i : ℕ) < T), by rw [Fin.card_filter_val_lt]; exact min_eq_right h⟩⟩

/-- Independent uniform draws. -/
def uniformRule (N T : ℕ) (h : T ≤ N) : Rule N T := fun _ => @PMF.uniformOfFintype _ _ (signerSet_nonempty h)

/-- **Uniform draws.** With `j` spoilers and `T ≤ N - j`, uniform draws need `C(N, T) / C(N - j, T)` sessions on
average. -/
def UniformDraws : Prop :=
  ∀ (N T : ℕ) (hT : T ≤ N) (J : Finset (Fin N)), T + J.card ≤ N →
    meanSessions (uniformRule N T hT) J = (N.choose T : ℝ≥0∞) / ((N - J.card).choose T : ℝ≥0∞)

/-- **Every rule.** With `j ≤ N - T` spoilers at uniformly random places, every rule needs at least `(R + 1) / 2` sessions on
average. At 17 of 25 this is 21, 474 and 540,788 for 3, 5 and 8 spoilers. -/
def EveryRule : Prop :=
  ∀ (N T j : ℕ) (h : T + j ≤ N) (rule : Rule N T),
    ((N.choose j : ℝ≥0∞) / (N - T).choose j + 1) / 2 ≤
      mean (@unif (SignerSet N j) _ (signerSet_nonempty (le_of_add_le_right h))) fun J => meanSessions rule J.1

end LowerBounds.Cheaters
