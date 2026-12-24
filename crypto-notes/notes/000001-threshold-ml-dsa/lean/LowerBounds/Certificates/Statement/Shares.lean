import Common.Dist
/-! # What signed Shamir shares prove

Parties hold Shamir shares of a vector and open it. Each signs the share that it sends, so a judge can read who sent
what. Signatures are ideal here: the judge reads the list of sent shares, and nobody can change an honest party's entry.
The judge has nothing else, and in particular it does not know the shared value: with the value known it has one more
true point, and `N = 3f` serves. All `N` parties answer in one session, the degree is `f`, and all honest shares lie on one
polynomial, which asks that each signature covers its sender's view. For packed shares of a higher degree `d` the two arguments below give `d + 2f + 1` as the
threshold, which no claim states: `d + f + 1` shares on one polynomial hold `d + 1` honest ones, and for `N ≤ d + 2f` a shift by a polynomial that vanishes on
`d`
parties lets either of two sets of at most `f` be the liars.

* `SharesConvict`: `2f + 1` shares on one polynomial and one share off it name a liar, and such a certificate exists for each
  liar as long as `2f + 1` parties are honest.
* `SharesNameNoOne`: with `N ≤ 3f`, any `N - 2f` parties have a lie after which the shares are no sharing of the true value,
  and a judge names someone at most twice as often as it frames.
* `ExactThreshold`: so signed shares suffice exactly from `N = 3f + 1` on. -/
noncomputable section
namespace LowerBounds.Certificates
open Classical Common Finset Function

/-- The chance of an event. -/
def chance {α : Type} (p : PMF α) (E : α → Prop) : ℝ := (p.toOuterMeasure {a | E a}).toReal

/-- A polynomial of degree at most `d` with coefficients in `V`. For a vector in `ℤ_q^L` it holds one ordinary polynomial for
each coordinate. -/
abbrev Curve (V : Type) (d : ℕ) := Fin (d + 1) → V

variable {F V ι : Type} [Field F] [AddCommGroup V] [Module F V] {d : ℕ}

/-- The value of the polynomial at `a`. Party `i` holds the value at its point `x i`. -/
def Curve.val (p : Curve V d) (a : F) : V := ∑ k : Fin (d + 1), a ^ (k : ℕ) • p k

/-- The parties outside `C` sent their true shares of `p`. -/
def TrueOutside (x : ι → F) (p : Curve V d) (C : Finset ι) (y : ι → V) : Prop := ∀ i ∉ C, y i = p.val (x i)

/-- A certificate against `j`: the shares of `2f + 1` parties lie on one polynomial of degree at most `f`, and the share of
`j` lies off it. -/
def Convicts (x : ι → F) (f : ℕ) (y : ι → V) (j : ι) : Prop :=
  ∃ (S : Finset ι) (g : Curve V f), 2 * f + 1 ≤ S.card ∧ (∀ i ∈ S, y i = g.val (x i)) ∧ y j ≠ g.val (x j)

/-- **Signed shares convict.** Let at most `f` parties be corrupt. A certificate names only a party whose share is false,
whatever `N` is. If `2f + 1` parties are honest, as they are for `N ≥ 3f + 1`, each false share has a certificate. -/
def SharesConvict : Prop :=
  ∀ (F V ι : Type) [Field F] [AddCommGroup V] [Module F V] [Fintype ι] (x : ι → F), Injective x →
    ∀ (f : ℕ) (p : Curve V f) (C : Finset ι) (y : ι → V), C.card ≤ f → TrueOutside x p C y →
      (∀ j, Convicts x f y j → y j ≠ p.val (x j)) ∧
      (2 * f + 1 + C.card ≤ Fintype.card ι → ∀ j, y j ≠ p.val (x j) → Convicts x f y j)

/-- The verdict of a judge that may use coins, on a uniform sharing of degree `f`, when each party `i` adds `shift i` to its
share. It is one party, or nobody (`none`). -/
def verdict [Fintype V] (x : ι → F) (f : ℕ) (judge : (ι → V) → PMF (Option ι)) (shift : ι → V) : PMF (Option ι) := do
  let p ← unif (Curve V f)
  judge fun i => p.val (x i) + shift i

/-- **Below `3f + 1` signed shares name no one.** Let the points be nonzero, `N ≥ f + 1`, and let `A` be a nonempty set of at
most `f` and at least `N - 2f` parties. There is a shift that changes the share of each party in `A`, and of no other, so
that the sent shares are no sharing of the true value. If a judge names a party outside
`C` with chance at most `ε` whenever a set `C` of at most `f` parties shifts its shares, then after this lie it names anyone
at all with chance at most `2ε`. -/
def SharesNameNoOne : Prop :=
  ∀ (F V ι : Type) [Field F] [AddCommGroup V] [Module F V] [Fintype V] [Nontrivial V] [Fintype ι] (x : ι → F),
    Injective x → (∀ i, x i ≠ 0) → ∀ (f : ℕ) (A : Finset ι), A.Nonempty → A.card ≤ f →
      Fintype.card ι ≤ A.card + 2 * f → f + 1 ≤ Fintype.card ι →
      ∃ lie : ι → V, (∀ i, lie i ≠ 0 ↔ i ∈ A) ∧
        (∀ p p' : Curve V f, p' 0 = p 0 → ∃ i, p.val (x i) + lie i ≠ p'.val (x i)) ∧
        ∀ (judge : (ι → V) → PMF (Option ι)) (ε : ℝ),
          (∀ (C : Finset ι) (shift : ι → V), C.card ≤ f → (∀ i ∉ C, shift i = 0) →
            chance (verdict x f judge shift) (fun v => ∃ j ∉ C, v = some j) ≤ ε) →
          chance (verdict x f judge lie) (fun v => v ≠ none) ≤ 2 * ε

/-- A rule that says whom the signed shares convict is *sound* if it never names an honest party beside `f` corrupt ones. -/
def Sound (x : ι → F) (f : ℕ) (names : (ι → V) → ι → Prop) : Prop :=
  ∀ (p : Curve V f) (C : Finset ι) (y : ι → V), C.card ≤ f → TrueOutside x p C y → ∀ j, names y j → j ∈ C

/-- It is *complete* if it names someone after each lie of at most `f` parties. -/
def Complete (x : ι → F) (f : ℕ) (names : (ι → V) → ι → Prop) : Prop :=
  ∀ (p : Curve V f) (C : Finset ι) (y : ι → V), C.card ≤ f → TrueOutside x p C y → (∃ i, y i ≠ p.val (x i)) →
    ∃ j, names y j

/-- **The threshold is exact.** A sound and complete rule on signed shares exists exactly if `N ≥ 3f + 1`. -/
def ExactThreshold : Prop :=
  ∀ (F V ι : Type) [Field F] [AddCommGroup V] [Module F V] [Nontrivial V] [Fintype ι] [Nonempty ι] (x : ι → F),
    Injective x → ∀ f : ℕ,
      (∃ names : (ι → V) → ι → Prop, Sound x f names ∧ Complete x f names) ↔ 3 * f + 1 ≤ Fintype.card ι

end LowerBounds.Certificates
