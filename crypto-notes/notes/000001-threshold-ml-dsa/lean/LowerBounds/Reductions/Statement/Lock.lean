import Common.Basic
import Mathlib
/-! # A linear lock is long

Take a signer whose last round opens masked values `x`, where a public test on `x` decides whether the attempt passes. With
one more round the parties would look at `x` and then release the mask. With no further round, one way is to send,
together with the shares of `x`, values that give the key to the mask if `x` passes and hide it if `x` fails: a *lock*. The
claims cover locks that show linear forms in uniform secrets `κ`, whose coefficients are public polynomials in `x`, and that
hide by rank alone. Locks that hide by computation, or whose secrets depend on `x`, lie outside. -/
noncomputable section
namespace LowerBounds.Reductions
open Common Classical Finset MvPolynomial

/-- A lock on `n` opened values. At the point `x` it shows `M(x) κ`, one value for each row in `I`, for secrets `κ` indexed
by `J` that are uniform and independent of everything else. The key that it guards is `Θ κ`, one value for each index
in `K`. -/
structure Lock (F : Type) [Field F] (n : ℕ) (I J K : Type) where
  M : Matrix I J (MvPolynomial (Fin n) F)
  Θ : Matrix K J F

variable {F : Type} [Field F] {n : ℕ} {I J K : Type} [Fintype I] [Fintype J] [Fintype K]

/-- The coefficients have total degree at most `D` in the opened values. A *linear* lock has `D = 1`. -/
def Lock.Degree (L : Lock F n I J K) (D : ℕ) : Prop := ∀ i j, (L.M i j).totalDegree ≤ D

/-- The number of values of the key that stay unknown at `x`. Given `M(x) κ`, the secret `κ` is uniform on a coset of the
kernel of `M(x)`, so the key `Θ κ` is uniform on a coset of `Θ (ker M(x))`, and the gap is the dimension of that space.
A gap of 0 releases the key. -/
def Lock.gap (L : Lock F n I J K) (x : Fin n → F) : ℕ :=
  Module.finrank F ((LinearMap.ker (L.M.map (eval x)).mulVecLin).map L.Θ.mulVecLin)

/-- **The bound on one line.** Take any line `t ↦ a + t v` of opened values. Let the lock leave at most `g` values unknown at
the points `G` of the line and at least `b` at the points `B`. Then it has at least `(b - g) min(|G|, |B|) / D` rows. -/
def LockOnLine : Prop :=
  ∀ (F : Type) [Field F] (n : ℕ) (I J K : Type) [Fintype I] [Fintype J] [Fintype K] (L : Lock F n I J K) (D g b : ℕ)
    (a v : Fin n → F) (G B : Finset F), L.Degree D →
    (∀ t ∈ G, L.gap (a + t • v) ≤ g) → (∀ t ∈ B, b ≤ L.gap (a + t • v)) →
    (b - g) * min #G #B ≤ D * Fintype.card I

/-- The share of all points of `F^n` that lie in `S`. -/
def share [Fintype F] (S : Finset (Fin n → F)) : ℝ := #S / Fintype.card F ^ n

/-- **The bound on the whole space.** Over a field of `q` elements, let the lock leave at most `g` values unknown on a set
`G` of points and at least `b` on a set `B`, whatever it does elsewhere. Some line meets both sets in about their shares,
so the lock has at least `(b - g) (q min(share G, share B) - √(q/2)) / D` rows. -/
def LockOnSpace : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] (n : ℕ) (I J K : Type) [Fintype I] [Fintype J] [Fintype K] (L : Lock F n I J K)
    (D g b : ℕ) (G B : Finset (Fin n → F)), L.Degree D → (∀ x ∈ G, L.gap x ≤ g) → (∀ x ∈ B, b ≤ L.gap x) →
    ((b - g : ℕ) : ℝ) * (Fintype.card F * min (share G) (share B) - √(Fintype.card F / 2)) ≤ D * Fintype.card I

/-- **A lock that seldom releases.** If the share of `B` passes that of `G` by `Δ > 0`, the loss against `q · share G` is only
`1/(4Δ)`. So the number of rows for each released attempt does not fall when a lock releases fewer attempts. -/
def LockUneven : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] (n : ℕ) (I J K : Type) [Fintype I] [Fintype J] [Fintype K] (L : Lock F n I J K)
    (D g b : ℕ) (G B : Finset (Fin n → F)), L.Degree D → (∀ x ∈ G, L.gap x ≤ g) → (∀ x ∈ B, b ≤ L.gap x) →
    share G < share B →
    ((b - g : ℕ) : ℝ) * (Fintype.card F * share G - 1 / (4 * (share B - share G))) ≤ D * Fintype.card I

/-! ## The range test of ML-DSA-65

Since `2 γ₁` is close to `q/8`, a signer can open `ψ = ξ + 8 c s₁ mod q` for a uniform `ξ` and test the range of the
response in public: each of the 1,280 coefficients must lie at least `8 β = 1568` from both ends of `[0, q)`. A
coefficient fails on 3,136 residues. A key of 9 values carries 207 bits, the least count above 192. -/

instance : Fact q.Prime := ⟨by norm_num⟩

/-- The opened values pass the range test. -/
def Passes (x : Fin 1280 → Fq) : Prop := ∀ l, 1568 ≤ (x l).val ∧ (x l).val < q - 1568

/-- At `x` the lock does not do its work: it keeps part of the key on a pass, or leaves fewer than `k` values unknown on a
failure. -/
def Lock.Errs (L : Lock Fq 1280 I J K) (k : ℕ) (x : Fin 1280 → Fq) : Prop :=
  if Passes x then 0 < L.gap x else L.gap x < k

/-- A linear lock that never errs has at least `1280 · 3136` rows for each value of its key: `4.31 q` rows for 9 values.
The chain lock of the witness has exactly this many. -/
def PerfectRangeLock : Prop :=
  ∀ (I J K : Type) [Fintype I] [Fintype J] [Fintype K] (L : Lock Fq 1280 I J K) (k : ℕ), L.Degree 1 →
    (∀ x, ¬ L.Errs k x) → k * (1280 * 3136) ≤ Fintype.card I

/-- A linear lock for a key of 9 values that errs on at most one point in 10,000 has at least `3.42 q` rows. -/
def RangeLock : Prop :=
  ∀ (I J K : Type) [Fintype I] [Fintype J] [Fintype K] (L : Lock Fq 1280 I J K), L.Degree 1 →
    share {x | L.Errs 9 x} ≤ 1 / 10000 → 3.42 * (q : ℝ) ≤ Fintype.card I

/-- **Values for each signature.** Let a second test read 1,536 further values, each of which fails on 6,561 residues or more, as
in Gyre, whose window `[-261683, 261682]` leaves out 410 residues in each of 16 cells and one more. The stock test fails on
6,289 residues and is not covered. Opened values are uniform. Let a
linear lock hide all 9 values of its key whenever a test fails, and let it release the key on any set of passes. Then the
rows of the lock and the 2,816 opened values together number at least `24.1 q` times the share of points where it releases. So
with one attempt in each round a signature takes at least `24.1 q` values in the mean. -/
def LockPerSignature : Prop :=
  ∀ (I J K : Type) [Fintype I] [Fintype J] [Fintype K] (L : Lock Fq 2816 I J K) (W : Fin 2816 → Finset Fq), L.Degree 1 →
    (∀ l, #(W l) ≤ if l.val < 1280 then q - 3136 else q - 6561) → (∀ x, ¬ (∀ l, x l ∈ W l) → 9 ≤ L.gap x) →
    24.1 * (q : ℝ) * share {x | L.gap x = 0} ≤ Fintype.card I + 2816

end LowerBounds.Reductions
