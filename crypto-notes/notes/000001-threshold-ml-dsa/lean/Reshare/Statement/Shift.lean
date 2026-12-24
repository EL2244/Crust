import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod

/-!
# Shamir sharings of different committees do not combine

One field element is shared, and then reshared along a tree of runs that is fixed before any coin
is drawn. Run r takes an earlier sharing as its
source and makes sharing r + 1: each dealer deals its share, times its Lagrange weight, on a fresh
random polynomial, and each party adds the points that it receives. Retries, abandoned runs and
forks are runs that share a source.

A *place* is one party in one sharing. Reading a place shows its share, the points that it received
and the polynomials that it dealt. The reader picks each place after it has seen the earlier ones.

This is the bare sharing. Dealers are honest, channels are ideal, and the first sharing comes from a
dealer that is never read. Commitments, ciphertexts, checks, signing, key generation and the forms
of resharing that open the secret less a dealt mask, or send shares of a newcomer's share, are not
in the model. Graupel deals in the way shown here. Each sharing goes to all parties, so a party
outside a committee is one that is never read there, and a vector is shared coordinate by
coordinate with coins of its own.
-/

namespace Reshare.Shift

/-- A tree of resharing runs among parties P over a field F, fixed before any coin is drawn. -/
structure Plan (F P : Type) [Field F] where
  /-- the evaluation point of each party -/
  x : P → F
  x_injective : Function.Injective x
  x_ne_zero : ∀ i, x i ≠ 0
  /-- the number of runs; the sharings are numbered 0 to runs -/
  runs : ℕ
  /-- the degree of each sharing -/
  degree : ℕ → ℕ
  /-- the sharing from which run r deals -/
  source : ℕ → ℕ
  source_le : ∀ r, source r ≤ r
  /-- the dealers of run r -/
  dealers : ℕ → Finset P
  enough : ∀ r, r < runs → degree (source r) < (dealers r).card

variable {F P : Type} [Field F] [DecidableEq P] (p : Plan F P)

/-- The polynomial with coefficients c at X, X^2, ..., X^d and no constant term, at y. -/
def poly {d : ℕ} (c : Fin d → F) (y : F) : F := ∑ m, c m * y ^ (m.val + 1)

/-- The coins: the higher coefficients of the first sharing and of each dealer in each run. -/
abbrev Coins : Type :=
  (Fin (p.degree 0) → F) × ((r : Fin p.runs) → P → Fin (p.degree (r.val + 1)) → F)

/-- The Lagrange weight at 0 of party j within the set S. -/
noncomputable def weight (S : Finset P) (j : P) : F := (Lagrange.basis S p.x j).eval 0

/-- The share of party i in sharing k, for the secret s. -/
noncomputable def share (s : F) (ω : Coins p) : ℕ → P → F
  | 0, i => s + poly ω.1 (p.x i)
  | r + 1, i =>
    if h : r < p.runs then
      ∑ j ∈ p.dealers r,
        (weight p (p.dealers r) j * share s ω (p.source r) j + poly (ω.2 ⟨r, h⟩ j) (p.x i))
    else 0
termination_by k => k
decreasing_by exact Nat.lt_succ_of_le (p.source_le r)

/-- The point that dealer j sends to party i in run r. -/
noncomputable def point (s : F) (ω : Coins p) (r : Fin p.runs) (j i : P) : F :=
  weight p (p.dealers r) j * share p s ω (p.source r) j + poly (ω.2 r j) (p.x i)

/-- A place: a sharing and a party. -/
abbrev Place : Type := Fin (p.runs + 1) × P

/-- What a read shows: a share, a point for each run and dealer, and coefficients for each run. -/
abbrev View : Type :=
  F × (Fin p.runs → P → F) × ((r : Fin p.runs) → Fin (p.degree (r.val + 1)) → F)

/-- The view of a place: its share, the points dealt to it in the run that made its sharing, and its
own polynomial in each run in which it deals. Other entries are zero. -/
noncomputable def view (s : F) (ω : Coins p) (a : Place p) : View p :=
  (share p s ω a.1 a.2,
    fun r j => if r.val + 1 = a.1.val ∧ j ∈ p.dealers r then point p s ω r j a.2 else 0,
    fun r => if p.source r = a.1.val ∧ a.2 ∈ p.dealers r then ω.2 r a.2 else 0)

/-- The transcript of n reads, newest first, by a reader that picks each place from the transcript
so far. -/
def transcript {A V : Type} (next : List (A × V) → A) (see : A → V) : ℕ → List (A × V)
  | 0 => []
  | n + 1 =>
    let τ := transcript next see n
    (next τ, see (next τ)) :: τ

/-- The parties of sharing k that were read. -/
def exposed (τ : List (Place p × View p)) (k : ℕ) : Finset P :=
  ((τ.filter fun e => e.1.1.val = k).map fun e => e.1.2).toFinset

open Classical in
/-- The number of coin vectors under which the reader sees the transcript τ. -/
noncomputable def count [Fintype F] [Fintype P] (s : F) (next : List (Place p × View p) → Place p)
    (n : ℕ) (τ : List (Place p × View p)) : ℕ :=
  (Finset.univ.filter fun ω : Coins p => transcript next (view p s ω) n = τ).card

/-- **Secrecy.** A transcript that reads at most degree k places of each sharing k has the same
number of coin vectors, so the same chance, under any two secrets. -/
def Hides : Prop :=
  ∀ (F P : Type) [Field F] [Fintype F] [DecidableEq P] [Fintype P] (p : Plan F P)
    (next : List (Place p × View p) → Place p) (n : ℕ) (τ : List (Place p × View p)),
    (∀ k, (exposed p τ k).card ≤ p.degree k) →
      ∀ s s' : F, count p s next n τ = count p s' next n τ

/-- **Correctness.** More than degree k shares of any sharing k give the secret. -/
def Keeps : Prop :=
  ∀ (F P : Type) [Field F] [DecidableEq P] (p : Plan F P) (s : F) (ω : Coins p) (k : ℕ)
    (S : Finset P), k ≤ p.runs → p.degree k < S.card →
      ∑ j ∈ S, weight p S j * share p s ω k j = s

end Reshare.Shift
