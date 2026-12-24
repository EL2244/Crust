import Adaptive.Statement.Views
import Seed.Statement.Dealing
/-! # One batch of the keys phase under adaptive corruption

Each party deals, row by row, a uniform value at degree f and a zero at degree 2f. Vandermonde sums over the dealers give
the shared values a and the masks ζ. Further sharings of degree f from an earlier phase (the tails) stand beside them.
The adversary corrupts parties at any time and sees their own polynomials and all their points. It shifts the extracted
sharings by polynomials of its choice, which covers the dealings of corrupt parties. It sees a² + ζ and each linear form
that is opened as whole polynomials. The claim: with at most f corruptions its view has the law of a simulator that reads
the squares and the opened values alone, also beside the secret values.

What is ideal: channels are private, all points lie on polynomials of the right degrees, openings give true values,
and every party's dealing counts. That squares open truly needs 2f + 1 honest parties, which is outside. So is a voided
batch, which shows all seeds: a reduction guesses the batch that goes on, or plants later, as Game 2 in the proof of Theorem 3 of proofs/varve-keys.md does.
The earlier sharings are fresh here, and no form of them opens before the squares. Seed.Statement.LockBatch joins a batch
to the tails of the seed's game. -/
noncomputable section
namespace Seed.Batch
open Classical Finset Polynomial

/-- Parties P with points x, rows R and earlier sharings K. A row gives as many values, and as many masks, as there are
parties less f. The values in sq have their squares opened, each under the mask at its own place mask t. -/
structure Plan (F P R K : Type) [Field F] [Fintype P] where
  x : P → F
  x_injective : Function.Injective x
  x_ne_zero : ∀ j, x j ≠ 0
  f : ℕ
  sq : R × Fin (Fintype.card P - f) → Prop
  mask : R × Fin (Fintype.card P - f) ↪ R × Fin (Fintype.card P - f)

variable {F P R K : Type} [Field F] [Fintype P] [Fintype R] [Fintype K] (p : Plan F P R K)

abbrev Place := R × Fin (Fintype.card P - p.f)
/-- The shared values: extracted ones and earlier ones. -/
abbrev Index := Place p ⊕ K
/-- Coefficients of a polynomial of degree f and of one of degree 2f with constant 0. -/
abbrev Coef := (F × (Fin p.f → F)) × (Fin (2 * p.f) → F)
/-- The coins: each dealer's polynomials in each row, and the earlier sharings. -/
abbrev Coins := (P → R → Coef p) × (K → F × (Fin p.f → F))
/-- The polynomials that the parties hold points of. -/
abbrev World (F P R K : Type) [Field F] := (P → R → F[X] × F[X]) × (K → F[X])

variable {p}
def pair (c : Coef p) : F[X] × F[X] := (Dealing.poly c.1.1 c.1.2, Dealing.poly 0 c.2)
def world (ω : Coins p) : World F P R K := (fun j r => pair (ω.1 j r), fun k => Dealing.poly (ω.2 k).1 (ω.2 k).2)

/-- The sharing of a value, with the adversary's shifts E. -/
def alpha (E : Place p → Coef p) (w : World F P R K) : Index p → F[X]
  | .inl t => ∑ j, C (p.x j ^ t.2.val) * (w.1 j t.1).1 + (pair (E t)).1
  | .inr k => w.2 k
/-- The mask of a square. -/
def zeta (E : Place p → Coef p) (w : World F P R K) (t : Place p) : F[X] :=
  ∑ j, C (p.x j ^ t.2.val) * (w.1 j t.1).2 + (pair (E t)).2
def square (E : Place p → Coef p) (w : World F P R K) (t : Place p) : F[X] := alpha E w (.inl t) ^ 2 + zeta E w (p.mask t)
def form (E : Place p → Coef p) (w : World F P R K) (c : Index p → F) : F[X] := ∑ i, C (c i) * alpha E w i

variable (p) in
inductive Act
  | corrupt (h : P) | squares (E : Place p → Coef p) | form (c : Index p → F) | secret
variable (p) in
inductive Out
  | state (own : R → F[X] × F[X]) (points : P → R → F × F) (earlier : K → F)
  | squares (u : Place p → F[X]) | form (v : F[X]) | secret (a : Index p → F)

/-- The corrupted parties. Lists have the newest act first. -/
def fallen : List (Act p) → Finset P
  | [] => ∅
  | .corrupt h :: as => insert h (fallen as)
  | _ :: as => fallen as
/-- The shifts that came with the opening of the squares. -/
def dealt : List (Act p) → Option (Place p → Coef p)
  | [] => none
  | .squares E :: _ => some E
  | _ :: as => dealt as
def shifts (as : List (Act p)) : Place p → Coef p := (dealt as).getD 0
/-- The squares open once, and forms and the secret come after them. -/
def Ordered : List (Act p) → Prop
  | [] => True
  | .corrupt _ :: as => Ordered as
  | .squares _ :: as => dealt as = none ∧ Ordered as
  | _ :: as => dealt as ≠ none ∧ Ordered as

/-- What an act shows of a world. The act secret stands for the challenger's use of the values. -/
def answer (E : Place p → Coef p) (w : World F P R K) : Act p → Out p
  | .corrupt h => .state (w.1 h) (fun j r => ((w.1 j r).1.eval (p.x h), (w.1 j r).2.eval (p.x h)))
      fun k => (w.2 k).eval (p.x h)
  | .squares _ => .squares fun t => if p.sq t then square E w t else 0
  | .form c => .form (form E w c)
  | .secret => .secret fun i => (alpha E w i).eval 0

variable (p) in
/-- The real batch. -/
def real : Adaptive.System (Act p) (Out p) (Coins p) := fun as x ω => answer (shifts (x :: as)) (world ω) x

/-! ## The simulator -/

variable (p) in
/-- The polynomial that is 1 at 0 and 0 on D. -/
def vanish (D : Finset P) : F[X] := ∏ h ∈ D, (1 - C (p.x h)⁻¹ * X)
/-- Changes at the dealers outside D whose Vandermonde sums are b. -/
def spread (D : Finset P) (b : Place p → F[X]) (j : P) (r : R) : F[X] :=
  if j ∈ D then 0 else ∑ i, C ((Lagrange.basis Dᶜ p.x j).coeff i.val) * b (r, i)
/-- Move the values to a and the squares to y, and keep all that D holds. The masks may get constants other than 0. -/
def move (D : Finset P) (E : Place p → Coef p) (a : Index p → F) (y : Place p → F) (w : World F P R K) :
    World F P R K :=
  let d : Index p → F[X] := fun i => C (a i - (alpha E w i).eval 0) * vanish p D
  (fun j r => ((w.1 j r).1 + spread D (fun t => d (.inl t)) j r,
    (w.1 j r).2 + spread D (Function.extend p.mask (fun t => if p.sq t then alpha E w (.inl t) ^ 2 -
      (alpha E w (.inl t) + d (.inl t)) ^ 2 + C (y t - (square E w t).eval 0) * vanish p D else 0) 0) j r),
   fun k => w.2 k + d (.inr k))
variable (p) in
/-- Before h falls, hand the constants of its masks on to the dealers that still stand. -/
def clean (D : Finset P) (h : P) (w : World F P R K) : World F P R K :=
  (fun j r => ((w.1 j r).1, (w.1 j r).2 +
    spread (insert h D) (fun t : Place p => C (p.x h ^ t.2.val * (w.1 h t.1).2.eval 0) * vanish p D) j r -
    if j = h then C ((w.1 h r).2.eval 0) * vanish p D else 0), w.2)
variable (p) in
/-- A solver of linear equations, such as Gaussian elimination. It reads the values of the opened forms alone, and finds
values that meet them if some do. -/
structure Solver where
  solve : List (Act p) → ((Index p → F) → F) → Index p → F
  congr : ∀ as v v', (∀ c, .form c ∈ as → v c = v' c) → solve as v = solve as v'
  meets : ∀ as (a c : Index p → F), .form c ∈ as → ∑ i, c i * solve as (fun c => ∑ i, c i * a i) i = ∑ i, c i * a i
/-- The simulator's world after the acts, from the squares y, the values v of forms and coins of its own. -/
def fake (g : Solver p) (y : Place p → F) (v : (Index p → F) → F) (ω : Coins p) : List (Act p) → World F P R K
  | [] => world ω
  | .corrupt h :: as => clean p (fallen as) h (fake g y v ω as)
  | .squares E :: as => move (fallen as) E (g.solve as v) y (fake g y v ω as)
  | .form c :: as => move (fallen as) (shifts as) (g.solve (.form c :: as) v) y (fake g y v ω as)
  | .secret :: as => fake g y v ω as

/-- The squares that open. -/
def squaresOf (a : Index p → F) : Place p → F := fun t => if p.sq t then a (.inl t) ^ 2 else 0
/-- The values of the forms opened so far. -/
def told (as : List (Act p)) (a : Index p → F) : (Index p → F) → F :=
  fun c => if .form c ∈ as then ∑ i, c i * a i else 0

/-- The ideal batch: uniform values a, of which the simulator gets the squares and the opened forms. -/
def ideal (g : Solver p) : Adaptive.System (Act p) (Out p) ((Index p → F) × Coins p) := fun as x z => match x with
  | .secret => .secret z.1
  | x => answer (shifts (x :: as)) (fake g (squaresOf z.1) (told (x :: as) z.1) z.2 (x :: as)) x

/-- Each event on views in the protocol's order with at most b corruptions has one chance in both systems. -/
def Simulates [Fintype F] (g : Solver p) (b : ℕ) : Prop := ∀ (env : Adaptive.Env (Act p) (Out p)) (n : ℕ)
  (W : List (Act p × Out p) → Prop),
  (∀ v, W v → Ordered (v.map Prod.fst) ∧ #(fallen (v.map Prod.fst)) ≤ b) →
    Adaptive.chance (real p) env n W = Adaptive.chance (ideal g) env n W

/-- The simulator serves up to f adaptive corruptions. -/
def Claim : Prop := ∀ (F P R K : Type) [Field F] [Fintype F] [Fintype P] [Fintype R] [Fintype K] (p : Plan F P R K)
  (g : Solver p), Simulates g p.f
end Seed.Batch
