import NistP.Formulas.Over
import NistP.Formulas.Levels.Products

/-!
# A round of sums over one denominator, for any number of sums

All points that go in are over one denominator `f`. A round makes any number of sums `P + Q`, conjugate
pairs `C + J`, `C - J` (which share their denominator) and doublings `2 P`, and returns all of them over
the denominator `2 E f`, where `E` is the product of the denominators. Nothing is inverted. Trees of sums
for combs, tables of multiples and merged digits are made of such rounds.

A round of one sum is the co-Z addition of Meloni (WAIFI 2007), one of a single pair the conjugate addition of
Longa and Gebotys (ePrint 2008/526) in the co-Z form of Goundar, Joye and Miyaji (ePrint 2010/309).
-/
namespace NistP

/-- The two numbers `(X, N)` of a point over a denominator. -/
abbrev Co (R : Type*) := R × R

/-- What a round is asked to do, on numbers. `dbl` also takes `L = 3 X^2 + a f^4`. -/
inductive Job (R : Type*) where
  | add (p q : Co R)
  | conj (c j : Co R)
  | dbl (p : Co R) (L : R)

/-- The same on points. -/
inductive PtJob (G : Type*) where
  | add (P Q : G)
  | conj (C J : G)
  | dbl (P : G)

section
variable {R : Type*} [CommRing R]

/-- The job's denominator. -/
def Job.den : Job R → R
  | .add p q => p.1 - q.1
  | .conj c j => c.1 - j.1
  | .dbl p _ => p.2

/-- A point that takes part in no sum is brought along by two multiplications; `W = 4 E^2`, `T = 4 E^3`. -/
def Co.lift (W T : R) (p : Co R) : Co R := (p.1 * W, 2 * (p.2 * T))

/-- The job's results, where `l` is the product of the other jobs' denominators. A sum is four
products and a square. -/
def Job.run (W T l : R) : Job R → List (Co R)
  | .add p q =>
    let m := (p.2 - q.2) * l
    let w := W * (p.1 + q.1)
    let X := m ^ 2 - w
    [(X, m * (w - 2 * X) - T * (p.2 + q.2))]
  | .conj c j =>
    let j' := j.lift W T
    let s := c.1 * W + j'.1
    let m := (c.2 - j.2) * l
    let m' := (c.2 + j.2) * l
    let X := m ^ 2 - s
    let X' := m' ^ 2 - s
    [(X, 2 * (m * (j'.1 - X)) - j'.2), (X', 2 * (m' * (j'.1 - X')) + j'.2)]
  | .dbl p L =>
    let p' := p.lift W T
    let m := 2 * (L * l)
    let X := m ^ 2 - 2 * p'.1
    [(X, 2 * (m * (p'.1 - X)) - p'.2)]

/-- The round with given cofactors `ls` and product `E`. -/
def runJobs (E : R) (ls : List R) (js : List (Job R)) : List (List (Co R)) :=
  let W := 4 * E ^ 2
  List.zipWith (Job.run W (W * E)) ls js

/-- The whole round: results, and the product `E` of the denominators. -/
def round (js : List (Job R)) : List (List (Co R)) × R :=
  let o := others (js.map Job.den)
  (runJobs o.2 o.1 js, o.2)

end

section
variable {G : Type*} [AddCommGroup G]

def PtJob.results : PtJob G → List G
  | .add P Q => [P + Q]
  | .conj C J => [C + J, C - J]
  | .dbl P => [P + P]

/-- The job is not exceptional. -/
def PtJob.Ok : PtJob G → Prop
  | .add P Q => P - Q ≠ 0 ∧ P + Q ≠ 0
  | .conj C J => C - J ≠ 0 ∧ C + J ≠ 0
  | .dbl P => P + P ≠ 0

end

variable {F : Type*} [Field F] [DecidableEq F] {a b : F}

/-- A point and its numbers over the denominator `f`. -/
abbrev CoOver (f : F) (P : Pt a b) (c : Co F) : Prop := Over P f c.1 c.2

/-- The numbers of a job stand for the points of a job, over the denominator `f`. -/
inductive Job.Holds (f : F) : PtJob (Pt a b) → Job F → Prop
  | add {P Q p q} : CoOver f P p → CoOver f Q q → Holds f (.add P Q) (.add p q)
  | conj {C J c j} : CoOver f C c → CoOver f J j → Holds f (.conj C J) (.conj c j)
  | dbl {P p L} : CoOver f P p → L = 3 * p.1 ^ 2 + a * f ^ 4 → Holds f (.dbl P) (.dbl p L)

omit [DecidableEq F] in
theorem CoOver.lift {f : F} {P : Pt a b} {p : Co F} (h : CoOver f P p) (E : F) :
    CoOver (f * (2 * E)) P (p.lift (4 * E ^ 2) (4 * E ^ 2 * E)) :=
  Over.lift h (2 * E) rfl (by simp only [Co.lift]; ring) (by simp only [Co.lift]; ring)

theorem Job.Holds.den_ne_zero_iff {f : F} (hf : f ≠ 0) {p : PtJob (Pt a b)} {j : Job F}
    (h : Job.Holds f p j) : j.den ≠ 0 ↔ p.Ok := by
  cases h with
  | add h₁ h₂ => exact Over.sub_ne_zero_iff hf h₁ h₂
  | conj h₁ h₂ => exact Over.sub_ne_zero_iff hf h₁ h₂
  | dbl h₁ _ => exact Over.n_ne_zero_iff hf h₁

theorem Job.Holds.run (h2 : (2 : F) ≠ 0) {f E l : F} (hf : f * (2 * E) ≠ 0) {p : PtJob (Pt a b)}
    {j : Job F} (h : Job.Holds f p j) (hl : l * j.den = E) :
    List.Forall₂ (CoOver (f * (2 * E))) p.results (j.run (4 * E ^ 2) (4 * E ^ 2 * E) l) := by
  cases h with
  | @add P Q p q h₁ h₂ =>
    simp only [Job.den] at hl
    subst hl
    exact .cons (Over.chord h2 h₁ h₂ (2 * l) _ _ hf rfl (by ring) rfl (by ring) (by ring)).1 .nil
  | @conj C J c j h₁ h₂ =>
    simp only [Job.den] at hl
    subst hl
    refine .cons (Over.chord h2 h₁ h₂ (2 * l) _ _ hf rfl (by ring) rfl ?_ ?_).1
      (.cons ?_ .nil)
    · simp only [Co.lift]; ring
    · simp only [Co.lift]; ring
    · rw [sub_eq_add_neg C J]
      refine (Over.chord h2 h₁ h₂.neg (2 * l) _ _ hf rfl (by ring) rfl ?_ ?_).1
      · simp only [Co.lift]; ring
      · simp only [Co.lift]; ring
  | @dbl P p L h₁ hL =>
    simp only [Job.den] at hl
    subst hl
    refine .cons (Over.tangent h2 h₁ (L₂ := 2 * L) (by rw [hL]) (2 * l) _ _ hf rfl (by ring) rfl
      ?_ ?_).1 .nil
    · simp only [Co.lift]; ring
    · simp only [Co.lift]; ring

/-- A round with any cofactors `l` such that `l` times the job's denominator is `E`. -/
theorem runJobs_correct (h2 : (2 : F) ≠ 0) {f E : F} (hf : f * (2 * E) ≠ 0)
    {ps : List (PtJob (Pt a b))} {js : List (Job F)} (h : List.Forall₂ (Job.Holds f) ps js)
    {ls : List F} (hl : List.Forall₂ (fun l d => l * d = E) ls (js.map Job.den)) :
    List.Forall₂ (fun p o => List.Forall₂ (CoOver (f * (2 * E))) p.results o) ps
      (runJobs E ls js) := by
  induction h generalizing ls with
  | nil => simp [runJobs]
  | cons hj _ ih =>
    cases hl with
    | cons e hl => exact .cons (hj.run h2 hf e) (ih hl)

/-- STATUS: A round of any number of sums, conjugate pairs and doubles of points over one denominator `f ≠ 0`:
the product `E` of the denominators is nonzero exactly if no sum has equal or opposite operands and
no doubled point has order two. -/
theorem round_ne_zero_iff {f : F} (hf : f ≠ 0) {ps : List (PtJob (Pt a b))} {js : List (Job F)}
    (h : List.Forall₂ (Job.Holds f) ps js) : (round js).2 ≠ 0 ↔ ∀ p ∈ ps, p.Ok := by
  simp only [round, (others_spec _).2]
  induction h with
  | nil => simp
  | cons hj _ ih =>
    simp only [List.map_cons, List.prod_cons, mul_ne_zero_iff, List.forall_mem_cons, ih,
      hj.den_ne_zero_iff hf]

/-- STATUS: If the new denominator `2 E f` of a round is nonzero, every result of the round is the sum,
difference or double that was asked for, over that one denominator; no inversion is made. -/
theorem round_correct (h2 : (2 : F) ≠ 0) {f : F} {ps : List (PtJob (Pt a b))} {js : List (Job F)}
    (h : List.Forall₂ (Job.Holds f) ps js) (hf : f * (2 * (round js).2) ≠ 0) :
    List.Forall₂ (fun p o => List.Forall₂ (CoOver (f * (2 * (round js).2))) p.results o) ps
      (round js).1 :=
  runJobs_correct h2 hf h (others_mul _)

/-- On `y^2 = x^3 + 1` over the rationals: `(2, 3) + (0, 1) = (-1, 0)`, `(2, 3) - (0, 1) = (2, -3)` and
`2 (2, 3) = (0, 1)`, over the denominator `2 * (2 * 6) = 24`. -/
example : round [Job.conj ((2 : ℤ), 6) (0, 2), Job.dbl (2, 6) 12] =
    ([[(-1 * 24 ^ 2, 0), (2 * 24 ^ 2, -6 * 24 ^ 3)], [(0, 2 * 24 ^ 3)]], 12) := by decide

end NistP
