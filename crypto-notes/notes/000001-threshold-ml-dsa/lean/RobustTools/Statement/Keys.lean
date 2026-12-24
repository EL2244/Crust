import SeedEngine.Statement.Spare
import Common.Tools.Mean
/-! # Tools for robust signers on seeds: hidden sets, keys as wires, and points as values

This folder holds the tools of sections 1 to 3 and 6 of `proofs/exact-robust.md`: keys and words from seeds, tallies, accounts, the
dispute on a key, and certificates. Points, slots and sets of holders are those of the engine on seeds. Rings are commutative
rings in which points differ by units, and check rings are also finite and local, so the claims cover fields and Galois rings. The inverse
of a value that is no unit is read as zero. So at the slot `p_j` the sets that hold `j` drop out of a sum of pieces.

A set `C` of at most `f` holders is corrupt from the start. All oracles are classical, and no bound here holds for quantum calls. The streams of the sets that hold `C` are *hidden*: they are uniform, and only honest code
reads them. The step from seeds and a PRF to such streams is not claimed here. A *game* has a *caller*, a program that stands for the
adversary and for all other code. It runs once against the honest steps and once against a simulation. The simulation marks a
*foul* when the caller breaks a promise that the surrounding protocol must keep, such as one view for each digest.
A proof of a protocol shows that its caller keeps the promises in the simulation, or flags each foul there (`WithinUse`). No claim
carries the chance of a foul over from the real run, as a caller that stops before a foul would. No claim joins accounts to words, tallies or keys. Games that pass terms of honest parties to the simulation are hybrids, and `WordLater`,
`WordDecodes` and `KnownOffset` show what they read. The work of a simulation is not counted. -/
noncomputable section
namespace RobustTools
open Finset Function Classical Common
open SeedEngine (Points Sets Slots)
open scoped Polynomial ENNReal

/-- Each test with values up to 1 has a mean in `real` of at most its mean in `ideal` plus `ε`, where a foul counts as 1. For a caller that
never fouls, the two results so lie within the statistical distance `ε`. -/
def Within {α σ : Type} (real : PMF α) (ideal : PMF (α × σ)) (foul : σ → Prop) (ε : ℝ≥0∞) : Prop :=
  ∀ F : α → ℝ≥0∞, (∀ a, F a ≤ 1) → mean real F ≤ mean ideal (fun r => if foul r.2 then 1 else F r.1) + ε

/-- **How a game is used.** If fouls have chance `δ` at most, the results lie within `ε + δ`. If each foul sets a flag in the result, the bound
holds with the flag in place of the foul. -/
def WithinUse : Prop := ∀ (α σ : Type) (real : PMF α) (ideal : PMF (α × σ)) (foul : σ → Prop) (ε δ : ℝ≥0∞), Within real ideal foul ε →
  (mean ideal (fun r => ind (foul r.2)) ≤ δ → ε + δ ≠ ⊤ → statDist real (ideal.map Prod.fst) ≤ (ε + δ).toReal) ∧
  ∀ flag : α → Prop, (∀ r ∈ ideal.support, foul r.2 → flag r.1) → ∀ F : α → ℝ≥0∞, (∀ a, F a ≤ 1) →
    mean real (fun a => if flag a then 1 else F a) ≤ mean ideal (fun r => if flag r.1 then 1 else F r.1) + ε

section Families
variable {H : Type} {f : ℕ}
/-- The sets that hold `D`. -/
def holding [Fintype H] (f : ℕ) (D : Finset H) : Finset (Sets H f) := {U | D ⊆ U.1}
/-- The family `F` holds each set between `D` and some set of `f + 1` holders. These are `f + 1` sets at most. -/
def Spans (D : Finset H) (F : Finset (Sets H f)) : Prop := ∃ W, D ⊆ W ∧ #W = f + 1 ∧ ∀ U : Sets H f, D ⊆ U.1 → U.1 ⊆ W → U ∈ F
/-- At most `f` holders are corrupt, each set of the hidden family holds them, and the family spans. -/
def Hides (C : Finset H) (F : Finset (Sets H f)) : Prop := #C ≤ f ∧ (∀ U ∈ F, C ⊆ U.1) ∧ Spans C F
/-- The pieces of the family `F`, and zeros at all other sets. -/
def only {A : Type} [Zero A] (F : Finset (Sets H f)) (p : Sets H f → A) : Sets H f → A := fun U => if U ∈ F then p U else 0
end Families

/-- **All sets that hold `C` form a hidden family,** also beside one more holder. -/
def AllHide : Prop := ∀ (H : Type) [Fintype H] (f : ℕ) (C : Finset H), #C ≤ f → f < Fintype.card H →
  Hides C (holding f C) ∧ ∀ j, Spans (insert j C) (holding f C)

/-! ## Keys as wires -/

section Keys
variable {H K : Type} [Fintype H] {f : ℕ}
/-- The sets that miss `B`. -/
def missing (f : ℕ) (B : Finset H) : Finset (Sets H f) := {U | Disjoint U.1 B}
/-- The key `k_B`, from one piece for each set that misses `B`. -/
def key [AddCommMonoid K] (B : Finset H) (p : Sets H f → K) : K := ∑ U ∈ missing f B, p U
/-- The point of holder `l` of the key, in the slot `a`. -/
def keyPoint [CommRing K] (π : Points H K) (a : K) (B : Finset H) (p : Sets H f → K) (l : H) : K := π.point a (only (missing f B) p) l
end Keys

/-- **A key is a wire.** Each member of `B` computes it from the seeds that it holds, each holder computes its point from the seeds that it
holds, and the points share the key with degree `f`. -/
def KeyWire : Prop := ∀ (H K : Type) [Fintype H] [CommRing K] (π : Points H K) (f : ℕ) (a : K) (B : Finset H) (p : Sets H f → K),
  (∀ j p', (∀ U : Sets H f, j ∉ U.1 → p U = p' U) → (j ∈ B → key B p = key B p') ∧ keyPoint π a B p j = keyPoint π a B p' j) ∧
  (π.Slot a → π.Shares a Set.univ f (keyPoint π a B p) (key B p))

/-- **Keys of honest sets are hidden.** Take sets `B i` that miss `C` and leave out `f` holders or more, as sets of at most `f + 2` among
`3f + 1` do. Each has a stream of its own. Whatever the known pieces are, the keys are uniform and independent. -/
def KeyHidden : Prop := ∀ (H K I : Type) [Fintype H] [AddCommGroup K] [Fintype K] [Fintype I] (f : ℕ) (C : Finset H) (B : I → Finset H),
  #C ≤ f → (∀ i, Disjoint (B i) C ∧ #(B i) + f ≤ Fintype.card H) → ∀ known : I → Sets H f → K,
    (unif (I → Sets H f → K)).map (fun hid i => key (B i) fun U => if C ⊆ U.1 then hid i U else known i U) = unif (I → K)

/-- **A key with a corrupt member reads known seeds only,** and so do all its points. -/
def KeyKnown : Prop := ∀ (H K : Type) [Fintype H] [CommRing K] (π : Points H K) (f : ℕ) (a : K) (C B : Finset H) (p p' : Sets H f → K),
  ¬ Disjoint B C → (∀ U : Sets H f, ¬ C ⊆ U.1 → p U = p' U) → key B p = key B p' ∧ keyPoint π a B p = keyPoint π a B p'

/-- Among `3f + 1` holders a set of at most `f + 2` leaves out `f` or more. -/
def KeyRoom : Prop := ∀ (H : Type) [Fintype H] (f : ℕ) (B : Finset H), Fintype.card H = 3 * f + 1 → #B ≤ f + 2 →
  #B + f ≤ Fintype.card H

/-! ## Points as values -/

/-- The points `y` of the holders in `S` lie on one polynomial of degree at most `d`. -/
def Lies {H R : Type} [CommRing R] (π : Points H R) (S : Set H) (d : ℕ) (y : H → R) : Prop :=
  ∃ g : R[X], g.natDegree ≤ d ∧ ∀ l ∈ S, g.eval (π.x l) = y l

/-- **A wire is read at `j`.** Points that share a value in any slot lie on one polynomial, and such points share the point of each
holder `j` at `p_j`. -/
def ReadAt : Prop := ∀ (H R : Type) [CommRing R] (π : Points H R) (S : Set H) (d : ℕ) (y : H → R),
  (∀ a v, π.Shares a S d y v → Lies π S d y) ∧ (Lies π S d y → ∀ j ∈ S, π.Shares (π.x j) S d y (y j))

/-- **Points from a description.** Let each holder `l` compute the pieces `p l U` from its own copies of the seeds, and let the holders in
`S` agree on each piece that two of them read. Then their points `e + Σ_{U ∌ l} x_U φ_U(l)` lie on one polynomial of degree `f`. -/
def Described : Prop := ∀ (H R : Type) [Fintype H] [CommRing R] (π : Points H R) (f : ℕ) (a e : R) (S : Set H)
  (p : H → Sets H f → R), (∀ l ∈ S, ∀ l' ∈ S, ∀ U : Sets H f, l ∉ U.1 → l' ∉ U.1 → p l U = p l' U) →
    Lies π S f fun l => e + π.point a (p l) l

/-- A *description*: the slot, the rule by which the holders of a seed compute its piece, and stored wires with coefficients. -/
structure Description (H R Seed W : Type) (f : ℕ) where (slot : R) (rule : Sets H f → Seed → R) (stored : List (R × W))
/-- The point of `l` less the public term `e`, from its copies of the seeds and its stored points. -/
def Description.point {H R Seed W : Type} [Fintype H] [CommRing R] {f : ℕ} (d : Description H R Seed W f) (π : Points H R)
    (copy : Sets H f → Seed) (store : W → R) (l : H) : R :=
  π.point d.slot (fun U => d.rule U (copy U)) l + (d.stored.map fun y => y.1 * store y.2).sum

/-- **Described wires.** Let the holders in `S` hold equal copies of each seed that they share, and stored points of degree `f`. Then their
points lie on one polynomial of degree `f`, for each description. A point reads only the seeds of sets without its holder. -/
def DescribedWires : Prop := ∀ (H R Seed W : Type) [Fintype H] [CommRing R] (π : Points H R) (f : ℕ) (d : Description H R Seed W f)
    (S : Set H) (copy : H → Sets H f → Seed) (store : H → W → R),
  ((∀ l ∈ S, ∀ l' ∈ S, ∀ U : Sets H f, l ∉ U.1 → l' ∉ U.1 → copy l U = copy l' U) → (∀ w, Lies π S f (store · w)) →
    Lies π S f fun l => d.point π (copy l) (store l) l) ∧
  ∀ l c, (∀ U : Sets H f, l ∉ U.1 → copy l U = c U) → d.point π (copy l) (store l) l = d.point π c (store l) l

/-- **Constants, sums, multiples and maps of rings that keep points keep the degree.** -/
def LiesClosed : Prop := ∀ (H R R' : Type) [CommRing R] [CommRing R'] (π : Points H R) (π' : Points H R') (S : Set H) (d : ℕ)
    (y y' : H → R) (e c : R), Lies π S d y → Lies π S d y' →
  Lies π S d (fun l => c * y l + y' l + e) ∧ ∀ ρ : R →+* R', (∀ l, ρ (π.x l) = π'.x l) → Lies π' S d fun l => ρ (y l)

/-- **A value that is known to `j` is read at `j`:** the points with `p_j` for the slot share the sum of the pieces of the sets without `j`. -/
def KnownAt : Prop := ∀ (H R : Type) [Fintype H] [CommRing R] (π : Points H R) (f : ℕ) (j : H) (p : Sets H f → R),
  π.Shares (π.x j) Set.univ f (π.point (π.x j) p) (∑ U : Sets H f with j ∉ U.1, p U)

/-- **Points of a smaller ring, times a factor** (the rule on rings in accounts of `proofs/frazil-robust.md`). Let `ρ` map `R` onto `R'` and keep points, and let `c` kill its kernel, as `2^(n - m)` does for
the reduction from `2^n` to `2^m`. If the images of `y` lie on one polynomial, then so do the products `c y`. -/
def Scaled : Prop := ∀ (H R R' : Type) [CommRing R] [CommRing R'] (π : Points H R) (π' : Points H R') (ρ : R →+* R') (c : R),
  Surjective ρ → (∀ l, ρ (π.x l) = π'.x l) → (∀ z, ρ z = 0 → c * z = 0) →
  ∀ (S : Set H) (d : ℕ) (y : H → R), Lies π' S d (fun l => ρ (y l)) → Lies π S d fun l => c * y l

/-- **Values that fit are true.** Let `2f + 1` or more holders give values on a polynomial `g` of degree `f`, and let those outside `C`
give values of `g₀`, of degree `f` too. Then `g = g₀`. -/
def FitTrue : Prop := ∀ (H R : Type) [CommRing R] (π : Points H R) (f : ℕ) (C T : Finset H) (g g₀ : R[X]), #C ≤ f → 2 * f + 1 ≤ #T →
  g.natDegree ≤ f → g₀.natDegree ≤ f → (∀ l ∈ T \ C, g.eval (π.x l) = g₀.eval (π.x l)) → g = g₀

/-- **Counts among `3f + 1`.** Two sets of `2f + 1` or more share `f + 1` holders, so an honest one. Two sets of `2f + 1 - |C|` or more honest
holders meet. -/
def TwoSets : Prop := ∀ (H : Type) [Fintype H] (f : ℕ) (C A B : Finset H), Fintype.card H = 3 * f + 1 → #C ≤ f →
  (2 * f + 1 ≤ #A → 2 * f + 1 ≤ #B → f + 1 ≤ #(A ∩ B) ∧ ∃ j ∈ A ∩ B, j ∉ C) ∧
  (Disjoint A C → Disjoint B C → 2 * f + 1 ≤ #A + #C → 2 * f + 1 ≤ #B + #C → ¬ Disjoint A B)

end RobustTools
