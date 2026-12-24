import SeedEngine.Statement.Sharing
import SeedEngine.Statement.Check

/-! # The engine on seeds: from wires to rows

A *row* says that a form on wires equals the reply of its place. It lies in a check ring. This file joins the steps from seeds
to rows: wires are shared and their values lie in the subring `W` of their kind, a row is zero exactly if the reply is true,
the steps of the check act alike on points and on values, and the weights of rows may be drawn by pairs or by groups. It follows `proofs/seed-engine.md`, the
paragraph on values in section 5 and layout (a) in section 6. -/
noncomputable section
namespace SeedEngine
open Finset Function Classical Common
open scoped ENNReal

/-! ## Wires and rows -/

/-- The points and the value of a wire in the slot `s`. A source sums pieces over a family of sets: all sets for a drawn value,
sets without `i` for a value known to `i`, and one set for a value of this set. Replies and public constants are wires, and so
are sums and images under public maps. A carried or lasting wire is given as a sharing with its value in `W`. -/
inductive Kind.Holds {H σ : Type} [Fintype H] (f : ℕ) (s : σ) : (k : Kind H σ) → (H → k.P) → k.P → Prop
  | source (k : Kind H σ) (F : Finset (Sets H f)) (p : Sets H f → k.V) :
      Holds f s k (k.pts.point (k.slot s) fun U => if U ∈ F then k.up (p U) else 0) (∑ U ∈ F, k.up (p U))
  | reply (k : Kind H σ) (e : k.V) : Holds f s k (fun _ => k.up e) (k.up e)
  | constant (k : Kind H σ) (c : k.P) : c ∈ k.W → Holds f s k (fun _ => c) c
  | given (k : Kind H σ) (y : H → k.P) (v : k.P) : k.pts.Shares (k.slot s) Set.univ f y v → v ∈ k.W → Holds f s k y v
  | add {k : Kind H σ} {y y' : H → k.P} {v v' : k.P} : Holds f s k y v → Holds f s k y' v' →
      Holds f s k (fun j => y j + y' j) (v + v')
  | map {k k' : Kind H σ} (h : k.Map k') {y : H → k.P} {v : k.P} : Holds f s k y v →
      Holds f s k' (fun j => h.map (y j)) (h.map v)

/-- **Wires.** The points of a wire share its value with degree `f`, and the value lies in `W`. -/
def Wires : Prop := ∀ (H σ : Type) [Fintype H] (f : ℕ) (s : σ) (k : Kind H σ) (y : H → k.P) (v : k.P), Kind.Holds f s k y v →
  k.pts.Shares (k.slot s) Set.univ f y v ∧ v ∈ k.W

/-- The factor `c` *tests* the values of a kind in the ring `Λ`. It is 1 for bits, residues and whole values, and `2⁴⁻ⁿ` for
values modulo `2ⁿ`. `Witness.Rows` shows this for each row of the table of rings. -/
def Kind.Tests {H σ : Type} (k : Kind H σ) {Λ : Type} [CommRing Λ] (φ : k.P →+* Λ) (c : Λ) : Prop :=
  ∀ w ∈ k.W, c * φ w = 0 ↔ k.pr w = 0

/-- **A row is zero exactly if the reply is true.** Take a form on wires, with masks among its linear parts, and a panel as in
`OneValue`. The row with its factor is zero exactly if the reply `e` is the sum of the terms of the panel. -/
def RowTrue : Prop := ∀ (H σ T U Λ : Type) [Fintype H] [Fintype T] [Fintype U] [CommRing Λ] (k : Kind H σ) (φ : k.P →+* Λ) (c : Λ),
  k.Tests φ c → ∀ (f : ℕ) (P : Finset H) (s : T → σ) (x y : T → H → k.P) (x₀ y₀ : T → k.P) (s' : U → σ) (w : U → H → k.P)
    (w₀ : U → k.P) (e : k.V), (∀ t, Kind.Holds f (s t) k (x t) (x₀ t)) → (∀ t, Kind.Holds f (s t) k (y t) (y₀ t)) →
    (∀ u, Kind.Holds f (s' u) k (w u) (w₀ u)) → (2 * f + 1 ≤ #P ∨ (IsEmpty T ∧ f + 1 ≤ #P)) →
      (c * φ (∑ t, x₀ t * y₀ t + ∑ u, w₀ u - k.up e) = 0 ↔
        e = ∑ j ∈ P, k.pr (∑ t, k.pts.weight (k.slot (s t)) P j * (x t j * y t j) +
          ∑ u, k.pts.weight (k.slot (s' u)) P j * w u j))

/-- **A wire of bits holds a bit.** In a kind with two values that the factor 1 tests, each value of a wire is 0 or 1 in the
check ring, as `pr` reads it. So a number in bits needs no proof of its range. -/
def BitWires : Prop := ∀ (H σ Λ : Type) [CommRing Λ] (k : Kind H σ) (φ : k.P →+* Λ), Fintype.card k.V = 2 → k.Tests φ 1 →
  ∀ w ∈ k.W, φ w = if k.pr w = 0 then 0 else 1

/-! ## The check on points -/

/-- All entries of the claims `c j` share the entries of `c₀` with degree `f`, each in its slot. -/
def Triple.Shared {H σ Λ : Type} [CommRing Λ] (π : Points H Λ) (a : σ → Λ) (M : Set H) (f : ℕ) (c : H → Triple σ Λ)
    (c₀ : Triple σ Λ) : Prop :=
  ∀ s, (∀ i, π.Shares (a s) M f (fun j => (c j).X s i) (c₀.X s i)) ∧ (∀ i, π.Shares (a s) M f (fun j => (c j).Y s i) (c₀.Y s i)) ∧
    π.Shares (a s) M f (fun j => (c j).Z s) (c₀.Z s)

/-- **The check acts alike on points and on values.** Let a claim be shared with degree `f`. The parts of a level are shared with
degree `2f`. If the kept values are shared with degree `f` in the slot `s₀`, the claim after the levels is shared with degree
`f`, and so is each part of a tested wire. -/
def LevelShares : Prop := ∀ (H σ Λ : Type) [CommRing Λ] (π : Points H Λ) (a : σ → Λ) (M : Set H) (f : ℕ) (ν : ℕ → Λ) (s₀ : σ)
  (c : H → Triple σ Λ) (c₀ : Triple σ Λ), Triple.Shared π a M f c c₀ →
    (∀ b B z s, π.Shares (a s) M (2 * f) (fun j => (c j).part ν b B z s) (c₀.part ν b B z s)) ∧
    ∀ (bs : List ℕ) (g : H → ℕ → ℕ → Λ) (g₀ : ℕ → ℕ → Λ) (z : ℕ → Λ), (∀ l m, π.Shares (a s₀) M f (fun j => g j l m) (g₀ l m)) →
      let d (j : H) := Triple.levels ν s₀ bs (c j) fun l => (g j l, z l)
      let d₀ := Triple.levels ν s₀ bs c₀ fun l => (g₀ l, z l)
      Triple.Shared π a M f d d₀ ∧ ∀ x i s, π.Shares (a s) M f (fun j => (d j).tested x i s) (d₀.tested x i s)

/-- Each kept value that a level reads is the true one. -/
def Triple.Kept {σ Λ : Type} [CommRing Λ] [Fintype σ] (ν : ℕ → Λ) (s₀ : σ) :
    (bs : List ℕ) → Triple σ Λ → (ℕ → (ℕ → Λ) × Λ) → Prop
  | [], _, _ => True
  | b :: bs, c, step => (∀ m ∈ Ico 1 (2 * b - 1), (step 0).1 m = ∑ s, c.part ν b bs.prod (ν m) s) ∧
      Kept ν s₀ bs (c.next ν b bs.prod s₀ (step 0).1 (step 0).2) fun i => step (i + 1)

/-- **True values pass.** For a true claim, true kept values and true replies at Open, all tested wires are zero on all coins. -/
def TruePasses : Prop := ∀ (σ Λ : Type) [Fintype σ] [CommRing Λ] (ν : ℕ → Λ), Nodes ν → ∀ (s₀ : σ) (bs : List ℕ),
  (∀ b ∈ bs, 1 ≤ b ∧ b ≤ 8) → ∀ (c : Triple σ Λ) (step : ℕ → (ℕ → Λ) × Λ), c.error bs.prod = 0 → c.Kept ν s₀ bs step →
    ∀ i, ∑ s, (Triple.levels ν s₀ bs c step).tested (fun s => (Triple.levels ν s₀ bs c step).X s 0) i s = 0

/-! ## Weights by pairs and by groups -/
section Weigh
variable {Λ A B R : Type} [CommRing Λ] (group : R → A × Option B) (scale : R → Λ)

/-- The weight of a row. Its *group* is a pair `(a, b)` with the weight `α_a α'_b`, or an index `a` alone with the weight
`α_a`. A fixed `scale` joins it, such as an element of a basis. -/
def weigh (α : (A → Λ) × (B → Λ)) (p : R) : Λ := α.1 (group p).1 * ((group p).2.map α.2).getD 1 * scale p

/-- A false row makes its group false. -/
def Separates [Fintype R] (row : R → Λ) : Prop :=
  ∀ a, ∑ p with group p = a, scale p * row p = 0 → ∀ p, group p = a → row p = 0
end Weigh

/-- **Weights by groups.** If a row is false and false rows make their groups false, the weighted sum is zero with chance at most
`2 / k`, and at most `1 / k` if each group has one uniform weight. -/
def Groups : Prop := ∀ (Λ A B R : Type) [CommRing Λ] [IsLocalRing Λ] [Fintype Λ] [Fintype A] [Fintype B] [Fintype R]
  (group : R → A × Option B) (scale row : R → Λ), row ≠ 0 → Separates group scale row →
    let chance := mean (unif ((A → Λ) × (B → Λ))) fun α => ind (∑ p, weigh group scale α p * row p = 0)
    chance ≤ 2 / residues Λ ∧ ((∀ p, (group p).2 = none) → chance ≤ 1 / residues Λ)

/-- **Lanes along a basis.** Let `θ` be independent over a ring `V` of values. A row in a *lane* `l` has its value in `V` and the
scale `θ l`, and a row in no lane has the scale 1. If two rows of one group always have two lanes, false rows make their groups
false. With no lane this is one group for each row. -/
def Lanes : Prop := ∀ (V Λ L A B R : Type) [CommRing V] [CommRing Λ] [Algebra V Λ] [Fintype R] (θ : L → Λ),
  LinearIndependent V θ → ∀ (group : R → A × Option B) (lane : R → Option L) (row : R → Λ),
    (∀ p p', p ≠ p' → group p = group p' → ∃ l l', lane p = some l ∧ lane p' = some l' ∧ l ≠ l') →
    (∀ p, lane p ≠ none → row p ∈ (algebraMap V Λ).range) → Separates group (fun p => ((lane p).map θ).getD 1) row

end SeedEngine
