import SeedEngine.Statement.Points
import Common.Tools.Mean

/-! # The engine on seeds: sharing from seeds, and one value for each sum of products

Facts on points from section 5 of `proofs/seed-engine.md`, for any `f`, any commutative ring with points and any slot. The last two claims are the
algebra of a lifted bit and of the map `γ`. Nothing here is a premise. -/
noncomputable section
namespace SeedEngine
open Finset Function Classical Common
open scoped Polynomial

/-- **A value from seeds is shared.** All points lie on one polynomial of degree at most `f`, with the sum of the pieces at the
slot. -/
def OnePolynomial : Prop := ∀ (H R : Type) [Fintype H] [CommRing R] (π : Points H R) (f : ℕ) (a : R), π.Slot a →
  ∀ p : Sets H f → R, π.Shares a Set.univ f (π.point a p) (∑ U, p U)

/-- **What a holder reads.** The point of `j`, and a value that is known to `j`, read only pieces of sets without `j`. So the
points of the members of a set `B` do not read the piece of `B`. -/
def ReadsOwn : Prop := ∀ (H R : Type) [Fintype H] [CommRing R] (π : Points H R) (f : ℕ) (a : R) (j : H)
  (p p' : Sets H f → R), (∀ U : Sets H f, j ∉ U.1 → p U = p' U) →
    π.point a p j = π.point a p' j ∧ without j p = without j p'

/-- **One piece hides a value.** Fix all pieces but that of `B`. Over a uniform piece of `B`, what `pr` reads of the value is
uniform, also beside the points of all members of `B`. -/
def OnePiece : Prop := ∀ (H σ : Type) [Fintype H] (k : Kind H σ) (f : ℕ) (s : σ) (B : Sets H f) (p : Sets H f → k.V),
  (unif k.V).map (fun z => (k.pr (∑ U, k.up (update p B z U)),
      fun l : B.1 => k.pts.point (k.slot s) (fun U => k.up (update p B z U)) l)) =
    (unif k.V).map fun v => (v, fun l : B.1 => k.pts.point (k.slot s) (fun U => k.up (p U)) l)

/-- **Sums, constants and public maps keep a sharing, and products add degrees.** -/
def Linear : Prop := ∀ (H σ : Type) (k k' : Kind H σ) (s : σ) (S : Set H) (d d' : ℕ) (y y' : H → k.P) (v v' c : k.P),
  k.pts.Shares (k.slot s) S d y v → k.pts.Shares (k.slot s) S d' y' v' →
    k.pts.Shares (k.slot s) S d (fun _ => c) c ∧
    k.pts.Shares (k.slot s) S (max d d') (fun j => y j + y' j) (v + v') ∧
    k.pts.Shares (k.slot s) S (d + d') (fun j => y j * y' j) (v * v') ∧
    ∀ h : k.Map k', k'.pts.Shares (k'.slot s) S d (fun j => h.map (y j)) (h.map v)

/-- **The weights interpolate** over a panel that exceeds the degree. -/
def Interpolates : Prop := ∀ (H R : Type) [CommRing R] (π : Points H R) (a : R) (P : Finset H) (d : ℕ) (y : H → R) (v : R),
  d < #P → π.Shares a P d y v → ∑ j ∈ P, π.weight a P j * y j = v

/-- **A value and `f` points fix all points,** and any value and any `f` points extend to a sharing. -/
def Fills : Prop := ∀ (H R : Type) [CommRing R] (π : Points H R) (a : R), π.Slot a → ∀ (B : Finset H) (v : R) (y : H → R),
  π.Shares a Set.univ #B (π.fill a B v y) v ∧ (∀ l ∈ B, π.fill a B v y l = y l) ∧
  ∀ S : Set H, ↑B ⊆ S → π.Shares a S #B y v → ∀ j ∈ S, y j = π.fill a B v y j

/-- **One value from each sender for a sum of products.** Let `x t` and `y t` be shared factors, and let `w u` be shared linear
parts, masks among them, each in a slot of its own choice. The terms of a panel of `2f + 1` or more, or of `f + 1` or more if
there is no product, sum to what `pr` reads of the form. For bits a term is one bit. -/
def OneValue : Prop := ∀ (H σ T U : Type) [Fintype T] [Fintype U] (k : Kind H σ) (f : ℕ) (P : Finset H)
  (s : T → σ) (x y : T → H → k.P) (x₀ y₀ : T → k.P) (s' : U → σ) (w : U → H → k.P) (w₀ : U → k.P),
  (∀ t, k.pts.Shares (k.slot (s t)) P f (x t) (x₀ t)) → (∀ t, k.pts.Shares (k.slot (s t)) P f (y t) (y₀ t)) →
  (∀ u, k.pts.Shares (k.slot (s' u)) P f (w u) (w₀ u)) → (2 * f + 1 ≤ #P ∨ (IsEmpty T ∧ f + 1 ≤ #P)) →
    ∑ j ∈ P, k.pr (∑ t, k.pts.weight (k.slot (s t)) P j * (x t j * y t j) + ∑ u, k.pts.weight (k.slot (s' u)) P j * w u j) =
      k.pr (∑ t, x₀ t * y₀ t + ∑ u, w₀ u)

/-- **Honest members.** Among `2f + 1` or more preparers with at most `f` corrupt holders, each seed has an honest holder, and
two preparers are honest if `f ≥ 1`. Each panel of `f + 1` or more has an honest member. -/
def HonestMembers : Prop := ∀ (H : Type) (f : ℕ) (C M : Finset H), #C ≤ f →
  (2 * f + 1 ≤ #M → (∀ U : Sets H f, ∃ j ∈ M, j ∉ U.1 ∧ j ∉ C) ∧ (1 ≤ f → ∃ j ∈ M, ∃ l ∈ M, j ≠ l ∧ j ∉ C ∧ l ∉ C)) ∧
  (f + 1 ≤ #M → ∃ j ∈ M, j ∉ C)

/-- A value modulo `2ⁿ⁺¹`, read modulo 2. -/
def parity {n : ℕ} (x : ZMod (2 ^ (n + 1))) : ZMod 2 := (x.val : ZMod 2)

/-- **The lifted bit.** Modulo `2ⁿ⁺¹`, the pair `(ϱ² + ϱ, ϱ mod 2)` is one to one, its first part is even, and each even value
has an even root `ϱ₀`. For the reply `e = φ - ϱ mod 2` of a place with the bit `φ`, the wire
`e + (1 - 2e)(ϱ - ϱ₀)/(-1 - 2ϱ₀)` is this bit. -/
def Lifted : Prop := ∀ n : ℕ,
  Injective (fun ϱ : ZMod (2 ^ (n + 1)) => (ϱ ^ 2 + ϱ, parity ϱ)) ∧
  (∀ ϱ : ZMod (2 ^ (n + 1)), parity (ϱ ^ 2 + ϱ) = 0) ∧
  (∀ θ : ZMod (2 ^ (n + 1)), parity θ = 0 → ∀ b, ∃ ϱ, ϱ ^ 2 + ϱ = θ ∧ parity ϱ = b) ∧
  ∀ (ϱ ϱ₀ : ZMod (2 ^ (n + 1))) (φ : ZMod 2), parity ϱ₀ = 0 → ϱ₀ ^ 2 + ϱ₀ = ϱ ^ 2 + ϱ →
    IsUnit (-1 - 2 * ϱ₀) ∧
    ((φ - parity ϱ).val : ZMod (2 ^ (n + 1))) + (1 - 2 * (φ - parity ϱ).val) * ((ϱ - ϱ₀) * Ring.inverse (-1 - 2 * ϱ₀)) = φ.val

/-- The weight of bit `i` in `γ(B) = B - ⌊B / 2¹⁰⌋`. -/
def gammaWeight (i : Fin 23) : ℕ := if i.val < 10 then 2 ^ i.val else 2 ^ i.val - 2 ^ (i.val - 10)

/-- **The map `γ`** is a sum of bits with weights that total less than `2²³`, and it maps 23 bits onto `[0, q)`. -/
def Gamma : Prop := ∑ i, gammaWeight i < 2 ^ 23 ∧
  (∀ β : Fin 23 → Bool, ∑ i, gammaWeight i * (β i).toNat =
    (∑ i : Fin 23, 2 ^ i.val * (β i).toNat) - (∑ i : Fin 23, 2 ^ i.val * (β i).toNat) / 2 ^ 10) ∧
  (∀ β : Fin 23 → Bool, ∑ i, gammaWeight i * (β i).toNat < 8380417) ∧
  ∀ x < 8380417, ∃ β : Fin 23 → Bool, ∑ i, gammaWeight i * (β i).toNat = x

end SeedEngine
