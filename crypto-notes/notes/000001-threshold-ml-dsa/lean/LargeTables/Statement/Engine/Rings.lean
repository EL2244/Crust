import SeedEngine.Statement.Check
import SeedEngine.Statement.Spare

/-! # The engine for large groups: rings, lanes and shapes

This file follows section 1 of proofs/seed-engine-large.md. Values lie in the integers modulo some number, and points in a free algebra over them, such as a Galois
ring. A point holds several values in *lanes*, and a polynomial holds a point in each of several *slots*. This file holds these rings, the ring
of the check with its trace map, and the shapes of wires. -/
noncomputable section
namespace LargeTables
open Finset Function Classical SeedEngine
open scoped Polynomial TensorProduct

/-- Values modulo N, and points with lanes, for holders H and slots σ. The map tr is any linear form with dual bases. In proofs/seed-engine-large.md it is the trace. -/
structure Ring (H σ : Type) where
  N : ℕ
  [pos : NeZero N]
  P : Type
  [ring : CommRing P] [fin : Fintype P] [alg : Algebra (ZMod N) P]
  pts : Points H P
  slots : Slots pts σ
  w : ℕ
  (basis dual : Module.Basis (Fin w) (ZMod N) P)
  tr : P →ₗ[ZMod N] ZMod N
  pairs : ∀ t u, tr (basis t * dual u) = if t = u then 1 else 0
  Lane : Type
  [lanes : Fintype Lane]
  inn : (Lane → ZMod N) →ₗ[ZMod N] P
  out : P →ₗ[ZMod N] Lane → ZMod N
  out_mul : ∀ x y, out (inn x * inn y) = x * y
  inn_one : inn 1 = 1
attribute [instance] Ring.pos Ring.ring Ring.fin Ring.alg Ring.lanes

namespace Ring
variable {H σ : Type} (k : Ring H σ)
/-- The values. -/
abbrev A := ZMod k.N
/-- The element θ_b with tr(θ_b y) = out_b(y). -/
def lane (b : k.Lane) : k.P := ∑ t, k.out (k.basis t) b • k.dual t
/-- The points of the holders in S lie on a polynomial of degree at most d. -/
def Fits (S : Finset H) (d : ℕ) (y : H → k.P) : Prop := ∃ g : k.P[X], g.natDegree ≤ d ∧ ∀ j ∈ S, g.eval (k.pts.x j) = y j
/-- The value at z of the polynomial of degree under #S through the points of S. -/
def extend (S : Finset H) (y : H → k.P) (z : k.P) : k.P := ∑ j ∈ S, k.pts.weight z S j * y j
/-- The point of j on the polynomial of degree under #U + #B with the values m at the slots in U and the points y on B. -/
def fill (U : Finset σ) (B : Finset H) (m : σ → k.P) (y : H → k.P) (j : H) : k.P :=
  lagrange (Sum.elim k.slots.a k.pts.x) (U.disjSum B) (Sum.elim m y) (k.pts.x j)

/-- An additive map of points into another ring that commutes with points and slots, such as a reduction modulo a power of 2. -/
structure Map (k k' : Ring H σ) where
  map : k.P →+ k'.P
  point : ∀ j y, map (k.pts.x j * y) = k'.pts.x j * map y
  slot : ∀ s y, map (k.slots.a s * y) = k'.slots.a s * map y

/-- The reduction modulo 2 from a ring of values modulo 2^n to the ring of bits. It keeps points, slots and lanes. -/
structure Down (k k' : Ring H σ) where
  n : ℕ
  size : k.N = 2 ^ n ∧ 1 ≤ n ∧ k'.N = 2
  red : k.P →+* k'.P
  point : ∀ j, red (k.pts.x j) = k'.pts.x j
  slot : ∀ s, red (k.slots.a s) = k'.slots.a s
  lane : k.Lane ≃ k'.Lane
  out : ∀ y b, k'.out (red y) (lane b) = (k.out y b).val
  inn : ∀ x, red (k.inn x) = k'.inn fun b => (x (lane.symm b)).val

/-- The shape of a wire: the slots in which it has values, and the rows of its domain. A packed wire uses all slots, and a single wire one. A row
that is not needed is zero. -/
structure Shape where
  used : Finset σ
  guards : σ × Fin k.w → σ → k.P
variable {k}
/-- The degree: f' = f + κ - 1 for a packed wire, and f for a single one. -/
def Shape.deg (h : k.Shape) (f : ℕ) : ℕ := f + #h.used - 1
/-- The value of one row of a domain. -/
def guarded [Fintype σ] (θ m : σ → k.P) : k.A := ∑ s, k.tr (θ s * m s)
/-- The domain: values that are zero off the slots in use and meet all rows. -/
def Shape.domain [Fintype σ] (h : k.Shape) : AddSubgroup (σ → k.P) where
  carrier := {m | (∀ s ∉ h.used, m s = 0) ∧ ∀ i, guarded (h.guards i) m = 0}
  zero_mem' := ⟨fun _ _ => rfl, fun _ => by simp [guarded]⟩
  add_mem' a b := ⟨fun s hs => by simp [a.1 s hs, b.1 s hs], fun i => by
    have := a.2 i; have := b.2 i; simp_all [guarded, mul_add, sum_add_distrib]⟩
  neg_mem' a := ⟨fun s hs => by simp [a.1 s hs], fun i => by have := a.2 i; simp_all [guarded]⟩
/-- The values of the polynomial through the points of S, at the slots in use. -/
def Shape.values (h : k.Shape) (S : Finset H) (y : H → k.P) : σ → k.P := fun s => if s ∈ h.used then k.extend S y (k.slots.a s) else 0
/-- The domain is the image of in, in each slot. -/
def Shape.Laned [Fintype σ] (h : k.Shape) : Prop := h.used = univ ∧ ∀ m, m ∈ h.domain ↔ ∀ s, ∃ x, m s = k.inn x
/-- The domain is equal slots that hold one value. -/
def Shape.Plain [Fintype σ] (h : k.Shape) : Prop := h.used = univ ∧ ∀ m, m ∈ h.domain ↔ ∃ a : k.A, ∀ s, m s = algebraMap k.A k.P a
end Ring

/-- A ring with its check ring Λ: a finite local ring over the points, free over points and values, whose elements that are no units are the multiples
of p. Galois rings (p = 2) and finite fields are such rings. The fields whole and coords are bases over points and over values, and node gives the nodes of
the levels. -/
structure Kind (H σ : Type) extends Ring H σ where
  Λ : Type
  [ringΛ : CommRing Λ] [isLocal : IsLocalRing Λ] [finΛ : Fintype Λ] [algA : Algebra (ZMod N) Λ] [algP : Algebra P Λ]
  [tower : IsScalarTower (ZMod N) P Λ]
  p : ℕ
  small : ∀ x : Λ, ¬ IsUnit x ↔ (p : Λ) ∣ x
  (d ℓ : ℕ)
  whole : Module.Basis (Fin d) P Λ
  coords : Module.Basis (Fin ℓ) (ZMod N) Λ
  node : ℕ → Λ
  nodes : Nodes node
attribute [instance] Kind.ringΛ Kind.isLocal Kind.finΛ Kind.algA Kind.algP Kind.tower

namespace Kind
variable {H σ : Type} (k : Kind H σ)
/-- The ring Λ~ = Λ ⊗ P, in which holders stand at 1 ⊗ x_j. -/
abbrev Wide := k.Λ ⊗[ZMod k.N] k.P
/-- T = id ⊗ tr. -/
def T : k.Wide →ₗ[k.Λ] k.Λ := (TensorProduct.AlgebraTensorModule.rid (ZMod k.N) k.Λ k.Λ).toLinearMap ∘ₗ k.tr.baseChange k.Λ
/-- ε = ∑ b_t ⊗ b_t*. -/
def eps : k.Wide := ∑ t, algebraMap k.P k.Λ (k.basis t) ⊗ₜ k.dual t
/-- A point as an element of Λ~. -/
def right (y : k.P) : k.Wide := 1 ⊗ₜ y
/-- The points of ℓ wires as one element of Λ~. -/
def join (y : Fin k.ℓ → k.P) : k.Wide := ∑ t, k.coords t ⊗ₜ y t
/-- The points of d wires as one whole value. -/
def glue (y : Fin k.d → k.P) : k.Λ := ∑ i, y i • k.whole i
/-- X(z), for the polynomial of degree under b whose value at node m is block m, of length B. -/
def fold (b B : ℕ) (X : ℕ → k.Wide) (z : k.Λ) : ℕ → k.Wide := fun i => ∑ m ∈ range b, lag k.node b m z • X (m * B + i)
end Kind

end LargeTables
