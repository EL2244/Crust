import OutsideTables.Statement.Steps
import SeedEngine.Statement.Points

/-! # Frazil for outside signers, on messages: rings, points and rows

After a pass each helper holds points of degree `h` of the outputs of a batch, of the key and of the lock keys. A value and the points of the `h` helpers `C⁺` fix all
points, and the adversary names those of `C⁺`. This file defines the rings, the values that are handed over, the points of a helper and its rows.

Values of one field and one degree that belong to one enrolment, one attempt or one group of `κ` kits form one vector, with one set of senders. A bundle that is
not full keeps all slots and senders, with zeros in the empty slots. The file proofs/outside-serac.md gives it fewer slots and senders, and lets the profile name senders for each
bundle. These forms are not covered. `g₀Γ` and its product are handed on 256 places, where specs/frazil.md has 128, and the linear map between the two is left
out. So the rows 7; 2, 13; 4, 19; 6 and 25; 8 of Table 2 of proofs/outside-tables.md, where `κ` does not divide 256, are covered with a full last bundle and not
as that file prices them. The rows ask `2h + κ ≤ M`. Kit `i` and coefficient `i` of `û` lie in the slot `i mod κ`. Points of bits lie in `K`. The protocol of
that file is the case in which the named ones lie in a smaller field. -/
noncomputable section
namespace OutsideTables.Wire
open Common Common.Negacyclic SeedEngine Finset Function Classical
open MoulinTables (Name Item Position Split Row Short Fp)

/-- The points of the helpers and the slots in one ring of scalars. -/
structure Grid (H σ F : Type) [CommRing F] where (pts : Points H F) (slots : Points σ F)
namespace Grid
variable {H σ F V : Type} [CommRing F] [AddCommGroup V] [Module F V] (G : Grid H σ F)
def Apart : Prop := ∀ s, G.pts.Slot (G.slots.x s)
/-- The point of `a` on the polynomial of degree at most `#B` with the value `v` at the slot `s` and the points `y` on `B`. -/
def fill (s : σ) (B : Finset H) (v : V) (y : H → V) (a : H) : V :=
  G.pts.fill (G.slots.x s) B 1 0 a • v + ∑ l ∈ B, G.pts.fill (G.slots.x s) B 0 (Pi.single l 1) a • y l
/-- `∑ I_s(a) v_s` over the slots `U`. -/
def pack (U : Finset σ) (a : H) (v : σ → V) : V := ∑ s ∈ U, G.slots.weight (G.pts.x a) U s • v s
/-- `∑ L_(a,s) r_a` over the senders `O` outside `E`. -/
def weigh (O E : Finset H) (r : H → V) (s : σ) : V := ∑ a ∈ O \ E, G.pts.weight (G.slots.x s) O a • r a
end Grid

/-- The vectors that are handed over: `s₁`, `(g₀Γ, λ)`, `λ'` and `λ g₀Γ` at enrolment, `û` and `λ û` for an attempt, and wires and products of kits, modulo `P` and in `K`. -/
inductive Kind | key | keyP | key2 | keyProd | second | secondProd | wiresP | wires2 | prodP | prod2
instance : Fintype Kind := Fintype.ofEquiv _ (proxy_equiv% Kind)
/-- What a vector belongs to: the enrolment of a set `S`, an attempt, or the kits `κ t` to `κ t + κ - 1` of a batch. -/
inductive Home (p : Profile) | enrol (S : Finset p.Holder) | attempt (a : Name) | kits (b t : ℕ)
def Kind.group : Kind → Fin 3 | key | keyP | key2 | keyProd => 0 | second | secondProd => 1 | _ => 2
def Home.group {p : Profile} : Home p → Fin 3 | enrol _ => 0 | attempt _ => 1 | kits .. => 2
/-- The degree, in units of `h`. -/
def Kind.degree : Kind → ℕ | keyProd | secondProd | prodP | prod2 => 2 | _ => 1

abbrev Narrow := ZMod (2 ^ 16)
/-- The rings of a profile. `K` is the check field for bits, `L` is `P₄`, `Tok` is `F_P^6` and holds the tokens `κ^P`, the number `κ` counts the slots, and `G₁` and `G₂` hold the points of the two parts of a nonce. -/
structure Rings (p : Profile) where
  (K L Tok G₁ G₂ : Type) (κ : ℕ)
  [fieldK : Field K] [finK : Fintype K] [two : CharP K 2] [fieldL : Field L] [finL : Fintype L] [alg : Algebra Fp L]
  [groupT : AddCommGroup Tok] [finT : Fintype Tok] [modT : Module Fp Tok] [ring₁ : CommRing G₁] [ring₂ : CommRing G₂] [slots : NeZero κ]
  (gridQ : Grid p.Helper (Fin κ) Fq) (gridP : Grid p.Helper (Fin κ) Fp) (gridK : Grid p.Helper (Fin κ) K)
  (grid₁ : Grid p.Helper (Fin κ) G₁) (grid₂ : Grid p.Helper (Fin κ) G₂) (pr₁ : G₁ →+ Short) (pr₂ : G₂ →+ Narrow)
  /-- The product `∘`. -/
  circ : L × L →ₗ[Fp] L →ₗ[Fp] Tok
  senders : Home p → Kind → Finset p.Helper
attribute [instance] Rings.fieldK Rings.finK Rings.two Rings.fieldL Rings.finL Rings.alg Rings.groupT Rings.finT Rings.modT Rings.ring₁ Rings.ring₂
  Rings.slots

variable {p : Profile} (R : Rings p)
abbrev Slot := Fin R.κ
/-- A screen and the factors of each place, modulo `P` and in `K`. The factor at `false` is `f⁰`. -/
abbrev GuardP := R.L × (p.Place → R.L × R.L)
abbrev Guard2 := R.K × (p.Place → Bool → R.K)
/-- The values of a vector in one slot. Entry `t` of `û` in slot `s` is the coefficient `κ t + s`. -/
abbrev Kind.Val : Kind → Type
  | key => Vec 5 Fq | keyP => (Fin 256 → Fp) × R.L | key2 => R.K | keyProd | secondProd => Fin 256 → R.L | second => Fin 256 → Fp
  | wiresP => Fp × GuardP R | wires2 => Guard2 R | prodP => R.L × (p.Place → R.Tok) | prod2 => (Fin 128 → R.K) × (p.Place → Bool → R.K)
abbrev Kind.F : Kind → Type | key => Fq | key2 | wires2 | prod2 => R.K | _ => Fp
instance (k : Kind) : CommRing (k.F R) := match k with
  | .key | .keyP | .key2 | .keyProd | .second | .secondProd | .wiresP | .wires2 | .prodP | .prod2 => inferInstance
instance (k : Kind) : AddCommGroup (k.Val R) := match k with
  | .key | .keyP | .key2 | .keyProd | .second | .secondProd | .wiresP | .wires2 | .prodP | .prod2 => inferInstance
instance (k : Kind) : Fintype (k.Val R) := match k with
  | .key | .keyP | .key2 | .keyProd | .second | .secondProd | .wiresP | .wires2 | .prodP | .prod2 => inferInstance
instance (k : Kind) : Module (k.F R) (k.Val R) := match k with
  | .key | .keyP | .key2 | .keyProd | .second | .secondProd | .wiresP | .wires2 | .prodP | .prod2 => inferInstance
def Kind.grid : (k : Kind) → Grid p.Helper (Slot R) (k.F R)
  | key => R.gridQ | key2 | wires2 | prod2 => R.gridK | keyP | keyProd | second | secondProd | wiresP | prodP => R.gridP
/-- Enrolment hands bundles of one, from the first slot. -/
def Kind.slots (k : Kind) : Finset (Slot R) := if k.group = 0 then {0} else univ

/-- The premises on the rings, with the errors `ε` and `ε'`. The rings of proofs/outside-tables.md meet them at `ε = 2^-256` and `ε' = P^-4`. The first one asks `2h + κ ≤ M`. -/
structure Rings.Ok (ε ε' : ℝ) : Prop where
  senders : ∀ z k, k.degree * p.h + #(k.slots R) ≤ #(R.senders z k)
  apart : R.gridQ.Apart ∧ R.gridP.Apart ∧ R.gridK.Apart ∧ R.grid₁.Apart ∧ R.grid₂.Apart
  /-- `pr` reduces an integer. -/
  one : R.pr₁ 1 = 1 ∧ R.pr₂ 1 = 1
  up : Injective (algebraMap Fp R.L)
  /-- `f ∘ y` is uniform for a uniform `f` and `y ≠ 0`. -/
  circ : ∀ y ≠ 0, Surjective (R.circ · y)
  large : 1 / (Fintype.card R.K : ℝ) ≤ ε ∧ 1 / (Fintype.card R.Tok : ℝ) ≤ ε ∧ 1 / 2 ^ 256 ≤ ε ∧ 1 / (Fintype.card R.L : ℝ) ≤ ε'

/-- The key and the lock keys `(λ, λ')`, which lie in all slots. -/
structure KeyPart where (s₁ : Vec 5 Fq := 0) (gram : Fin 256 → Fp := 0) (lock : Slot R → R.L × R.K := 0)
/-- The points that one helper holds, or the true values. A kit has `r̂`, screens, factors and verdict bits. -/
structure Mine extends KeyPart R where
  (x₁ : Name → Vec 5 R.G₁ := 0) (x₂ : Name → Vec 6 R.G₂ := 0) (second : Name → Fin 256 → Fp := 0)
  (wiresP : Name → Fp × GuardP R := 0) (wires2 : Name → Guard2 R := 0) (bit : Name → Fin 128 → R.K := 0)
/-- What the adversary names for a batch: the points of `C⁺`, the slot of each nonce, the moves of the centres of the noise (zero in proofs/outside-tables.md), and the known parts of
the tokens and seeds of honest keepers, which sum their streams with corrupt signers. -/
structure Named where
  points : p.Helper → Mine R := fun _ => {}
  slot : Name → Slot R := 0
  move : Name → p.Helper → Vec 5 ℝ × Vec 6 ℝ := 0
  (token : Name → p.Helper → R.Tok × (Bool → R.K) := 0) (seed : Name → p.Helper → Word := 0)
/-- One value for each vector. -/
abbrev Rows := (k : Kind) → k.Val R
/-- One value for each vector and slot. -/
abbrev Held := (k : Kind) → Slot R → k.Val R
/-- The streams `r_aj` of the vectors of one home. -/
abbrev Streams := (k : Kind) → p.Helper → p.Holder → k.Val R

variable {R}
/-- The slot of a coefficient of `û`, or of the kit with this index. -/
def slotOf (i : ℕ) : Slot R := .ofNat R.κ i
namespace Mine
variable (m : Mine R)
/-- The points of `a`, from the values `m` and the points `y` of `C⁺`. -/
def fill (C' : Finset p.Helper) (slot : Name → Slot R) (y : p.Helper → Mine R) (a : p.Helper) : Mine R where
  s₁ := R.gridQ.fill 0 C' m.s₁ (y · |>.s₁) a
  gram := R.gridP.fill 0 C' m.gram (y · |>.gram) a
  lock s := (R.gridP.fill s C' (m.lock s).1 (fun l => ((y l).lock s).1) a, R.gridK.fill s C' (m.lock s).2 (fun l => ((y l).lock s).2) a)
  x₁ n := R.grid₁.fill (slot n) C' (m.x₁ n) (y · |>.x₁ n) a
  x₂ n := R.grid₂.fill (slot n) C' (m.x₂ n) (y · |>.x₂ n) a
  second n i := R.gridP.fill (slotOf i) C' (m.second n i) (y · |>.second n i) a
  wiresP n := R.gridP.fill (slotOf n.unpair.2) C' (m.wiresP n) (y · |>.wiresP n) a
  wires2 n := R.gridK.fill (slotOf n.unpair.2) C' (m.wires2 n) (y · |>.wires2 n) a
  bit n := R.gridK.fill (slotOf n.unpair.2) C' (m.bit n) (y · |>.bit n) a
/-- The vectors of a home, slot by slot, in a batch of `kits` kits. Products are formed here. A missing value counts as zero. -/
def vectors (kits : ℕ) (z : Home p) : Held R := fun k s =>
  let lock := m.lock s
  let u (t : Fin 256) : Fp := match z with
    | .attempt a => if h : R.κ * t + s < 256 then m.second a ⟨_, h⟩ else 0
    | _ => 0
  let w : (Fp × GuardP R) × Guard2 R × (Fin 128 → R.K) := match z with
    | .kits b t => let i := R.κ * t + s; if i < kits then (m.wiresP (nameOf b i), m.wires2 (nameOf b i), m.bit (nameOf b i)) else 0
    | _ => 0
  match k with
  | .key => m.s₁ | .keyP => (m.gram, lock.1) | .key2 => lock.2 | .keyProd => fun i => m.gram i • lock.1
  | .second => u | .secondProd => fun t => u t • lock.1 | .wiresP => w.1 | .wires2 => w.2.1
  | .prodP => (w.1.1 • lock.1, fun i => R.circ (w.1.2.2 i) w.1.2.1)
  | .prod2 => (fun j => lock.2 * w.2.2 j, fun i b => w.2.1.2 i b * (w.2.1.1 + if b then 0 else lock.2))
/-- The first sum in the rows of `a`. -/
def packed (kits : ℕ) (z : Home p) (a : p.Helper) : Rows R := fun k => (k.grid R).pack (k.slots R) a (m.vectors kits z k)
/-- The rows of `a` toward the signers `S`. A vector that `a` does not send is zero. -/
def rows (kits : ℕ) (z : Home p) (a : p.Helper) (S : Finset p.Holder) (r : Streams R) : Rows R := fun k =>
  if k.group = z.group ∧ a ∈ R.senders z k then m.packed kits z a k - ∑ j ∈ S, r k a j else 0
/-- The shares `pr(L_a k x(a))` of a maker, at the slot `s` of the nonce. -/
def share₁ (s : Slot R) (n : Name) (a : p.Helper) (i : Fin (5 * 256)) : Short :=
  R.pr₁ (R.grid₁.pts.weight (R.grid₁.slots.x s) (p.wide n) a * Row.three.k₁ * m.x₁ n i)
def share₂ (s : Slot R) (n : Name) (a : p.Helper) (i : Fin (6 * 256)) : Narrow :=
  R.pr₂ (R.grid₂.pts.weight (R.grid₂.slots.x s) (p.narrow n) a * Row.three.k₂ * m.x₂ n i)
/-- The noise `(y_a, y'_a)`, which is zero outside `R₁` and `R₂`. -/
def noise (ν : Named R) (n : Name) (a : p.Helper) : PMF Pair := indep₂
  (fun i => if a ∈ p.wide n then gauss p.dev.1 (q * (m.share₁ (ν.slot n) n a i).val / 2 ^ 17 + (ν.move n a).1 i) else pure 0)
  fun i => if a ∈ p.narrow n then gauss p.dev.2 (q * (m.share₂ (ν.slot n) n a i).val / 2 ^ 16 + (ν.move n a).2 i) else pure 0
end Mine
/-- The same shares, in the form that the ideal Commit reads. -/
def Named.split (ν : Named R) (C' : Finset p.Helper) (n : Name) : Split p.helpers :=
  let s := ν.slot n; let zero := Mine.fill {} C' ν.slot ν.points
  { unit₁ a _ := R.pr₁ (R.grid₁.pts.weight (R.grid₁.slots.x s) (p.wide n) a * R.grid₁.pts.phi (R.grid₁.slots.x s) C' (R.grid₁.pts.x a))
    unit₂ a _ := R.pr₂ (R.grid₂.pts.weight (R.grid₂.slots.x s) (p.narrow n) a * R.grid₂.pts.phi (R.grid₂.slots.x s) C' (R.grid₂.pts.x a))
    base₁ a := (zero a).share₁ s n a, base₂ a := (zero a).share₂ s n a, move₁ a := (ν.move n a).1, move₂ a := (ν.move n a).2 }

end OutsideTables.Wire
