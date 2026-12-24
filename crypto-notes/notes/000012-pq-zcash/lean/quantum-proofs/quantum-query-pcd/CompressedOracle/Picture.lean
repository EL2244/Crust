import QuantumLocator.CellCommutator
import QuantumLocator.BadLabelWeight
/-! The plain and the compressed picture of an oracle with a locator. -/
open Finset Classical Matrix
noncomputable section
namespace QueryPcd
/-- squared norm and norm -/
def nn {I : Type} [Fintype I] (v : I → ℂ) : ℝ := ∑ i, ‖v i‖ ^ 2
def nr {I : Type} [Fintype I] (v : I → ℂ) : ℝ := √(nn v)
/-- the part of v on which E holds -/
def cut {I : Type} (E : I → Prop) (v : I → ℂ) : I → ℂ := fun i => if E i then v i else 0

/-- Oracles f form a group F, with values r f on the cube Cu. The register for c holds one of the labels ch c, one for each
functional of the oracles that vanish on the cube. van J: the oracles that vanish on J. -/
structure Pic (F Cu Y C Pt : Type) [AddCommGroup F] [AddCommGroup Y] [Fintype C] where
  r : F →+ (Cu → Y)
  onto : Function.Surjective r
  ch : C → AddChar F ℂ
  orth : ∀ c c', (∀ g, r g = 0 → ch c g = ch c' g) → c = c'
  compl : ∀ g, g ≠ 0 → r g = 0 → ∑ c, ch c g = 0
  c0 : C
  ch0 : ∀ f, ch c0 f = 1
  van : Finset Pt → AddSubgroup F
  B : C → Finset Cu
  B0 : B c0 = ∅
  Bp : Finset Pt → C → Finset Cu
  R' : Finset Pt → Finset Cu
  sub : ∀ J c, B c ⊆ Bp J c
  Bp_eq : ∀ J c c', (∀ g ∈ van J, r g = 0 → ch c g = ch c' g) → Bp J c = Bp J c'
  loc : ∀ J c c', (∀ g ∈ van J, r g = 0 → ch c g = ch c' g) → ∀ w ∉ Bp J c, ∀ y,
    ∃ p ∈ van J, r p = Pi.single w y ∧ ch c p = ch c' p
  far : ∀ J c c', (∀ g ∈ van J, r g = 0 → ch c g = ch c' g) → ∀ w ∉ R' J, w ∉ B c → w ∉ B c' → ∀ y,
    ∃ p ∈ van J, r p = Pi.single w y ∧ ch c p = ch c' p
  iota : ℕ
  iota_pos : 1 ≤ iota
  n0 : ℕ
  uses : ℕ → C → Prop
  uses0 : uses 0 c0
  uses_mono : ∀ j j' c, j ≤ j' → uses j c → uses j' c
  uses_step : ∀ J j c c', uses j c → (∀ g ∈ van J, r g = 0 → ch c g = ch c' g) → uses (j + #J) c'
  few : ∀ J j c c', uses j c → j + #J ≤ n0 → (∀ g ∈ van J, r g = 0 → ch c g = ch c' g) → #(Bp J c' \ B c') ≤ iota * #J

variable {F Cu Y C Pt ι : Type} [AddCommGroup F] [Fintype F] [AddCommGroup Y] [Fintype Y] [Fintype C] [Fintype Cu] [Fintype ι]
/-- cl p is the cell of the cube point p. The values of a cell, and the contents of all cells with ⊥ = none. -/
abbrev Val (cl : Cu → ι) (Y : Type) (i : ι) : Type := {p // cl p = i} → Y
abbrev DB (cl : Cu → ι) (Y : Type) : Type := ∀ i, Option (Val cl Y i)
/-- basis states: c, the cells, and all other registers -/
abbrev Ix (C : Type) (cl : Cu → ι) (Y M : Type) : Type := C × DB cl Y × M
variable {cl : Cu → ι}
/-- the values on the cube, with ⊥ read as 0 -/
def tab (D : DB cl Y) : Cu → Y := fun p => ((D (cl p)).map (· ⟨p, rfl⟩)).getD 0
def cellOf (cl : Cu → ι) (H : Cu → Y) (i : ι) : Val cl Y i := fun p => H p.1
/-- the filled cells other than a -/
def dom (a : ι) (D : DB cl Y) : Finset ι := univ.filter fun i => i ≠ a ∧ D i ≠ none
/-- |+⟩ - |⊥⟩, and the swap of the two -/
def chi0 (V : Type) [Fintype V] : Option V → ℂ := fun o => o.elim (-1) fun _ => ((√(Fintype.card V))⁻¹ : ℝ)
def sw (V : Type) [Fintype V] : Matrix (Option V) (Option V) ℂ := fun a b => (if a = b then 1 else 0) - chi0 V a * chi0 V b
/-- the swaps on the cells of S -/
def swS (S : Finset ι) : Matrix (DB cl Y) (DB cl Y) ℂ :=
  fun D D' => ∏ i, if i ∈ S then sw _ (D i) (D' i) else if D i = D' i then 1 else 0
/-- swaps controlled on c and the other registers -/
def ctl {M : Type} (S : C → M → Finset ι) : Matrix (Ix C cl Y M) (Ix C cl Y M) ℂ :=
  fun x y => if x.1 = y.1 ∧ x.2.2 = y.2.2 then swS (S x.1 x.2.2) x.2.1 y.2.1 else 0
/-- g is constant, equal to its value at ⊥, outside a set of density η -/
def Thin {V T : Type} [Fintype V] (g : Option V → T) (η : ℝ) : Prop :=
  ∃ Υ : Finset V, (#Υ : ℝ) / Fintype.card V ≤ η ∧ ∀ v ∉ Υ, g (some v) = g none

namespace Pic
variable (π : Pic F Cu Y C Pt) {M M' : Type}
/-- c' - c lies in ⟨J⟩ + ⟨C⟩ -/
def Near (J : Finset Pt) (c c' : C) : Prop := ∀ g ∈ π.van J, π.r g = 0 → π.ch c g = π.ch c' g
/-- A function G of f, with values operators on the other registers, in the plain picture. -/
def hat (G : F → Matrix M' M ℂ) : Matrix (Ix C cl Y M') (Ix C cl Y M) ℂ := fun x y =>
  if x.2.1 = y.2.1 then (Fintype.card C : ℂ)⁻¹ *
    ∑ f ∈ univ.filter fun f => π.r f = tab y.2.1, star (π.ch x.1 f) * π.ch y.1 f * G f x.2.2 y.2.2 else 0
/-- A state over oracles f, in the plain picture. -/
def plain (χ : F × M → ℂ) : Ix C cl Y M → ℂ := fun x =>
  if ∀ i, x.2.1 i ≠ none then ((√(Fintype.card C))⁻¹ : ℝ) *
    ∑ f ∈ univ.filter fun f => π.r f = tab x.2.1, star (π.ch x.1 f) * χ (f, x.2.2) else 0
/-- back to oracles -/
def un (v : Ix C cl Y M → ℂ) : DB cl Y × F × M → ℂ := fun x =>
  if π.r x.2.1 = tab x.1 then ((√(Fintype.card C))⁻¹ : ℝ) * ∑ c, π.ch c x.2.1 * v (c, x.1, x.2.2) else 0
/-- G reads f on J and on the cube points S, which the other registers name and G keeps -/
structure Reads (G : F → Matrix M' M ℂ) (J : M → Finset Pt) (S : M → Finset Cu) (J' : M' → Finset Pt) (S' : M' → Finset Cu) : Prop where
  inv : ∀ f g m' m, g ∈ π.van (J m) → (∀ p ∈ S m, π.r g p = 0) → G (f + g) m' m = G f m' m
  keep : ∀ f m' m, G f m' m ≠ 0 → J' m' = J m ∧ S' m' = S m
/-- the cells that are conjugated: outside out, and not tied -/
def free (cl : Cu → ι) (out : Finset ι) (c : C) : Finset ι := univ.filter fun i => i ∉ out ∧ ∀ p ∈ π.B c, cl p ≠ i
/-- from the plain to the compressed picture, and back -/
def comp (out : M → Finset ι) : Matrix (Ix C cl Y M) (Ix C cl Y M) ℂ := ctl fun c m => π.free cl (out m) c
/-- the cells that a step on J and S uncompresses -/
def K (cl : Cu → ι) (out : Finset ι) (J : Finset Pt) (S : Finset Cu) (c : C) : Finset ι :=
  (π.free cl out c).filter fun i => ∃ p ∈ π.Bp J c ∪ S, cl p = i
/-- the weight of a step on the off-cube points J and the cube points S -/
def weight (cl : Cu → ι) (out : Finset ι) (J : Finset Pt) (S : Finset Cu) : ℕ := π.iota * #J + #(S.image cl \ out)
/-- a predicate of f and the registers, as a function of f -/
def dg [Fintype M] (Q : M → F → Prop) : F → Matrix M M ℂ := fun f => diagonal fun m => if Q m f then 1 else 0
end Pic
end QueryPcd
