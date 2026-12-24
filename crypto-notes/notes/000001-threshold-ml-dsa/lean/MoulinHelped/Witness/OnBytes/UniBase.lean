import MoulinHelped.Proof.Packed.Base
import MoulinHelped.Witness.OnBytes.Spec
noncomputable section
namespace MoulinHelped.ByteMove.Wit
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinHelped

abbrev FitShape (m : ℕ) := {x : Shape m // x.Fit}

def classBit : Moulin.Proof.Class → Bool | .c32 => false | .c128 => true
theorem classBit_inj : Injective classBit := by
  intro a b h; cases a <;> cases b <;> first | rfl | exact absurd h (by decide)

def FitShape.code {m : ℕ} (x : FitShape m) : Fin 129 × Bool × Fin 129 × Fin 129 × (Fin 128 → Option (Fin m)) :=
  (⟨x.1.t, by have := x.2.2.1; have := x.2.2.2.1; omega⟩, classBit x.1.cls,
    ⟨x.1.places.length, by have := x.2.2.2.1; omega⟩, ⟨x.1.f, by have := x.2.1.2.1; have := x.2.2.1; have := x.2.2.2.1; omega⟩,
    fun p => x.1.places.getD p none)

theorem code_inj {m : ℕ} : Injective (FitShape.code (m := m)) := by
  rintro ⟨⟨t, c, l, f⟩, hx⟩ ⟨⟨t', c', l', f'⟩, hy⟩ h
  simp only [FitShape.code, Prod.mk.injEq, Fin.mk.injEq] at h
  obtain ⟨ht, hc, hl, hf, hp⟩ := h
  have hll : l.length ≤ 128 := hx.2.2.1
  have hc' := classBit_inj hc
  subst ht hc' hf
  congr
  apply List.ext_getElem hl
  intro i h1 h2
  have := congrFun hp ⟨i, by omega⟩
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2, Option.getD_some] at this
  exact this

instance (m : ℕ) : Finite (FitShape m) := Finite.of_injective _ code_inj
instance (m : ℕ) : Fintype (FitShape m) := Fintype.ofFinite _

section
variable (m r : ℕ)
def shapes : ℕ := Fintype.card (FitShape m × Fin r)
def enum : FitShape m × Fin r ≃ Fin (shapes m r) := Fintype.equivFin _
def shapeOf (b : ℕ) : Shape m :=
  if h : m ≤ b ∧ b - m < shapes m r then ((enum m r).symm ⟨b - m, h.2⟩).1.1 else ⟨3, .c32, [none, none, none], 1⟩
def size (b : ℕ) : ℕ := if b < m then 3 else (shapeOf m r b).places.length
def part (b o : ℕ) : ℕ := if o < size m r b then 0 else if o < 131 then 1 else 2
def start (b p : ℕ) : ℕ := if p = 0 then 0 else if p = 1 then size m r b else 131
def len (b p : ℕ) : ℕ := if p = 0 then size m r b else if p = 1 then 131 - size m r b else 125
def firstHost (b : ℕ) : ℕ := ((((shapeOf m r b).places.filterMap id).head?).map Fin.val).getD 0
def hostNat (s : ℕ) : ℕ := if s / 256 < m then 256 * (s / 256) else
  match (shapeOf m r (s / 256)).places[s % 256]? with | some (some i) => 256 * i.val | _ => 256 * firstHost m r (s / 256)
def corrupt (s : ℕ) : Prop := m ≤ s / 256 ∧ (shapeOf m r (s / 256)).places[s % 256]? = some none
def uniSetup : Setup where
  n := 256 * (m + shapes m r)
  maxRuns := 2 ^ 64
  maxKeys := 2 ^ 23
  maxBatches := 2 ^ 64
  maxReshares := 2 ^ 22
  maxAttempts := 2 ^ 60
  corrupt := univ.filter fun j => corrupt m r j.val
  committee j := 3 * (j.val / 256) + part m r (j.val / 256) (j.val % 256)
  point j := j.val % 256 - start m r (j.val / 256) (part m r (j.val / 256) (j.val % 256)) + 1
  threshold ρ := if ρ % 3 = 0 ∧ m ≤ ρ / 3 then (shapeOf m r (ρ / 3)).t else 3
  params ρ := if ρ % 3 = 0 ∧ m ≤ ρ / 3 then (shapeOf m r (ρ / 3)).cls else .c32
  f ρ := if ρ % 3 = 0 ∧ m ≤ ρ / 3 then (shapeOf m r (ρ / 3)).f else 1
end
end MoulinHelped.ByteMove.Wit
