import Graupel.Proof.GMixPlan
import Graupel.Proof.GMixProb
noncomputable section
namespace Graupel.Proof.Plan
open Classical Finset Function Mldsa.LawG Mldsa.LawG.VG
open Graupel (Site)
open Graupel.Proof.Run (Place)
open Graupel.Rejection.Abstract (rho)
open Graupel.Proof.Gate (Hidden source)
set_option synthInstance.maxSize 2048

def flatten : Residues ≃ (Site × Fin 8 × Fin 4 × Bool → ZP) where
  toFun φ x := if x.2.2.2 then (φ x.1 x.2.1 x.2.2.1).1 else (φ x.1 x.2.1 x.2.2.1).2
  invFun f j t π := (f (j, t, π, true), f (j, t, π, false))
  left_inv _ := rfl
  right_inv f := by funext ⟨j, t, π, b⟩; cases b <;> rfl
def position (x : Fin 3 × Spot × Fin 8) : Site × Fin 8 × Fin 4 × Bool :=
  ((⟨20 * x.1 + x.2.1.1, by omega⟩, ⟨16 * (x.2.1.2 / 128) + x.2.1.2 % 16, by omega⟩), ⟨x.2.1.2 % 128 / 16, by omega⟩,
    ⟨x.2.2 / 2, by omega⟩, decide (x.2.2.val % 2 = 0))
theorem entry_eq (φ : Residues) (x : Fin 3 × Spot × Fin 8) : entry φ x.1 x.2.1 x.2.2 = flatten φ (position x) := by
  simp only [entry, flatten, position, Equiv.coe_fn_mk, decide_eq_true_eq]
theorem position_inj : Injective position := by
  rintro ⟨z, ⟨q, a⟩, i⟩ ⟨z', ⟨q', a'⟩, i'⟩ h
  have := q.2; have := q'.2; have := a.2; have := a'.2
  simp only [position, Prod.mk.injEq, Fin.ext_iff, decide_eq_decide] at h ⊢
  omega

abbrev Heads := Fin 346 ⊕ Fin 219
theorem headSpot_inj : Injective fun x : Fin 7 × Heads => noiseSpot x.1 x.2 := by
  have coin : ∀ (k k' : Fin 7) (b b' : Fin 2), (![0, 2, 3, 4, 6, 8, 9] k + ![0, 10] b : Fin 20) =
    ![0, 2, 3, 4, 6, 8, 9] k' + ![0, 10] b' → k = k' ∧ b = b' := by decide +kernel
  have smooth : ∀ j j' : Fin 6, (![5, 11, 17, 15, 1, 7] j : Fin 20) = ![5, 11, 17, 15, 1, 7] j' → j = j' := by decide +kernel
  have apart : ∀ (k : Fin 7) (b : Fin 2) (j : Fin 6), (![0, 2, 3, 4, 6, 8, 9] k + ![0, 10] b : Fin 20) ≠
    ![5, 11, 17, 15, 1, 7] j := by decide +kernel
  rintro ⟨k, i | i⟩ ⟨k', i' | i'⟩ h <;> obtain ⟨a, b⟩ := Prod.mk.inj h
  · obtain ⟨c, d⟩ := coin _ _ _ _ a
    simp only [Prod.mk.injEq, Sum.inl.injEq, Fin.ext_iff] at b c d ⊢; omega
  · exact absurd a (apart _ _ _)
  · exact absurd a.symm (apart _ _ _)
  · have c := smooth _ _ a
    have := i.2; have := i'.2
    simp only [Prod.mk.injEq, Sum.inr.injEq, Fin.ext_iff] at b c ⊢; omega

def pvAt (n : Fin 9) (s : Spot) (second : Bool) : Fin 3 × Spot × Fin 8 :=
  (⟨n % 3, by omega⟩, s, cond second ⟨3 + n / 3, by omega⟩ ⟨n / 3, by omega⟩)
def layoutOf : ((Fin 4 × Spot) × Bool × Bool) ⊕ (Spot × Bool) ⊕ ((Fin 2 × Spot) × Fin 3) → Fin 3 × Spot × Fin 8
  | .inl x => pvAt (cond x.2.1 ⟨2 * x.1.1 + 1, by omega⟩ ⟨2 * x.1.1, by omega⟩) x.1.2 x.2.2
  | .inr (.inl x) => pvAt 8 x.1 x.2
  | .inr (.inr x) => (x.2, x.1.2, ⟨6 + x.1.1, by omega⟩)
theorem layoutOf_inj : Injective layoutOf := by
  rintro (⟨⟨w, s⟩, _ | _, _ | _⟩ | ⟨s, _ | _⟩ | ⟨⟨w, s⟩, z⟩) (⟨⟨w', s'⟩, _ | _, _ | _⟩ | ⟨s', _ | _⟩ | ⟨⟨w', s'⟩, z'⟩) h <;>
    obtain ⟨a, h⟩ := Prod.mk.inj h <;> obtain ⟨rfl, b⟩ := Prod.mk.inj h <;>
    simp [Fin.ext_iff] at a b ⊢ <;> omega
abbrev Reads := (Co × Bool × Bool) ⊕ (Fin 7 × Heads × Bool) ⊕ (Pairs × Fin 3)
def reads (x : Reads) : Fin 3 × Spot × Fin 8 :=
  layoutOf (x.map (Prod.map co id) (Sum.map (fun y => (noiseSpot y.1 y.2.1, y.2.2)) (Prod.map duo id)))
theorem reads_inj : Injective reads := by
  refine layoutOf_inj.comp ((co.injective.prodMap injective_id).sumMap
    (Injective.sumMap ?_ (duo.injective.prodMap injective_id)))
  rintro ⟨k, i, b⟩ ⟨k', i', b'⟩ h
  obtain ⟨a, rfl⟩ := Prod.mk.inj h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (headSpot_inj (a₁ := (k, i)) (a₂ := (k', i')) a)
  rfl
def look (φ : Residues) (x : Reads) : ZP := entry φ (reads x).1 (reads x).2.1 (reads x).2.2
theorem prob_look (E : (Reads → ZP) → Prop) : prob (fun φ => E (look φ)) = prob E := by
  rw [← prob_read (position_inj.comp reads_inj) E, ← prob_equiv flatten]
  exact prob_congr fun φ => iff_of_eq (congrArg E (funext fun x => entry_eq φ _))
end Graupel.Proof.Plan
