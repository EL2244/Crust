import Graupel.Proof.RowsField
import Graupel.Proof.RowsMaps
noncomputable section
namespace Graupel.Proof.Rows
open Finset Function

def weight : Fin 2 → Zeta5 := ![![215, 169, 215, 169], ![569, 128, 200, 641]]
def mu (x : Zeta5) (i : Fin 2) : ZP := ((∑ a, weight i a * x a : ℤ) : ZP)
theorem mu_eq_iff (x x' : Zeta5) : mu x = mu x' ↔ ∀ i, (769 : ℤ) ∣ ∑ a, weight i a * (x a - x' a) := by
  refine funext_iff.trans (forall_congr' fun i => ?_)
  rw [mu, mu, eq_comm, ZMod.intCast_eq_intCast_iff_dvd_sub, ← sum_sub_distrib]
  simp only [mul_sub]; rfl
theorem multiple_of_mu {x x' : Zeta5} (h : mu x = mu x') : ∃ y, x - x' = zeta5Mul Graupel.tp y := by
  obtain ⟨a, h0⟩ := (mu_eq_iff ..).1 h 0
  obtain ⟨b, h1⟩ := (mu_eq_iff ..).1 h 1
  simp only [weight, Fin.sum_univ_four, Matrix.cons_val, ← Pi.sub_apply x x'] at h0 h1
  generalize x - x' = d at h0 h1
  refine ⟨![753 * a + 75 * b - 266 * d 0 - 178 * d 1 - 230 * d 2 - 228 * d 3, 9 * a + 721 * b - 536 * d 0 - 122 * d 1 - 190 * d 2 - 603 * d 3,
    753 * a + 694 * b - 724 * d 0 - 281 * d 1 - 391 * d 2 - 744 * d 3, 9 * a + 48 * b - 38 * d 0 - 10 * d 1 - 15 * d 2 - 42 * d 3],
    funext fun i => ?_⟩
  rw [times_TP]; fin_cases i <;> simp <;> linarith
abbrev Blocks := Fin 15360 → Fin 2 → ZP
def blocks (v : Parts) : Blocks := fun k => mu (v · k)
theorem dvd_of_blocks {v v' : Parts} (h : blocks v = blocks v') : tp ∣ RingSk.element v - RingSk.element v' := by
  choose y hy using fun k => multiple_of_mu (congrFun h k)
  exact ⟨RingSk.element fun a k => y k a, by
    rw [← elt_sub, tp, ← elt_times]; exact congrArg RingSk.element (funext fun a => funext fun k => congrFun (hy k) a)⟩
theorem hom_of_dvd {y y' : RingSk} (h : tp ∣ y - y') (s : Spot) : hom s y = hom s y' := by
  obtain ⟨e, h⟩ := h
  rw [← sub_eq_zero, ← map_sub, h, map_mul, hom_tp, zero_mul]
def spots (c : Blocks) (s : Spot) : FieldP2 := hom s (RingSk.element fun a k => invFun mu (c k) a)
theorem spots_blocks (v : Parts) (s : Spot) : spots (blocks v) s = hom s (RingSk.element v) :=
  hom_of_dvd (dvd_of_blocks (funext fun k => invFun_eq (f := mu) ⟨(v · k), rfl⟩)) s
theorem spots_bijective : Bijective spots := by
  have onto : Surjective spots := fun g => by
    obtain ⟨v, h⟩ := homs_onto g
    exact ⟨blocks v, funext fun s => (spots_blocks v s).trans (h s)⟩
  have e : Fin 15360 ≃ Spot := (Fintype.equivFinOfCardEq (by simp)).symm
  exact ⟨(Finite.injective_iff_surjective_of_equiv (e.arrowCongr
    ((finTwoArrowEquiv ZP).trans (QuadraticAlgebra.equivProd 7 0).symm))).2 onto, onto⟩
theorem spotOf_slot (r : Fin 60) (o : Fin 32) (t : Fin 8) : spotOf r (slotPosition o t) = ((r, o), t) := by
  have := o.isLt
  have := t.isLt
  exact Prod.ext (Prod.ext rfl (Fin.ext (by simp only [spotOf, slotPosition]; omega))) (Fin.ext (by simp only [spotOf, slotPosition]; omega))
theorem slot_spotOf (r : Fin 60) (a : Fin 256) : slotPosition (spotOf r a).1.2 (spotOf r a).2 = a := by
  have := a.isLt
  exact Fin.ext (by simp only [spotOf, slotPosition]; omega)
def keyOf (c : Fin 3 → Blocks) : GeneratorSeed := fun b r a => FieldP2.toSlot (spots (c b) (spotOf r a))
theorem key_eq (x : SkSecret) : seedOf x = keyOf fun b => blocks (x.2 b) := by
  funext b r a; rw [seedOf, keyOf, spots_blocks, slot_eq]
theorem keyOf_bijective : Bijective keyOf := by
  refine ⟨fun c c' h => funext fun b => spots_bijective.1 (funext fun s => ?_), fun K => ?_⟩
  · have e := congrFun (congrFun (congrFun h b) s.1.1) (slotPosition s.1.2 s.2)
    rw [keyOf, keyOf, spotOf_slot] at e
    exact (QuadraticAlgebra.equivProd 7 0).injective e
  · choose c hc using fun b => spots_bijective.2 fun s =>
      ⟨(K b s.1.1 (slotPosition s.1.2 s.2)).1, (K b s.1.1 (slotPosition s.1.2 s.2)).2⟩
    exact ⟨c, funext fun b => funext fun r => funext fun a => by
      rw [keyOf, hc]; beta_reduce; rw [slot_spotOf]; rfl⟩
theorem blocks_onto : Surjective blocks := fun c => by
  obtain ⟨v, h⟩ := homs_onto (spots c)
  exact ⟨v, spots_bijective.1 (funext fun s => (spots_blocks v s).trans (h s))⟩
theorem key_iff (x x' : SkSecret) : seedOf x = seedOf x' ↔ ∀ b, tp ∣ RingSk.element (x.2 b) - RingSk.element (x'.2 b) := by
  rw [key_eq, key_eq, keyOf_bijective.1.eq_iff, funext_iff]
  exact forall_congr' fun b => ⟨dvd_of_blocks, fun h => spots_bijective.1 (funext fun s => by
    rw [spots_blocks, spots_blocks, hom_of_dvd h])⟩
theorem place_unique (a : ℕ) (h : a < 256) : ∃! y : Fin 32 × Fin 8, slotPlace y.1 y.2 = a := by
  refine ⟨(⟨16 * (a / 128) + a % 16, by omega⟩, ⟨a % 128 / 16, by omega⟩), by simp only [slotPlace]; omega, fun y e => ?_⟩
  have := y.1.isLt
  have := y.2.isLt
  simp only [slotPlace] at e
  exact Prod.ext (Fin.ext (by simp only; omega)) (Fin.ext (by simp only; omega))
theorem slots_held : Slots := by
  refine ⟨⟨Field.toIsField FieldP2, fun a b => Prod.ext (by simp [FieldP2.toSlot, SlotField.times]) (by simp [FieldP2.toSlot, SlotField.times]), w_prim, psi_eq⟩,
    fun j t => ⟨hom (j, t), hom_tp _, slot_eq j t⟩, fun S K => ?_, key_iff, place_unique, by decide +kernel⟩
  obtain ⟨c, rfl⟩ := keyOf_bijective.2 K
  choose v hv using fun b => blocks_onto (c b)
  exact ⟨v, (key_eq _).trans (congrArg keyOf (funext hv))⟩
end Graupel.Proof.Rows
