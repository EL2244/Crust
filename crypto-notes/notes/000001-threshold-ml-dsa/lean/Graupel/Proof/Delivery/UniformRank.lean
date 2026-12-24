import Common.Laws
import Graupel.LockHides.Proof.Lead
import Graupel.Proof.Delivery.UniformMean
/-! # Graupel: for two seeds, the residues of one block are uniform and independent

Each output and index reads its own 384 values of the streams. The residues there, for the 60 rows of each of two seeds,
are a matrix of 120 rows and 768 columns modulo 769 times these values. The rows are independent for nearly all seeds. -/
set_option exponentiation.threshold 1000
set_option synthInstance.maxSize 1024
noncomputable section
namespace Graupel.Luck.Uniform
open Classical Finset Function
open Graupel (Streams)
open scoped BigOperators

abbrev Row := Bool × Fin 60
/-- One of two values. -/
def side {X : Type} (κ : X × X) (s : Bool) : X := cond s κ.2 κ.1
theorem side_add (κ κ' : GeneratorSeed × GeneratorSeed) (s : Bool) : side (κ + κ') s = side κ s + side κ' s := by cases s <;> rfl
/-- A combination of the 120 rows at the index a. -/
def combo (a : Fin 256) (c : Row → ZP) : GeneratorSeed × GeneratorSeed →+ (Fin 3 × Fin 128 → SlotField) :=
  AddMonoidHom.mk' (fun κ y => ∑ ρ, c ρ • side κ ρ.1 y.1 ρ.2 (rotate a y.2)) fun κ κ' => funext fun y => by
    simp only [side_add, Pi.add_apply, smul_add, sum_add_distrib]
theorem combo_onto (a : Fin 256) {c : Row → ZP} (hc : c ≠ 0) : Surjective (combo a c) := fun y => by
  obtain ⟨ρ, hρ⟩ := ne_iff.1 hc
  let K : GeneratorSeed := fun b r z => if r = ρ.2 then (c ρ)⁻¹ • y (b, ⟨(z % 128 + 128 - a % 128) % 128, Nat.mod_lt _ (by decide)⟩) else 0
  let κ : GeneratorSeed × GeneratorSeed := cond ρ.1 (0, K) (K, 0)
  have at_side (s : Bool) : side κ s = if s = ρ.1 then K else 0 := by
    obtain ⟨s', r⟩ := ρ
    cases s <;> cases s' <;> rfl
  refine ⟨κ, funext fun x => ?_⟩
  show ∑ ρ', c ρ' • side κ ρ'.1 x.1 ρ'.2 (rotate a x.2) = y x
  rw [sum_eq_single ρ, at_side, if_pos rfl]
  · show c ρ • (if ρ.2 = ρ.2 then _ else 0) = _
    rw [if_pos rfl, smul_inv_smul₀ hρ]
    refine congrArg y (Prod.ext rfl (Fin.ext ?_))
    have := x.2.2
    simp only [rotate]
    omega
  · intro ρ' _ ne
    rw [at_side]
    split_ifs with s
    · show c ρ' • (if ρ'.2 = ρ.2 then _ else 0) = _
      rw [if_neg fun r => ne (Prod.ext s r), smul_zero]
    · exact smul_zero _
  · exact fun h => absurd (mem_univ _) h
/-- Some combination of the rows at some index is 0. -/
def Tied (κ : GeneratorSeed × GeneratorSeed) : Prop := ∃ a c, c ≠ 0 ∧ combo a c κ = 0
theorem card_top (n : ℕ) [NeZero n] : (Fintype.card (Fin 256 × (Row → ZMod n)) : ℝ) = 256 * (n : ℝ) ^ 120 := by
  simp [ZMod.card]
theorem card_low (n : ℕ) [NeZero n] : (Fintype.card (Fin 3 × Fin 128 → ZMod n × ZMod n) : ℝ) = (n : ℝ) ^ 768 := by
  simp [ZMod.card, ← sq, ← pow_mul]
theorem tied_le : 𝔼 κ, (if Tied κ then (1 : ℝ) else 0) ≤ 256 * 769 ^ 120 / 769 ^ 768 :=
  (expect_zero_le (J := Fin 256 × (Row → ZP)) (·.2 ≠ 0) (fun x => combo x.1 x.2) (fun x m => combo_onto x.1 m) Tied
    fun κ ⟨a, c, hc, z⟩ => ⟨(a, c), hc, z⟩).trans_eq ((congrArg₂ (· / ·) (card_top P) (card_low P)).trans
      (by rw [show ((P : ℕ) : ℝ) = 769 from Nat.cast_ofNat]))

/-- The residues at the index a, for the values v of the streams that one output reads there. -/
def read (κ : GeneratorSeed × GeneratorSeed) (a : Fin 256) : (Fin 8 × Fin 3 × Fin 16 → SlotField) →ₗ[ZP] Row → ZP where
  toFun v ρ := 2 * ∑ y, let k := side κ ρ.1 y.2.1 ρ.2 (rotate a (16 * y.1 + y.2.2)); ((v y).1 * k.1 + 7 * (v y).2 * k.2)
  map_add' v w := funext fun ρ => by
    simp only [Pi.add_apply, Prod.fst_add, Prod.snd_add, ← mul_add, ← sum_add_distrib]
    exact congrArg _ (sum_congr rfl fun _ _ => by ring)
  map_smul' c v := funext fun ρ => by
    simp only [Pi.smul_apply, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply, mul_sum]
    exact sum_congr rfl fun _ _ => by ring
theorem read_apply (κ a v) (ρ : Row) : read κ a v ρ = 2 * ∑ y,
    let k := side κ ρ.1 y.2.1 ρ.2 (rotate a (16 * y.1 + y.2.2)); ((v y).1 * k.1 + 7 * (v y).2 * k.2) := rfl
theorem read_single (κ a y) (u : SlotField) (ρ : Row) : read κ a (Pi.single y u) ρ =
    let k := side κ ρ.1 y.2.1 ρ.2 (rotate a (16 * y.1 + y.2.2)); 2 * (u.1 * k.1 + 7 * u.2 * k.2) := by
  rw [read_apply, sum_eq_single y, Pi.single_eq_same]
  · intro y' _ ne; simp [Pi.single_eq_of_ne ne]
  · exact fun h => absurd (mem_univ _) h
theorem read_onto {κ : GeneratorSeed × GeneratorSeed} (free : ¬ Tied κ) (a : Fin 256) : Surjective (read κ a) := by
  by_contra no
  obtain ⟨f, f0, hf⟩ := (LinearMap.range (read κ a)).exists_le_ker_of_lt_top
    (lt_top_iff_ne_top.2 fun e => no (LinearMap.range_eq_top.1 e))
  let c (ρ : Row) : ZP := f fun j => if ρ = j then 1 else 0
  have form (w : Row → ZP) : f w = ∑ ρ, w ρ * c ρ := LinearMap.pi_apply_eq_sum_univ f w
  refine free ⟨a, c, fun z => f0 (LinearMap.ext fun w => by simp [form, z]), funext fun x => ?_⟩
  have zero (u : SlotField) := (form _).symm.trans (LinearMap.mem_ker.1 (hf ⟨Pi.single
    (⟨x.2 / 16, by omega⟩, x.1, ⟨x.2 % 16, by omega⟩) u, rfl⟩))
  simp only [read_single, Nat.div_add_mod] at zero
  have two : (2 : ZP) ≠ 0 := by decide
  have seven : (14 : ZP) ≠ 0 := by decide
  refine Prod.ext (mul_left_cancel₀ two ?_) (mul_left_cancel₀ seven ?_)
  · refine Eq.trans ?_ ((zero (1, 0)).trans (mul_zero _).symm)
    show 2 * (∑ ρ, c ρ • side κ ρ.1 x.1 ρ.2 (rotate a x.2)).1 = _
    rw [Prod.fst_sum, mul_sum]
    exact sum_congr rfl fun _ _ => by simp only [Prod.smul_fst, smul_eq_mul]; ring
  · refine Eq.trans ?_ ((zero (0, 1)).trans (mul_zero _).symm)
    show 14 * (∑ ρ, c ρ • side κ ρ.1 x.1 ρ.2 (rotate a x.2)).2 = _
    rw [Prod.snd_sum, mul_sum]
    exact sum_congr rfl fun _ _ => by simp only [Prod.smul_snd, smul_eq_mul]; ring
theorem traced_eq (κ : GeneratorSeed × GeneratorSeed) (α : Streams) (i : Fin 8) (a : Fin 256) (ρ : Row) : residue (side κ ρ.1) α i ρ.2 a =
    read κ a (fun y => α i y.1 ⟨16 * y.2.1 + y.2.2, by omega⟩ (rotate a (16 * y.1))) ρ := by
  simp only [read_apply, residue, SlotField.times, Prod.fst_sum, Fintype.sum_prod_type]
/-- The residues of one block under both seeds. -/
def both (κ : GeneratorSeed × GeneratorSeed) : Streams →+ Residues × Residues :=
  AddMonoidHom.mk' (fun α => (residues κ.1 α, residues κ.2 α)) fun α β => by
    have add (s : Bool) (i r a) : residue (side κ s) (α + β) i r a = residue (side κ s) α i r a + residue (side κ s) β i r a := by
      rw [traced_eq κ _ i a (s, r), traced_eq κ α i a (s, r), traced_eq κ β i a (s, r), ← Pi.add_apply, ← map_add]; rfl
    exact Prod.ext (funext fun _ => funext fun _ => funext fun _ => Prod.ext (add false ..) (add false ..))
      (funext fun _ => funext fun _ => funext fun _ => Prod.ext (add true ..) (add true ..))
/-- The residue of output i at the row r and the index a. -/
def entry (φ : Residues) (i : Fin 8) (r : Fin 60) (a : Fin 256) : ZP :=
  let v := φ (r, ⟨16 * (a / 128) + a % 16, by omega⟩) ⟨a % 128 / 16, by omega⟩ ⟨i / 2, by omega⟩
  if i.val % 2 = 0 then v.1 else v.2
theorem entry_slot (φ : Residues) (r o t) (π : Fin 4) : (entry φ ⟨2 * π, by omega⟩ r (slotPosition o t),
    entry φ ⟨2 * π + 1, by omega⟩ r (slotPosition o t)) = φ (r, o) t π := by
  have e₁ : (⟨16 * ((slotPosition o t).val / 128) + (slotPosition o t).val % 16, by omega⟩ : Fin 32) = o := Fin.ext (by simp only [slotPosition]; omega)
  have e₂ : (⟨(slotPosition o t).val % 128 / 16, by omega⟩ : Fin 8) = t := Fin.ext (by simp only [slotPosition]; omega)
  have e₃ : (⟨2 * π.val / 2, by omega⟩ : Fin 4) = π := Fin.ext (by simp only; omega)
  have e₄ : (⟨(2 * π.val + 1) / 2, by omega⟩ : Fin 4) = π := Fin.ext (by simp only; omega)
  simp only [entry, e₁, e₂, e₃, e₄]
  rw [if_pos (by omega), if_neg (by omega)]
theorem both_onto {κ : GeneratorSeed × GeneratorSeed} (free : ¬ Tied κ) : Surjective (both κ) := fun φ => by
  choose v hv using fun (i : Fin 8) (a : Fin 256) => read_onto free a fun ρ => entry (side φ ρ.1) i ρ.2 a
  let α : Streams := fun i g row x => v i (rotate x (128 - 16 * g)) (g, ⟨row / 16, by omega⟩, ⟨row % 16, by omega⟩)
  have key (s : Bool) (i r a) : residue (side κ s) α i r a = entry (side φ s) i r a := by
    rw [traced_eq κ α i a (s, r)]
    refine Eq.trans (congrArg (read κ a · (s, r)) (funext fun y => ?_)) (congrFun (hv i a) (s, r))
    have e₁ : rotate (rotate a (16 * y.1)) (128 - 16 * y.1) = a := Fin.ext (by simp only [rotate]; omega)
    show v i _ _ = v i a y
    rw [e₁]
    exact congrArg _ (Prod.ext rfl (Prod.ext (Fin.ext (by simp only; omega)) (Fin.ext (by simp only; omega))))
  have all (s : Bool) : residues (side κ s) α = side φ s := funext fun j => funext fun t => funext fun π => by
    simp only [residues, key]; exact entry_slot _ j.1 j.2 t π
  exact ⟨α, Prod.ext (all false) (all true)⟩
end Graupel.Luck.Uniform
