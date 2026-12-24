import Graupel.Proof.NoiseSlotCallRules
import Graupel.Proof.RowsSlots
open Graupel.Proof.Rows
noncomputable section
namespace Graupel.Proof.Noise.Slots.Seed
open Finset Function Graupel.Proof.Rows

def residue : ZMod P4 →+* ZP := ZMod.castHom (dvd_pow_self _ (by norm_num)) _
theorem low_eq (x : PairRing) : low x = ⟨residue x.re, residue x.im⟩ := by simp [low, residue]
def lowered : PairRing →+* FieldP2 where
  toFun := low
  map_one' := by rw [low_eq]; exact QuadraticAlgebra.ext (map_one residue) (map_zero residue)
  map_zero' := by rw [low_eq]; ext <;> simp
  map_add' x y := by simp only [low_eq]; ext <;> simp
  map_mul' x y := by simp only [low_eq]; ext <;> simp [map_ofNat]
theorem lowered_star (x : PairRing) : lowered (star x) = ⟨(lowered x).re, -(lowered x).im⟩ := by
  show low _ = ⟨(low x).re, -(low x).im⟩
  simp [low_eq]
theorem dvd_of_residue {a : ZMod P4} (h : residue a = 0) : algebraMap (ZMod P4) (ZMod P4) 769 ∣ a := by
  rw [residue, ZMod.castHom_apply, ← ZMod.natCast_val, ZMod.natCast_eq_zero_iff] at h
  simpa using map_dvd (Nat.castRingHom (ZMod P4)) h
theorem near_of_low {v : Values} {φ : Slot → ZP} (h : ∀ s, lowered (v s) = ⟨φ s, 0⟩) : Near 1 v (whole fun s => (φ s).val) :=
  near_iff.2 fun s => by
    have k : low (v s - whole (fun s => (φ s).val) s) = 0 := by
      show lowered _ = 0
      rw [map_sub, h, whole, map_intCast, Int.cast_natCast, cast_val, sub_self]
    rw [low_eq] at k
    rw [pow_one, ← map_ofNat (algebraMap (ZMod P4) PairRing) 769, QuadraticAlgebra.algebraMap_dvd_iff]
    exact ⟨dvd_of_residue (congrArg (·.re) k), dvd_of_residue (congrArg (·.im) k)⟩
theorem pair_add (x y : FieldP2) : FieldP2.toSlot (x + y) = FieldP2.toSlot x + FieldP2.toSlot y := rfl
theorem pair_mul (x y : FieldP2) : FieldP2.toSlot (x * y) = (FieldP2.toSlot x).times (FieldP2.toSlot y) := by simp [FieldP2.toSlot, SlotField.times]
theorem pair_sum {ι} (s : Finset ι) (f : ι → FieldP2) : FieldP2.toSlot (∑ i ∈ s, f i) = ∑ i ∈ s, FieldP2.toSlot (f i) :=
  map_sum (⟨⟨FieldP2.toSlot, rfl⟩, pair_add⟩ : FieldP2 →+ SlotField) f s

theorem along_zero (a : Fin 256) : rotate a 0 = a := Fin.ext (by simp only [rotate]; omega)
theorem along_along (a : Fin 256) (i j : ℕ) : rotate (rotate a i) j = rotate a (i + j) := Fin.ext (by simp only [rotate]; omega)
def ahead (d : ℕ) (s : Slot) : Slot := (s.1, s.2.1, rotate s.2.2 d)
theorem ahead_zero (s) : ahead 0 s = s := by simp [ahead, along_zero]
theorem ahead_ahead (i j s) : ahead j (ahead i s) = ahead (i + j) s := by simp [ahead, along_along]
def next (s : Slot) : Slot := (s.1, s.2.1, rotate s.2.2 16)
def rounds (p : Slot → Slot) (A : Fin 8 → Values) : ℕ → Values
  | 0 => A 7
  | i + 1 => rounds p A i ∘ p + A (.ofNat 8 (6 - i))
theorem pair_rounds {A : Fin 8 → Values} {T : Fin 8 → Slot → SlotField} (h : ∀ g s, FieldP2.toSlot (lowered (A g s)) = T g s) (s) :
    FieldP2.toSlot (lowered (rounds next A 7 s)) = ∑ g, T g (ahead (16 * g.val) s) := by
  simp [rounds, pair_add, h, show next = ahead 16 from rfl, ahead_ahead, ahead_zero, Fin.sum_univ_eight, add_assoc,
    -Fin.ofNat_eq_cast]
  abel
theorem sum_rows {M : Type} [AddCommMonoid M] (f : Fin 48 → M) :
    ∑ b, f b = ∑ b : Fin 3, ∑ d : Fin 16, f ⟨16 * b + d, by omega⟩ := by
  rw [← (finProdFinEquiv (m := 3) (n := 16)).sum_comp f, Fintype.sum_prod_type]
  exact sum_congr rfl fun b _ => sum_congr rfl fun d _ => congrArg f (Fin.ext (add_comm _ _))

variable {r : Run} [hF : Fact First]
theorem low_slots (y : RingSk) (s) : lowered (slots y s) = Rows.hom (site s, step s) y := by
  obtain ⟨v, rfl⟩ := elt_surjective y
  exact (hF.out.1.2.1.1 s v).trans (slot_eq ..)
theorem slots_turned (y : RingSk) (d : ℕ) (s) : slots ((auto (5, 0, 0, 0) ^ d) y) s = slots y (ahead d s) := by
  induction d generalizing s with
  | zero => rw [ahead_zero]; rfl
  | succ d ih =>
    rw [pow_succ', RingAut.mul_apply, add_comm d, ← ahead_ahead, ← ih]
    exact (hF.out.1.2.2.2.2.2 _ s.1 s.2).2.2.2.2.2.2.2.1
theorem pair_row {b : Fin 48} {v : RingSk} (h : Rows.tp ∣ v - rotated r.w b) (s) : FieldP2.toSlot (lowered (slots v s)) =
    seedOf (0, r.w) ⟨b / 16, by omega⟩ (site s).1 (rotate s.2.2 (b % 16)) := by
  rw [low_slots, hom_of_dvd h, ← low_slots, rotated, slots_turned]
  exact congrArg FieldP2.toSlot (hF.out.1.2.1.1 _ _)
def sums (r : Run) (k : Fin 48 → ℕ) (i g : Fin 8) : Values := ∑ b, slots (seedFactor i g b r.E) * slots (r.vs (k b))
def product (r : Run) (i : Fin 8) (s : Slot) : SlotField := ∑ g : Fin 8, ∑ b : Fin 3, ∑ d : Fin 16,
  (r.E.α i g ⟨16 * b + d, by omega⟩ (rotate s.2.2 (16 * g))).times (seedOf (0, r.w) b (site s).1 (rotate s.2.2 (16 * g + d)))
theorem pair_sums {k : Fin 48 → ℕ} (hk : ∀ b, Rows.tp ∣ r.vs (k b) - rotated r.w b) (i g s) : FieldP2.toSlot (lowered (sums r k i g s)) =
    ∑ b : Fin 3, ∑ d : Fin 16, (r.E.α i g ⟨16 * b + d, by omega⟩ s.2.2).times (seedOf (0, r.w) b (site s).1 (rotate s.2.2 d)) := by
  simp only [sums, Finset.sum_apply, map_sum, Pi.mul_apply, map_mul, pair_sum, pair_mul]
  rw [sum_rows]
  refine sum_congr rfl fun b _ => sum_congr rfl fun d _ => congrArg₂ _ (r.fits.stream _ s) ((pair_row (hk _) s).trans ?_)
  have := d.isLt
  exact congrArg₂ (fun x y => seedOf (0, r.w) x (site s).1 (rotate s.2.2 y)) (Fin.ext (by simp only; omega)) (by simp only; omega)
theorem gives_sums (k : Fin 48 → ℕ) (i g) : Gives r
    (ptdot ⟨0, 29, 1, 1⟩ (List.ofFn fun b => (⟨k b, 29, 1, 1⟩, seedFactor i g b))) (Has r · 29 1 1 (sums r k i g)) :=
  (gives_ptdot _ _ _).mono fun _ x => x.1.cast rfl rfl (by rw [List.map_ofFn, List.sum_ofFn]; simp [sums, slots_eq])
theorem gives_seedSum {k : Fin 48 → ℕ} (hk : ∀ b, Rows.tp ∣ r.vs (k b) - rotated r.w b) (i) :
    Gives r (seedSum k i) fun y => ∃ v, Has r y 29 1 1 v ∧ ∀ s, FieldP2.toSlot (lowered (v s)) = product r i s := by
  refine (Gives.each (gives_sums k i)).bind fun x hx =>
    (Gives.loop (fun j y => Has r y 29 1 1 (rounds next (sums r k i) j)) (hx 7) 7 fun j _ y hy =>
      (gives_gen hy (by norm_num)).bind fun _ h => gives_add h (hx _)).bind fun y hy =>
    (gives_write _).bind fun u hu => (gives_cover _).mono ?_
  rintro _ ⟨z, rfl, kz⟩
  refine ⟨_, hy.wire (kz.trans hu), fun s => (pair_rounds (pair_sums hk i) s).trans ?_⟩
  simp only [product, ahead, along_along]
  rfl
theorem gives_seedTrace {k : Fin 48 → ℕ} (hk : ∀ b, Rows.tp ∣ r.vs (k b) - rotated r.w b) (i) : Gives r (seedTrace k i)
    (Has r · 28 (1 / gone 29 1) 1 (whole fun s => (Graupel.residue (seedOf (0, r.w)) r.E.α i (site s).1 s.2.2).val)) := by
  refine (gives_seedSum hk i).bind fun y ⟨v, hy, hv⟩ => (gives_frob hy (by norm_num)).bind fun _ hi =>
    (gives_add hy hi).bind fun _ ha => (gives_rescale ha (by norm_num) 1).mono fun _ ha => ha.congr (near_of_low fun s => ?_)
  rw [show Graupel.residue (seedOf (0, r.w)) r.E.α i (site s).1 s.2.2 = 2 * (product r i s).1 from rfl, ← hv]
  ext <;> simp [lowered_star, FieldP2.toSlot, two_mul]
omit hF in
theorem phase_eq (i : Fin 8) (s : Slot) : r.phase i s = Graupel.residue (seedOf (0, r.w)) r.E.α i (site s).1 s.2.2 := by
  have e := slot_spotOf (site s).1 s.2.2
  have := i.isLt
  unfold Run.phase entry residues
  dsimp only
  split <;> exact congrArg₂ (fun x y => Graupel.residue (seedOf (0, r.w)) r.E.α x (site s).1 y) (Fin.ext (by simp only; omega)) e
theorem phases : Inputs := fun r =>
  (Gives.each fun b => gives_emit (.seed b)).bind fun k hk => (Gives.each (gives_seedTrace hk)).mono fun x hx i =>
    ⟨1 / gone 29 1, by simpa only [phase_eq] using hx i⟩
end Graupel.Proof.Noise.Slots.Seed
