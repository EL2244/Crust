import Refine.SeedEngineFirm.Proof.Sweep.Cells
/-! # Equal sums over other sets of rows -/
noncomputable section
namespace Refine.SeedEngineFirm.Proof.Pass
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine Classical Finset
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open seed_engine.firm.sweep (Logs Table Job Drawn Units)

variable {ι : Type} {m count : ℕ} {I I' : Finset ι} {w w' : ι → Weights} {wide : Bool} {ring : Ring}

theorem rowOf_congr (hm : Degree m) (hs : Served ring) {x x' : ℕ → ℕ} (h : ∀ u < rowUnits m ring count wide, x u = x' u) : rowOf m ring count wide x = rowOf m ring count wide x' := by
  have m2 := hm.bounds.1
  have := Nat.mul_le_mul_right ((count + 7) / 8) m2
  have lanes {R : Type} {f g : ℕ → R} (F : List R → Vec) (e : ∀ l < count, f l = g l) : F ((List.range count).map f) = F ((List.range count).map g) :=
    congrArg F (map_range_congr e)
  have part {R : Type} (F : List ℕ → R) {k a : ℕ} (e : a + k ≤ rowUnits m ring count wide) :
      F ((List.range k).map fun c => x (a + c)) = F ((List.range k).map fun c => x' (a + c)) := congrArg F (map_range_congr fun c hc => h _ (by omega))
  cases ring <;> simp only [rowUnits] at h part
  case P => exact absurd rfl hs.1
  case Six => exact absurd rfl hs.2
  case Bit =>
    refine lanes Vec.k fun l hl => ?_
    cases wide <;> simp only [Bool.false_eq_true, if_false, if_true] at h ⊢
    · rw [h _ (by omega)]
    · refine sum_congr rfl fun c hc => ?_
      have := row_le (n := (count + 7) / 8) (mem_range.1 hc)
      rw [h _ (by rw [mul_assoc]; omega)]
  case Z =>
    refine lanes (Vec.two 32) fun l hl => ?_
    cases wide <;> simp only [Bool.false_eq_true, if_false, if_true, along] at h ⊢
    · rw [h _ hl]
    · refine sum_congr rfl fun c hc => ?_
      have := row_le (n := count) (mem_range.1 hc)
      rw [h _ (by omega)]
  case K => exact lanes Vec.k fun l hl => sum_congr rfl fun c hc => by have := mem_range.1 hc; dsimp only; rw [h _ (by omega)]
  case L => exact lanes (Vec.two 32) fun l hl => along_congr _ fun c hc => by rw [h _ (by omega)]
  case Residue => exact lanes Vec.q fun l hl => by rw [h _ hl]
  case Large => exact lanes Vec.large fun l hl => by rw [h _ hl]
  case Short => exact lanes Vec.ten fun l hl => by rw [h _ (by split <;> omega)]
  case P26 => exact lanes Vec.p26 fun l hl => part pOf (by split <;> omega)
  case Large6 => exact lanes Vec.large6 fun l hl => part Large.sixFrom (by omega)
  case F => exact lanes Vec.f fun l hl => part fOf (by omega)
theorem combine_congr {y y' : ι → Vec} (h : ∀ r ∈ I, y r = y' r) : combine ring count I w y = combine ring count I w y' := by
  cases ring <;> simp only [combine] <;> exact congrArg _ (map_range_congr fun _ _ => sum_congr rfl fun r hr => by rw [h r hr])
theorem combine_map {κ : Type} (f : κ ↪ ι) (J : Finset κ) (y : ι → Vec) : combine ring count (J.map f) w y = combine ring count J (w ∘ f) (y ∘ f) := by
  cases ring <;> simp only [combine, sum_map, Function.comp]
theorem sum_two {R : Type} [AddCommMonoid R] {F F' : ι → R} (h1 : ∀ r ∈ I, r ∈ I' → F r = F' r) (h2 : ∀ r ∈ I, r ∉ I' → F r = 0)
    (h3 : ∀ r ∈ I', r ∉ I → F' r = 0) : ∑ r ∈ I, F r = ∑ r ∈ I', F' r := by
  rw [← sum_subset (inter_subset_left (s₂ := I')) fun r h h' => h2 r h fun c => h' (mem_inter.2 ⟨h, c⟩),
    ← sum_subset (inter_subset_right (s₁ := I)) fun r h h' => h3 r h fun c => h' (mem_inter.2 ⟨c, h⟩)]
  exact sum_congr rfl fun r h => h1 r (mem_inter.1 h).1 (mem_inter.1 h).2
/-- The weights agree in the ring of class c. -/
def Same (c : ℕ) (a b : Weights) : Prop := (c = 0 → a.k = b.k) ∧ (c = 1 → a.q = b.q) ∧ (c = 2 → a.s = b.s) ∧ (c = 3 → a.l 32 = b.l 32) ∧ (c = 4 → a.g = b.g)
/-- Rows of zeros and rows with the weight zero do not count. -/
theorem combine_two (hm : Degree m) (hs : Served ring) {x x' : ι → ℕ → ℕ} (h1 : ∀ r ∈ I, r ∈ I' → Same (unitClass ring) (w r) (w' r) ∧
    ∀ u < rowUnits m ring count wide, x r u = x' r u) (h2 : ∀ r ∈ I, r ∉ I' → ∀ u, x r u = 0) (h3 : ∀ r ∈ I', r ∉ I → Same (unitClass ring) (w' r) (1 - 1)) :
    combine (widened ring) count I w (fun r => rowOf m ring count wide (x r)) = combine (widened ring) count I' w' fun r => rowOf m ring count wide (x' r) := by
  rw [combine_congr (y' := fun r => rowOf m ring count wide (if r ∈ I' then x' r else x r)) fun r hr => by
    split; exacts [rowOf_congr hm hs (h1 r hr ‹_›).2, rfl]]
  have z : (1 - 1 : Weights).k = 0 ∧ (1 - 1 : Weights).q = 0 ∧ (1 - 1 : Weights).s = 0 ∧ (1 - 1 : Weights).l 32 = 0 ∧ (1 - 1 : Weights).g = 0 :=
    ⟨sub_self _, sub_self _, sub_self _, sub_self _, sub_self _⟩
  have h2 (r h h') : x r = fun _ => 0 := funext (h2 r h h')
  have zl (n i : ℕ) : ((List.range n).map fun _ => 0)[i]! = 0 := by by_cases c : i < n <;> simp [c]
  have zf (l) : pieceF (fun _ => 0) 0 l = 0 := by simp only [pieceF, Residue.fOf_eq, zl]; simp
  have zp : pOf ((List.range 26).map fun _ => 0) = 0 := by simp only [pOf_eq, zl]; simp
  have zs : Large.sixFrom ((List.range 6).map fun _ => 0) = 0 := by simp only [Large.sixFrom, zl]; simp
  cases ring <;> simp only [Served, ne_eq, not_true_eq_false, false_and, and_false] at hs <;>
    simp only [widened, comb_bit, comb_q, comb_k, comb_f, comb_z, comb_l, comb_s, comb_p, comb_g, comb_six, Same, unitClass, z, true_imp_iff, reduceCtorEq,
      Nat.reduceEqDiff, false_imp_iff, true_and, and_true, OfNat.ofNat_ne_zero, OfNat.zero_ne_ofNat, OfNat.ofNat_ne_one, OfNat.one_ne_ofNat, one_ne_zero, zero_ne_one]
      at h1 h3 ⊢ <;>
    exact congrArg _ (map_range_congr fun l _ => sum_two (fun r h h' => by rw [if_pos h', (h1 r h h').1])
      (fun r h h' => by simp only [if_neg h', h2 r h h', zf, zp, zs] <;> simp [bitOf, along])
      fun r h h' => by simp [h3 r h h', inF, inP, Large.inSix])

end Refine.SeedEngineFirm.Proof.Pass
