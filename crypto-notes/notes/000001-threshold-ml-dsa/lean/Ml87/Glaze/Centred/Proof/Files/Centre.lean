import Ml87.Glaze.Centred.Statement.Files
import Ml87.Glaze.Common.Regularity.Proof.Ring
import Ml87.Glaze.Common.Tools.Mean
import Ml87.Glaze.Common.Tools.Ring
-- A copy of `Glaze.Centred.Proof.Files.Centre` at the constants of ML-DSA-87.
/-! # What a true file and a file of another key give -/
noncomputable section
namespace Glaze.Game.Named
open Common hiding Vec
open Common.KeyOnly Function Classical JointTest Common.Regularity.Ring
open Finset hiding image

theorem corner_eq (A : Mat) (y : Fin 256 → ℤ) (p : Fin 256) :
    corner A y p = ∑ e, (if e ≤ p then A 0 0 (p - e) else -A 0 0 (p - e)) * (y e : Fq) := by
  have a : (p.castLE (by norm_num) : Fin (8 * 256)).divNat = 0 := Fin.ext (Nat.div_eq_of_lt p.isLt)
  have b : (p.castLE (by norm_num) : Fin (8 * 256)).modNat = p := Fin.ext (Nat.mod_eq_of_lt p.isLt)
  simp only [corner, rowZero, onColumn, Mat.app, a, b, ringMul, modq, Negacyclic.divNat_pair, Negacyclic.modNat_pair]
  rw [sum_eq_single 0 (fun j _ h => by simp [h]) (by simp)]
  simp only [if_true]
theorem corner_sum (A : Mat) (s : Finset ℕ) (g : ℕ → ℤ) (y : ℕ → Fin 256 → ℤ) (p : Fin 256) :
    corner A (fun e => ∑ j ∈ s, g j * y j e) p = ∑ j ∈ s, g j * corner A (y j) p := by
  simp only [corner_eq, Int.cast_sum, Int.cast_mul, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm ..

/-- Step 3 keeps each coordinate modulo 16. -/
theorem kept_mod (F : File) (l : List ℕ) (g : ℕ → ℤ) (j : ℕ) : l.foldl F.plane g j ≡ g j [ZMOD 16] := by
  induction l generalizing g with
  | nil => rfl
  | cons i l ih =>
    refine (ih _).trans ?_
    rw [File.plane, update_apply]
    split
    · subst_vars
      generalize sgn 32 _ / 2 ^ 13 = t
      rw [sgn, Int.ModEq]; omega
    · rfl
theorem combined (F : File) (w : Fin 256 → Fq) (v : ℕ → ℤ) :
    ∑ j ∈ range 512, F.coordinates w j * v j ≡ ∑ i : Fin 256, File.place w i * ∑ j ∈ range 512, F.dual j i * v j [ZMOD 16] := by
  simp only [mul_sum]
  rw [sum_comm]
  refine Int.ModEq.sum fun j _ => ?_
  simp only [mul_left_comm (File.place w _)]
  simp only [← mul_assoc, ← sum_mul]
  refine ((kept_mod ..).trans ?_).mul_right _
  rw [File.start, Int.ModEq]; omega

theorem TrueFor.sixteen {A F U} (h : TrueFor A F U) (i p : Fin 256) :
    ∑ j ∈ range 512, F.dual j i * U j p ≡ (if p = i then 1 else 0) [ZMOD 16] ∧ ∑ j ∈ range 512, F.dual j i * F.y j p ≡ 0 [ZMOD 16] := by
  obtain ⟨D, a, b⟩ := h.dual
  have e (v : ℕ → ℤ) : ∑ j ∈ range 512, F.dual j i * v j ≡ ∑ j ∈ range 512, D j i * v j [ZMOD 16] :=
    Int.ModEq.sum fun j hj => a j (mem_range.1 hj) i ▸ (Int.mod_modEq ..).mul_right _
  exact ⟨(e _).trans ((b i p).1 ▸ by split <;> rfl), (b i p).2 ▸ e _⟩
theorem centres : Centres := by
  intro A F U h w g small
  have one (p : Fin 256) : 16 * F.centre w p = ∑ j ∈ range 512, g j * F.y j p := by
    have a := (combined F w (F.y · p)).trans (Int.ModEq.sum (g := fun _ => 0) fun i _ =>
      (h.sixteen i p).2.mul_left _ |>.trans (by simp))
    have b := abs_lt.1 (small p)
    rw [File.centre, sgn]
    rw [Int.ModEq, sum_const_zero] at a
    change (∑ j ∈ range 512, g j * F.y j p) % _ = _ at a
    change 16 * (((∑ j ∈ range 512, g j * F.y j p + _) % _ - _) / 16) = _
    omega
  refine fun p => ⟨one p, ?_⟩
  have a := (combined F w (U · p)).trans (Int.ModEq.sum (g := fun i => if p = i then File.place w i else 0) fun i _ =>
    (h.sixteen i p).1.mul_left _ |>.trans (by simp))
  have b : ((∑ j ∈ range 512, g j * U j p : ℤ) : Fq) = 256 * corner A (F.centre w) p := by
    have c := corner_sum A (range 512) g (fun j e => F.y j e) p
    simp only [← one] at c
    have d := corner_sum A {0} (fun _ => 16) (fun _ => F.centre w) p
    simp only [sum_singleton] at d
    push_cast
    rw [sum_congr rfl fun j hj => by rw [h.lattice j (mem_range.1 hj) p, mul_left_comm], ← mul_sum, ← c, d]
    push_cast; ring
  rw [sum_ite_eq, if_pos (mem_univ _), File.place, Int.ModEq] at a
  change (∑ j ∈ range 512, g j * U j p) % _ = _ at a
  generalize ∑ j ∈ range 512, g j * U j p = r at a b ⊢
  have v : (((w p).val : ℤ) : Fq) = w p := by simp
  generalize (w p).val = x at a v
  obtain ⟨z, n, e, f⟩ : ∃ z n : ℤ, 16 * z = r + 256 * x - n * 8380417 ∧ 256 * |16 * z - r| ≤ 129 * 8380417 := by
    refine ⟨(r + 256 * x - ((x * 65536 + 4190208) / 8380417 + 128) / 256 * 8380417) / 16, ((x * 65536 + 4190208) / 8380417 + 128) / 256, ?_⟩
    simp only [q] at a
    push_cast at a
    have c : (x * 65536 + 4190208) / 8380417 * 8380417 ≤ (x : ℤ) * 65536 + 4190208 ∧
      (x : ℤ) * 65536 + 4190208 < ((x * 65536 + 4190208) / 8380417 + 1) * 8380417 := by omega
    generalize ((x : ℤ) * 65536 + 4190208) / 8380417 = i at a c ⊢
    have d : (i + 128) / 256 = (i % 65536 + 128) / 256 + 256 * (i / 65536) := by omega
    replace d : r % 16 = (i + 128) / 256 % 16 := by
      rw [d, a]; generalize (i % 65536 + 128) / 256 = s; generalize i / 65536 = t; omega
    have e : (i + 128) / 256 * 256 ≤ i + 128 ∧ i + 128 < ((i + 128) / 256 + 1) * 256 := by omega
    clear a
    generalize (i + 128) / 256 = l at d e ⊢
    have f : 16 * ((r + 256 * x - l * 8380417) / 16) = r + 256 * x - l * 8380417 := by omega
    rw [f]
    exact ⟨rfl, by cases abs_cases (r + 256 * x - l * 8380417 - r) <;> omega⟩
  refine ⟨z, mul_left_cancel₀ (show (16 : Fq) ≠ 0 by decide +kernel) ?_, f⟩
  have := congrArg (Int.cast : ℤ → Fq) e
  push_cast at this v
  rw [this, b, v, show (8380417 : Fq) = 0 from rfl]; ring

/-- A map of groups that is onto keeps the uniform distribution. -/
theorem unif_onto {G H : Type} [AddGroup G] [AddGroup H] [Fintype G] [Fintype H] (f : G →+ H) (h : Surjective f) :
    (Common.unif G).map f = Common.unif H := by
  have same (a : H) : ((Common.unif G).map f).map (a + ·) = (Common.unif G).map f := by
    obtain ⟨g, rfl⟩ := h a
    conv_rhs => rw [← unif_map_add g]
    rw [PMF.map_comp, PMF.map_comp]
    exact congrArg (PMF.map · _) (funext fun x => (f.map_add g x).symm)
  generalize (Common.unif G).map f = μ at same
  calc μ = (Common.unif H).bind fun a => μ.map (a + ·) := by simp only [same, PMF.bind_const]
    _ = μ.bind fun x => (Common.unif H).map (· + x) := PMF.bind_comm ..
    _ = _ := by rw [funext fun x : H => show (Common.unif H).map (· + x) = _ from unif_map_equiv (Equiv.addRight x), PMF.bind_const]

theorem anotherKey : AnotherKey := by
  intro s w y hy p
  obtain ⟨e, he⟩ := ne_iff.1 hy
  have small : -2 ^ 19 ≤ y e ∧ y e < 2 ^ 19 := by simp only [y, File.centre, sgn]; omega
  have ne : (y e : Fq) ≠ 0 := fun h => by
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 h
    have : y e ≠ 0 := he
    simp only [q] at *; omega
  let f : Mat →+ Fq := AddMonoidHom.mk' (corner · y p) fun A B => by
    simp only [corner_eq, Pi.add_apply, ← sum_add_distrib]
    exact sum_congr rfl fun _ _ => by split <;> ring
  have onto : Surjective f := fun c => by
    refine ⟨fun _ _ k => if k = p - e then (if e ≤ p then 1 else -1) * c / y e else 0, ?_⟩
    simp only [f, AddMonoidHom.mk'_apply, corner_eq, sub_right_inj]
    rw [sum_eq_single e (fun j _ h => by simp [h]) (by simp), if_pos rfl]
    split <;> field_simp
  rw [← unif_map_add (w p), ← unif_onto f onto, PMF.map_comp]; rfl

end Glaze.Game.Named
