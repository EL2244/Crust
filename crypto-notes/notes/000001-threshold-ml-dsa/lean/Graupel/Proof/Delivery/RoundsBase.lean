import Graupel.Proof.BindSlot
import Graupel.Proof.HeadPoly
import Graupel.Proof.RangeWitBase
import Graupel.Proof.RoundLemma
import Graupel.Proof.RowsField
import Graupel.Proof.Top.KeyWorld
import Graupel.Proof.TwoSignCoreEarly
import Graupel.Proof.TwoSignLabelAll
import Graupel.Proof.TwoSignLockNine
import Graupel.Proof.TwoSignLockTen
import Graupel.Proof.TwoSignSetCount
import Graupel.Proof.TwoSignTableAll
import Graupel.Proof.TwoSignTopShape
import Graupel.Proof.TwoUpFit
import Graupel.Proof.TwoWholeWidePlan
/-! # Graupel: within their room in the clear, z and the second part meet the tests of FIPS 204

Each signer rounds its share once, so the sum of the rounded shares is off from the sum in the clear by at most half a
unit for each signer. The challenge times s1 and the offset add at most 196 and 4 to each coefficient of z. -/
noncomputable section
namespace Graupel.Luck.Ideal
open Classical Finset Function Common

/-- One rounding is off by at most half a unit. -/
theorem out_near (k : ℕ) (C d : ℤ) : |(2 ^ k : ℝ) * roundGrid k C d - C - d| ≤ 2 ^ k / 2 := by
  obtain ⟨h1, h2⟩ := (Proof.Round.out_iff (k := k) (C := C) (d := d) (y := roundGrid k C d)).1 rfl
  push_cast at h1 h2
  rw [abs_le]; constructor <;> linarith
theorem isLeast_iff {S : Finset Party} (hS : S.Nonempty) {j : Party} (hj : j ∈ S) :
    IsLeast (S : Set Party) j ↔ j = S.min' hS :=
  ⟨fun h => le_antisymm (h.2 (Finset.mem_coe.2 (S.min'_mem hS))) (S.min'_le j hj),
    fun h => h ▸ ⟨Finset.mem_coe.2 (S.min'_mem hS), fun x hx => S.min'_le x (Finset.mem_coe.1 hx)⟩⟩
/-- The sum of the signers' rounded shares, where the least signer holds round (2 ^ k X), is X plus the sum of the noise
over 2 ^ k, off by at most #S / 2 + 1 / 2 ^ (k + 1). -/
theorem sum_rounded {S : Finset Party} (hS : S.Nonempty) (k : ℕ) (X : ℝ) (d : Party → ℤ) :
    |(∑ j ∈ S, (roundGrid k (if IsLeast (S : Set Party) j then round (2 ^ k * X) else 0) (d j) : ℝ)) -
      (X + ∑ j ∈ S, (d j : ℝ) / 2 ^ k)| ≤ #S / 2 + 1 / 2 ^ (k + 1) := by
  set C : Party → ℤ := fun j => if IsLeast (S : Set Party) j then round (2 ^ k * X) else 0 with hCdef
  have hC : ∑ j ∈ S, (C j : ℝ) = round (2 ^ k * X) := by
    rw [Finset.sum_eq_single (S.min' hS)]
    · simp only [hCdef, (isLeast_iff hS (S.min'_mem hS)).2 rfl, if_true]
    · intro j hj hne
      simp only [hCdef, (isLeast_iff hS hj).not.2 hne, if_false, Int.cast_zero]
    · intro h; exact absurd (S.min'_mem hS) h
  have tot : |∑ j ∈ S, ((2 ^ k : ℝ) * roundGrid k (C j) (d j) - C j - d j)| ≤ #S * (2 ^ k / 2) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have := Finset.sum_le_card_nsmul S _ _ fun j (_ : j ∈ S) => out_near k (C j) (d j)
    simpa using this
  have r : |(round (2 ^ k * X) : ℝ) - 2 ^ k * X| ≤ 1 / 2 := by rw [abs_sub_comm]; exact abs_sub_round _
  have split : ∑ j ∈ S, ((2 ^ k : ℝ) * roundGrid k (C j) (d j) - C j - d j) =
      2 ^ k * ∑ j ∈ S, (roundGrid k (C j) (d j) : ℝ) - ∑ j ∈ S, (C j : ℝ) - ∑ j ∈ S, (d j : ℝ) := by
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.mul_sum]
  rw [split, hC] at tot
  have pk : (0 : ℝ) < 2 ^ k := by positivity
  rw [← Finset.sum_div]
  set Y := ∑ j ∈ S, (roundGrid k (C j) (d j) : ℝ)
  set D := ∑ j ∈ S, (d j : ℝ)
  have key : |Y - (X + D / 2 ^ k)| * 2 ^ k ≤ #S * (2 ^ k / 2) + 1 / 2 := by
    have e : (Y - (X + D / 2 ^ k)) * 2 ^ k = (2 ^ k * Y - round (2 ^ k * X) - D) + (round (2 ^ k * X) - 2 ^ k * X) := by
      field_simp; ring
    have m : |Y - (X + D / 2 ^ k)| * 2 ^ k = |(Y - (X + D / 2 ^ k)) * 2 ^ k| := by rw [abs_mul, abs_of_pos pk]
    rw [m, e]
    exact (abs_add_le _ _).trans (add_le_add tot r)
  have : |Y - (X + D / 2 ^ k)| ≤ (#S * (2 ^ k / 2) + 1 / 2) / 2 ^ k := (le_div_iff₀ pk).2 key
  refine this.trans (le_of_eq ?_)
  rw [pow_succ]; field_simp
/-- A product with a ring element whose coefficients have absolute values summing to at most a, by a vector whose
coefficients have size at most B. -/
theorem abs_ringMul_le {n : ℕ} (a : Fin 256 → ℤ) (v : Vec n ℤ) {B : ℤ} (hv : ∀ i, |v i| ≤ B) (j : Fin n) (k : Fin 256) :
    |ringMul a v j k| ≤ (∑ m, |a m|) * B := by
  unfold ringMul
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ e, |(if e ≤ k then a (k - e) else -a (k - e)) * v (finProdFinEquiv (j, e))|
      ≤ ∑ e, |a (k - e)| * B := Finset.sum_le_sum fun e _ => by
        rw [abs_mul]
        have h1 : |(if e ≤ k then a (k - e) else -a (k - e))| = |a (k - e)| := by split_ifs <;> simp [abs_neg]
        rw [h1]; exact mul_le_mul_of_nonneg_left (hv _) (abs_nonneg _)
    _ = (∑ m, |a m|) * B := by
        rw [← Finset.sum_mul]; congr 1
        exact Fintype.sum_equiv (Equiv.subLeft k) _ _ (fun e => rfl)
theorem abs_scale_le {n : ℕ} (c : Fin 256 → ℤ) (v : Vec n ℤ) {B : ℤ} (hv : ∀ i, |v i| ≤ B) (i : Fin (n * 256)) :
    |scale c v i| ≤ (∑ m, |c m|) * B := by
  have := abs_ringMul_le (fun k => ((c k : ℤ) : ℤ)) v hv i.divNat i.modNat
  simpa [scale] using this
theorem scale_modq {n : ℕ} (c : Fin 256 → ℤ) (v : Vec n ℤ) : scale c (modq v) = modq (scale c v) := by
  funext i
  simp only [scale, ringMul, modq]
  push_cast [apply_ite]
  rfl
/-- The ring element X ^ g has one coefficient ±1. -/
theorem mono_sum (g : ZMod 512) :
    ∑ k : Fin 256, |(if g.val = k.val then 1 else if g.val = k.val + 256 then -1 else 0 : ℤ)| ≤ 2 := by
  have one (f : Fin 256 → Prop) [DecidablePred f] (h : ∀ a b, f a → f b → a = b) : ∑ k : Fin 256, (if f k then (1 : ℤ) else 0) ≤ 1 := by
    rw [Finset.sum_boole]
    exact_mod_cast Finset.card_le_one.2 fun a ha b hb => h a b (Finset.mem_filter.1 ha).2 (Finset.mem_filter.1 hb).2
  calc ∑ k : Fin 256, |(if g.val = k.val then 1 else if g.val = k.val + 256 then -1 else 0 : ℤ)|
      ≤ ∑ k : Fin 256, ((if g.val = k.val then (1 : ℤ) else 0) + (if g.val = k.val + 256 then 1 else 0)) :=
        Finset.sum_le_sum fun k _ => by split_ifs <;> simp
    _ ≤ 1 + 1 := by
        rw [Finset.sum_add_distrib]
        exact add_le_add (one _ fun a b ha hb => Fin.ext (ha.symm.trans hb)) (one _ fun a b ha hb => Fin.ext (by omega))
    _ = 2 := by norm_num
end Graupel.Luck.Ideal
