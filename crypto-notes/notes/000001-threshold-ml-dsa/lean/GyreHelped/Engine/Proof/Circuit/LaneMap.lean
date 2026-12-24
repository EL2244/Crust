import GyreHelped.Engine.Proof.Circuit.Natural
import GyreHelped.Engine.Proof.Circuit.Clear
import GyreHelped.Engine.Proof.Circuit.Rounds
/-! # The circuit lane by lane

Run in the clear, the value at lane `s` of each show depends on the tape only through its lane `s`: it is the value of the
same show on one lane's values, with the public map `proj s`. So each lane can be studied alone, along the common answers. -/
noncomputable section
namespace GyreHelped.Engine.Circuit
open Classical Finset Function Common
open Ahead (BitPlace TritPlace)

section Map
variable {κ : ℕ} {S S' : Type} [AddCommGroup S] [Module Fq S] [AddCommGroup S'] [Module Fq S'] {f : S →ₗ[Fq] S'}
  {pub : (Fin κ → Fq) →ₗ[Fq] S} {pub' : (Fin κ → Fq) →ₗ[Fq] S'} (hp : ∀ c, f (pub c) = pub' c)
  (step : Fin 3 → Fq → Fq → Fq → Fq) (A : Mat) {τ : ℕ → S} {τ' : ℕ → S'} (hF : ∀ p, f (fresh τ p) = fresh τ' p)
  (hM : ∀ k, f (mask κ τ k) = mask κ τ' k) (an : Ans κ)
include hp hF hM

private theorem hs' (x : Lin κ S) (k : Kept) (o : Fin κ → Fq) :
    f (sumVal pub x (mask κ τ k) o) = sumVal pub' (x.map f) (mask κ τ' k) o := by rw [map_sumVal hp, hM]
private theorem hK' (r : S) (o : Fin κ → Fq) : f (kept pub r o) = kept pub' (f r) o := map_kept hp r o

theorem map_sh1 (n : N1) : (sh1 (κ := κ) τ n).map f = sh1 (κ := κ) τ' n := by
  rcases n with p | p | t <;> simp only [sh1, map_prodShow, map_prodKept, hF, hM]
theorem map_sh2 (n : N2) : (sh2 pub τ an n).map f = sh2 pub' τ' an n := by
  rcases n with p | ⟨c, h⟩ | t
  · simp only [sh2, map_prodShow, hF, a2, hK' hp hF hM, hM]
  · simp only [sh2, sums, map_keepShow hp, hM, Lin.map_ite, Lin.map_add', Lin.map_ofPub, Lin.map_total, Lin.map_zero',
      map_bitLin, bitL, hF]
  · simp only [sh2, map_prodKept, hF, tt2, hK' hp hF hM, hM, map_add, map_smul, hp]
theorem map_sh3 (n : N3) : (sh3 pub τ an n).map f = sh3 pub' τ' an n := by
  simp only [sh3, map_prodKept, hF, hM, sumH, hs' hp hF hM, sums, Lin.map_ite, Lin.map_add', Lin.map_ofPub, Lin.map_total,
    Lin.map_zero', map_bitLin, bitL]
theorem map_sh4 (c : Cand) : (sh4 pub τ an c).map f = sh4 pub' τ' an c := by
  simp only [sh4, map_prodShow, timesH, hK' hp hF hM, hM]
theorem map_vals (n : N5) : (vals pub τ an n).map f = vals pub' τ' an n := by
  rcases n with i | k | i <;> simp only [vals, mLin, tritL, a2, xBit, rBit, bitL, Lin.map_ite, Lin.map_add', Lin.map_sub',
    Lin.map_ofPub, Lin.map_total, Lin.map_zero', map_bitLin, map_tritLin, map_pickedLin, hF, hK' hp hF hM, hM]
theorem map_sh5 (n : N5) : (sh5 pub τ an n).map f = sh5 pub' τ' an n := by
  simp only [sh5, map_keepShow hp, map_vals hp hF hM, hM]
theorem map_sh6 (k : NK) : (sh6 pub A τ an k).map f = sh6 pub' A τ' an k := by
  simp only [sh6, dLin, map_toShow hp, Lin.map_add', Lin.map_smul', Lin.map_ofHeld, Lin.map_ofPub, map_sub, map_smul,
    map_matAct, shortH, RH, hs' hp hF hM, map_vals hp hF hM, m'Lin, uLin, tritL, a2, bitL, Lin.map_total,
    Lin.map_zero', map_bitLin, map_tritLin, hF, hK' hp hF hM, hM]
  all_goals rfl
theorem map_form0 (k : NK) : (form0 τ an k).map f = form0 τ' an k := by
  simp only [form0, rBit, Lin.map_add', Lin.map_ofPub, Lin.map_total, map_pickedLin, hF]
theorem map_form1 (k : NK) : (form1 τ an step k).map f = form1 τ' an step k := by
  simp only [form1, tb0, rBit, Lin.map_add', Lin.map_ofPub, Lin.map_total, map_pickedLin, map_bitLin, hF]
theorem map_form2 (k : NK) : (form2 τ an step k).map f = form2 τ' an step k := by
  simp only [form2, tb1, rBit, bitL, Lin.map_add', Lin.map_sub', Lin.map_ofPub, Lin.map_total, map_pickedLin, map_bitLin, hF]
theorem map_eLin (k : NK) : (eLin τ an step k).map f = eLin τ' an step k := by
  simp only [eLin, tb1, tb2, rBit, bitL, Lin.map_add', Lin.map_sub', Lin.map_total, map_pickedLin, map_bitLin, hF]
theorem map_sh7 (k : NK) : (sh7 pub τ an k).map f = sh7 pub' τ' an k := by
  simp only [sh7, map_keepShow hp, map_form0 hp hF hM, hM]
theorem map_sh8 (k : NK) : (sh8 pub τ an k).map f = sh8 pub' τ' an k := by
  simp only [sh8, map_prodShow, testAH, hK' hp hF hM, hM, hs' hp hF hM, map_form0 hp hF hM]
theorem map_sh9 (k : NK) : (sh9 pub step τ an k).map f = sh9 pub' step τ' an k := by
  simp only [sh9, map_keepShow hp, map_form1 hp step hF hM, hM]
theorem map_sh10 (k : NK) : (sh10 pub step τ an k).map f = sh10 pub' step τ' an k := by
  simp only [sh10, map_prodShow, testAH, hK' hp hF hM, hM, hs' hp hF hM, map_form1 hp step hF hM]
theorem map_sh11 (k : NK) : (sh11 pub step τ an k).map f = sh11 pub' step τ' an k := by
  simp only [sh11, map_keepShow hp, map_form2 hp step hF hM, hM]
theorem map_sh12 (k : NK) : (sh12 pub step τ an k).map f = sh12 pub' step τ' an k := by
  simp only [sh12, map_prodShow, testAH, hK' hp hF hM, hM, hs' hp hF hM, map_form2 hp step hF hM]
theorem map_sh13 (k : NK) : (sh13 pub step τ an k).map f = sh13 pub' step τ' an k := by
  simp only [sh13, map_keepShow hp, map_eLin hp step hF hM, hM]
theorem map_outOf : (outOf pub step τ an).map f = outOf pub' step τ' an := by
  simp only [outOf, Out.map, Function.comp_def, map_add, hp, RH, xiH, hs' hp hF hM, map_vals hp hF hM, map_toShow hp,
    map_eLin hp step hF hM, mLin, tritL, a2, bitL, Lin.map_add', Lin.map_total, Lin.map_ofPub, map_tritLin, map_bitLin, hF,
    hK' hp hF hM, hM]
  all_goals rfl
end Map
end GyreHelped.Engine.Circuit
