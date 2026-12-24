import LargeFew.Proof.Guess.Ring
import LargeTables.Proof.Rings.Check
import Mathlib.RingTheory.Trace.Basic

/-! # The wide rings exist -/
noncomputable section
namespace LargeFew.Witness
open Finset Function Classical Polynomial Module LargeFew.Guess

/-- The ring is a Galois ring with its trace: it maps onto the field of 2^w elements, with the even elements as the kernel, and the traces agree modulo 2. -/
def Galois {w s : ℕ} (R : Wide w s) : Prop := R.tr = Algebra.trace _ _ ∧ ∃ red : R.P →+* GaloisField 2 w, Surjective red ∧ (∀ y, red y = 0 ↔ 2 ∣ y) ∧
  ∀ y, Algebra.trace (ZMod 2) _ (red y) = (R.tr y).val

theorem exists_galois (w s : ℕ) (hw : w ≠ 0) : ∃ R : Wide w s, Galois R := by
  let A := ZMod (2 ^ (64 + s))
  let red : A →+* ZMod 2 := ZMod.castHom (dvd_pow_self 2 (by omega)) _
  have redv (a : A) : red a = a.val := by rw [ZMod.castHom_apply, ZMod.natCast_val]
  have onto : Surjective red := fun y => ⟨y.val, by rw [map_natCast, ZMod.natCast_zmod_val]⟩
  have ker (a : A) (h : red a = 0) : 2 ∣ a := by simpa using dvd_of_val (m := 1) (by simpa using (ZMod.natCast_eq_zero_iff _ _).1 (redv a ▸ h))
  obtain ⟨g, red', hm, -, hd, onto', ker', sq⟩ := SeedEngine.Witness.exists_step red onto ker (GaloisField 2 w)
  rw [GaloisField.finrank 2 hw] at hd
  let b : Basis (Fin w) A (AdjoinRoot g) := (AdjoinRoot.powerBasis' hm).basis.reindex (finCongr (by rw [AdjoinRoot.powerBasis'_dim, hd]))
  have : Fintype (AdjoinRoot g) := Fintype.ofEquiv _ b.equivFun.symm.toEquiv
  have nil : IsNilpotent ((2 : ℕ) : AdjoinRoot g) := ⟨64 + s, by
    have := congrArg (algebraMap A (AdjoinRoot g)) (two_pow_self (m := 64 + s))
    rwa [map_pow, map_ofNat, map_zero] at this⟩
  have down (y : AdjoinRoot g) : red' y = ∑ i, red (b.repr y i) • red' (b i) := by
    conv_lhs => rw [← b.sum_repr y]
    simp only [map_sum, Algebra.smul_def, map_mul, sq]
  let c : Basis (Fin w) (ZMod 2) (GaloisField 2 w) := basisOfTopLeSpanOfCardEqFinrank (fun i => red' (b i)) (fun y _ => by
    obtain ⟨y, rfl⟩ := onto' y
    rw [down]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)) (by rw [Fintype.card_fin, GaloisField.finrank 2 hw])
  have hc (i) : c i = red' (b i) := congrFun (coe_basisOfTopLeSpanOfCardEqFinrank ..) i
  have rep (y : AdjoinRoot g) (i) : c.repr (red' y) i = red (b.repr y i) := by
    rw [down]; simp only [← hc]; exact c.repr_sum_self _ ▸ rfl
  refine ⟨⟨AdjoinRoot g, b, fun y hy => LargeTables.Proof.unit_of_red (p := 2) red' onto' ker' nil fun z => hy (ker' y z), Algebra.trace _ _⟩,
    rfl, red', onto', fun y => ⟨ker' y, ?_⟩, fun y => ?_⟩
  · rintro ⟨t, rfl⟩
    rw [map_mul, map_ofNat, CharTwo.two_eq_zero (R := GaloisField 2 w), zero_mul]
  · show _ = ((Algebra.trace A _ y).val : ZMod 2)
    rw [← redv, Algebra.trace_eq_matrix_trace c, Algebra.trace_eq_matrix_trace b, Matrix.trace, Matrix.trace, map_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [Matrix.diag_apply, Matrix.diag_apply, Algebra.leftMulMatrix_eq_repr_mul, Algebra.leftMulMatrix_eq_repr_mul, hc, ← map_mul, rep]

variable {w s : ℕ} {R : Wide w s}
/-- Some element has the trace 1. -/
theorem Galois.one (h : Galois R) : ∃ u, R.tr u = 1 := by
  obtain ⟨-, red, onto, -, tr⟩ := h
  obtain ⟨x, hx⟩ := Algebra.trace_surjective (ZMod 2) (GaloisField 2 w) 1
  obtain ⟨y, rfl⟩ := onto x
  have odd : (R.tr y).val.Coprime (2 ^ (64 + s)) := Nat.Coprime.pow_right _ ((Nat.coprime_two_right).2 (ZMod.natCast_eq_one_iff_odd.1 ((tr y).symm.trans hx)))
  obtain ⟨v, hv⟩ := ((ZMod.isUnit_iff_coprime _ _).2 odd).exists_left_inv
  exact ⟨v • y, by rw [map_smul, smul_eq_mul, ← hv, ZMod.natCast_zmod_val]⟩
theorem number_top {u : R.P} (h : R.tr u = 1) : R.number (2 ^ 63 * u) = 2 ^ 63 := by
  have : (2 : R.P) ^ 63 * u = ((2 : ZMod (2 ^ (64 + s))) ^ 63) • u := by rw [Algebra.smul_def, map_pow, map_ofNat]
  rw [Wide.number, this, map_smul, h, smul_eq_mul, mul_one, ← low_eq (Nat.le_add_right 64 s), map_pow, map_ofNat]
theorem isUnit_of_tr {u : R.P} (h : R.tr u = 1) : IsUnit u := R.unit u fun ⟨y, e⟩ => by
  have := number_top h
  rw [e, ← mul_assoc, ← pow_succ] at this
  exact not_dvd_of_number (by rw [this]; decide) (dvd_mul_right _ _)

/-- **A Galois ring with its trace exists** for each number of digits from 1 on, among them 5, 6 and 8, and each s. Some unit u has the trace 1, so an error 2^63 u
in the top digit makes the number false. -/
theorem someRing (w s : ℕ) (hw : w ≠ 0) : ∃ R : Wide w s, Galois R ∧ ∃ u, IsUnit u ∧ R.tr u = 1 ∧ R.number (2 ^ 63 * u) ≠ 0 :=
  let ⟨R, h⟩ := exists_galois w s hw; let ⟨u, e⟩ := h.one
  ⟨R, h, u, isUnit_of_tr e, e, by rw [number_top e]; decide⟩

end LargeFew.Witness
