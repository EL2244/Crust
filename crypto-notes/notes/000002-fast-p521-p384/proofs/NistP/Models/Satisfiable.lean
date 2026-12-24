import NistP.Models.P521Adx.Base
import NistP.Models.P384Avx512f.Base
import NistP.Models.Vartime.P384Avx512fHalf
import NistP.Models.Vartime.P384Ifma128Half
import NistP.Protocol.VartimeHalfOnly521
import NistP.Protocol.Batch
import NistP.Protocol.Instances
import NistP.Protocol.Sticky
import NistP.Formulas.DoublingRuns
import NistP.Formulas.Doubling.PlaneEntryAffine5m6s
import NistP.Formulas.Lanes.Repr
import NistP.Scalar.WindowInstance
import NistP.Scalar.CombPlain
import NistP.Scalar.CombTestThm
import NistP.Scalar.CombData.P384AdxBase
import NistP.Field.Fma384
import NistP.Inversion.PackedMore
import NistP.Inversion.CountBack
import NistP.Inversion.CountDataHalf
import NistP.Inversion.SymbolWords

/-!
# Hypotheses that can be met

Some theorems take a hypothesis that no other theorem concludes.  Here each of them is met on P-384 or P-521.
-/
set_option exponentiation.threshold 600
set_option maxRecDepth 8000
namespace NistP.Satisfiable
open Formulas

/-! ## Tables of multiples -/

/-- The coordinates of all multiples of a finite point that are finite. -/
theorem exists_multiples {C : Curve} {P : C.Point} (hP : P ≠ 0) :
    ∃ t : ℤ → C.F × C.F, ∀ m : ℤ, m.natAbs % C.n ≠ 0 → IsAff (m • P) (t m).1 (t m).2 := by
  have : ∀ m : ℤ, ∃ e : C.F × C.F, m.natAbs % C.n ≠ 0 → IsAff (m • P) e.1 e.2 := fun m => by
    by_cases h : m • P = 0
    · exact ⟨(0, 0), fun e =>
        (e (Nat.mod_eq_zero_of_dvd (Int.natCast_dvd.1 ((C.zsmul_eq_zero_iff hP m).1 h)))).elim⟩
    · obtain ⟨x, y, e⟩ := exists_isAff h
      exact ⟨(x, y), fun _ => e⟩
  exact ⟨fun m => (this m).choose, fun m => (this m).choose_spec⟩

open Models.P521Adx in
/-- STATUS: Tables exist that hold what the models of `[k]G` on P-521 on 64-bit words read, for both table sizes. -/
theorem adx_entries : ∃ t : Entries, t.Ok (combLooks baseSets 20) ∧ t.Ok (combLooks largeSets 16) := by
  have k : (((combLooks baseSets 20 ++ combLooks largeSets 16).map fun l => (l.tbl, l.low.length)).eraseDups.all
      fun e => (List.range (2 ^ e.2)).all fun i => (e.1.entry i).natAbs % P521.n != 0) = true := by decide +kernel
  have h : ∀ l ∈ combLooks baseSets 20 ++ combLooks largeSets 16, ∀ i < 2 ^ l.low.length,
      (l.tbl.entry i).natAbs % P521.n ≠ 0 := fun l hl i hi => by
    have := List.all_eq_true.1 k (l.tbl, l.low.length) (List.mem_eraseDups.2 (List.mem_map_of_mem hl))
    simpa using List.all_eq_true.1 this i (List.mem_range.2 hi)
  obtain ⟨t, ht⟩ := exists_multiples P521.G_ne_zero
  exact ⟨fun T i => t (T.entry i), fun l hl i hi => ht _ (h l (List.mem_append_left _ hl) i hi),
    fun l hl i hi => ht _ (h l (List.mem_append_right _ hl) i hi)⟩

open Models.P384Avx512f Sched in
/-- STATUS: For every finite point `H` there are tables as the models of P-384 on eight lanes of doubles read them. -/
theorem avx512f_tables {H : P384.Point} (hH : H ≠ 0) :
    (∃ T tab, p384_avx512f_base.TablesOk H T ∧ Stored T tab) ∧ ∃ tab, Half.OddOk H tab := by
  have h : ∀ t < 8, ∀ i < 2 ^ (p384_avx512f_base.tables.getD t default).low.length,
      ((p384_avx512f_base.tables.getD t default).entry i).natAbs % P384.n ≠ 0 := by decide +kernel
  have h' : ∀ h < 2, ∀ i < 128, ((Models.Vartime.tableOf (Half.lowG h 0) (Half.topG h 0)).entry i).natAbs % P384.n ≠ 0 := by
    decide +kernel
  obtain ⟨t, ht⟩ := exists_multiples hH
  exact ⟨⟨fun j i => (p384_avx512f_base.tables.getD j default).entry i • H,
      fun j i => t ((p384_avx512f_base.tables.getD j default).entry i), fun _ _ _ _ => rfl,
      fun j hj i hi => ht _ (h j hj i hi)⟩,
    fun j i => t ((Models.Vartime.tableOf (Half.lowG j 0) (Half.topG j 0)).entry i), fun j hj i hi => ht _ (h' j hj i hi)⟩

/-- STATUS: A table of the 1,024 pairs of five-bit digits of `G` on P-521 exists. -/
theorem digit_table : ∃ tab, Vartime.IsDigitTable tab := by
  have h : ∀ u < 32, ∀ w < 32, (2 * (u : ℕ) - 31 + 2 ^ 265 * (2 * (w : ℕ) - 31) : ℤ).natAbs % P521.n ≠ 0 := by
    decide +kernel
  obtain ⟨t, ht⟩ := exists_multiples P521.G_ne_zero
  exact ⟨t, fun u w => ht _ (h _ (Nat.mod_lt _ (by decide)) _ (Nat.mod_lt _ (by decide)))⟩

/-! ## Coordinates -/

variable (C : Curve) {P : C.Point}

private theorem five_le : 5 ≤ C.n ∧ 5 ≤ C.p := by
  have h2 : 2 ^ 3 ≤ 2 ^ (C.bits - 1) := Nat.pow_le_pow_right two_pos (by have := C.bits_large; omega)
  have := C.n_lower
  have := C.n_lt_p
  omega

private theorem cast_ne {m : ℕ} (h0 : 0 < m) (h : m < 5) : (m : C.F) ≠ 0 := fun e => by
  have := Nat.le_of_dvd h0 ((ZMod.natCast_eq_zero_iff m C.p).1 e)
  have := five_le C
  omega

private theorem small (hP : P ≠ 0) {m : ℤ} (h0 : 0 < m) (h : m < 5) : m • P ≠ 0 := fun e => by
  have := Int.le_of_dvd h0 ((C.zsmul_eq_zero_iff hP m).1 e)
  have := five_le C
  omega

/-- STATUS: Every point has tangent coordinates, and every finite point has a state in the slope plane and
coordinates with a stored line and in Tate's normal form. -/
theorem coordinates : (∃ v, Tangent P v) ∧ (P ≠ 0 → (∃ v, Plane P v) ∧
    (∃ X N Z D S l, Rep.jacLineP P X N Z D S l) ∧ ∃ E G D z, Rep.tateD P E G D z) := by
  have h₂ : (2 : C.F) ≠ 0 := by exact_mod_cast cast_ne C (m := 2) (by omega) (by omega)
  have h₃ : (3 : C.F) ≠ 0 := by exact_mod_cast cast_ne C (m := 3) (by omega) (by omega)
  constructor
  · by_cases hP : P = 0
    · exact ⟨_, 1, 2, 0, 3, rfl, .inl ⟨hP, one_ne_zero, rfl, by norm_num, by norm_num⟩⟩
    · obtain ⟨x, y, h⟩ := exists_isAff hP
      exact ⟨_, x, 2 * y, 1, _, rfl, .inr ⟨x, y, h, one_ne_zero, by ring, by ring, rfl⟩⟩
  intro hP
  obtain ⟨x, y, h⟩ := exists_isAff hP
  have hy : y ≠ 0 := h.y_ne fun e => small C hP (m := 2) (by decide) (by decide) (by rw [two_zsmul]; exact e)
  refine ⟨?_, ⟨x, 2 * y, 1, 3 * x ^ 2 + -3, 1, 0, x, y, h, one_ne_zero, by ring, by ring, by ring⟩,
    (12 * x * y ^ 2 - (3 * x ^ 2 + -3) ^ 2) / (4 * y ^ 2), 2 * y,
    (3 * x ^ 2 + -3) * ((12 * x * y ^ 2 - (3 * x ^ 2 + -3) ^ 2) / (4 * y ^ 2)) / y - 2 * y, 1,
    x, y, h, one_ne_zero, by ring, ?_, ?_⟩
  · obtain ⟨w, t, s, eta, D, e⟩ : ∃ w t s eta D, plane_entry_affine_5m6s.prog.eval [x, y] = [w, t, s, eta, D] :=
      ⟨_, _, _, _, _, rfl⟩
    exact ⟨_, _, _, _, _, _, rfl, plane_entry_affine_5m6s.correct h₂ h₃ ⟨x, y, h, rfl, rfl⟩ e rfl
      (small C hP (by decide) (by decide)) (small C hP (by decide) (by decide)) (small C hP (by decide) (by decide))⟩
  · have : (4 : C.F) ≠ 0 := by rw [show (4 : C.F) = 2 * 2 by norm_num]; exact mul_ne_zero h₂ h₂
    field_simp
  · field_simp; ring

/-- STATUS: The point at infinity and every finite point are represented in the Jacobian sum with masks, and every
finite point in the Jacobian and in the tangent chain. -/
theorem represented : (∃ s, C.jacJoin.Rep s P) ∧
    (P ≠ 0 → (∃ s, C.jacChain.Rep s P) ∧ ∃ s, C.tangentChain.Rep s P) := by
  have fin : ∀ {x y}, IsAff P x y → Curve.Jac.Fin (x, y, 1) P := fun h => ⟨_, _, h, one_ne_zero, by simp, by simp⟩
  constructor
  · by_cases hP : P = 0
    · exact ⟨(1, 1, 0), .inl ⟨hP, rfl⟩⟩
    · obtain ⟨x, y, h⟩ := exists_isAff hP
      exact ⟨_, .inr (fin h)⟩
  intro hP
  obtain ⟨x, y, h⟩ := exists_isAff hP
  exact ⟨⟨_, fin h⟩, (x, 2 * y, 1, 3 * x ^ 2 + -3), x, y, h, one_ne_zero, by simp, by simp, by simp⟩

/-- STATUS: The states of a Jacobian doubling followed by an addition do the steps of a chain. -/
theorem steps_done (s e : C.Jac) {d : ℤ} (he : e.Fin (d • P)) :
    let st : ℕ → C.Jac := fun i => [s, s.dbl, s.dbl.add e].getD i s
    (Op.dbl : Op ℤ).Impl (fun _ => Curve.Jac.Fin) st P 0 ∧ (Op.add d).Impl (fun _ => Curve.Jac.Fin) st P 1 :=
  ⟨fun _ h h0 => Curve.Jac.Fin.dbl h h0, fun _ h ok => Curve.Jac.Fin.add h he ok⟩

/-! ## Batches and sums -/

open Vartime in
/-- STATUS: Weights of 32 odd digits with the first weight 1 are sound for a batch on P-384, and a batch with a
false statement passes for some strings. -/
theorem weights : let W : Form (Fin 2) (Fin (2 ^ 128)) := fun i z => if i = 0 then some 1 else some (oddDigitWeight 4 32 z)
    W.Good params384.n 0 ∧ ∃ D : Fin 2 → P384.Point, D 1 ≠ 0 ∧ Passes D W fun _ => 0 := by
  intro W
  have g := weight_shapes_good.1 params384 (by simp) 4 (by simp)
  refine ⟨⟨fun a x h => ?_, fun i hi => by simpa [W, hi] using g.1⟩,
    ![-(oddDigitWeight 4 32 0) • P384.G, P384.G], P384.G_ne_zero, ![1, oddDigitWeight 4 32 0], ?_, ?_⟩
  · cases h; decide +kernel
  · intro i; fin_cases i <;> rfl
  · simp

example : Models.Vartime.P384Ifma128.Half.Ok (2 ^ 192 + 1) (-3) (2 ^ 192) 0 := by
  unfold Models.Vartime.P384Ifma128.Half.Ok; decide +kernel
example : IsNist params384 ∧ IsNist params521 := ⟨.inl rfl, .inr rfl⟩
example (s : C.Jac) : Vartime.Runs (A := C.Point) [(fun a b => b = Curve.Jac.dbl a, fun P => P + P)] s s.dbl :=
  ⟨_, rfl, rfl⟩

/-! ## Combs -/

open Comb in
/-- The comb of one table of eight teeth with 66 columns on P-521 has one exceptional scalar. -/
example : ((chain (stack 0 [(8, 66)]) 66 66).any fun c => c.wf && c.plain && decide (c.places < 2 ^ 528) &&
    c.onlyFull params521.n 528 && (c.witnesses params521.n 528).length == 1) = true := by decide +kernel
example : Sched.p384_adx_base.isCombFor params384.n Sched.p384_adx_base.recoding 1 1 = true := by decide +kernel

/-! ## Inversion -/

open Inversion in
example : Shadow 50 7 50 57 ∧ State.Fits (2 ^ 56) ⟨57, 2 ^ 55 + 1, 12345⟩ ∧ (∀ k, (periodThree k).off = false) ∧
    halfKind.swapAdd = false := by
  refine ⟨.inr ⟨by decide, .inl (by decide)⟩, by decide, fun k => ?_, rfl⟩
  unfold periodThree; split <;> rfl
open Inversion in
example : posRun [.shift 2, .swap, .add 3, .shift 1] ⟨params384.p, 12, false⟩ ≠ none := by decide +kernel
open Inversion in
example : Half.cert.endsSmall (2 ^ 521) 1 1200 3 = true ∧ ∀ i < 2, Half.cert.sweepsPart 521 1200 3 1 20 160 2 i = true := by
  decide +kernel

/-! ## Multiplication in doubles -/

open Limbs in
/-- The word of a positive normal double with exponent `e`. -/
private def word (e : ℕ) (x : ℚ) : ℕ := (1075 + e) * 2 ^ 52 + ((x / 2 ^ e).num.toNat - 2 ^ 52)

open Limbs in
/-- All 64 products of two elements with limbs at the bound are split as the theorems on P-384 ask. -/
example : let a : ℕ → ℤ := fun i => if i % 2 = 0 then unit384 else 5 - unit384
    ∀ i < 8, ∀ j < 8, let p := a i * a j
      SplitWords rne p (word 48 (rne (p + 3 * 2 ^ 99)))
        (word 0 (rne (p + rne (rne (3 * 2 ^ 99 + 3 * 2 ^ 51) - rne (p + 3 * 2 ^ 99))))) := by
  unfold SplitWords; decide +kernel
open Limbs in
example : let a : ℕ → ℤ := fun i => if i % 2 = 0 then unit384' else 5 - unit384'
    ∀ i < 8, ∀ j < 8, let p := (a i + 5 * level384 i) * (a j + 5 * level384 j)
      OffsetWords rne p (word 48 (rne (p + 3 * 2 ^ 51))) (word 0 (rne (-p + rne (p + 3 * 2 ^ 51)))) := by
  unfold OffsetWords; decide +kernel

end NistP.Satisfiable
