import Refine.Freshet.Statement.Prepare.Sound
import Freshet.Proof.RowsRaw
import Refine.Freshet.Proof.Game.Rows
import Refine.Freshet.Witness.Calls
import Freshet.Witness.Design
/-! # A setting of the game from Hello on -/
noncomputable section
namespace Refine.Freshet.Whole.Sound
open Aeneas Aeneas.Std Common Rust freshet Spec Prepare Classical Function
open Refine.Nilas.Code (standardAnswers setFrom_setNo)
open Refine.Nilas.Witness (vecOf vecOf_bytes)
open Refine.RangeKeys.Witness (quiet quiet_lengths)
open _root_.Freshet

/-- FIPS 204 on the hashes X, beside hashes and ML-KEM that give zeros. -/
def standard (X : Fips204.Xof) : Oracles :=
  let A := standardAnswers X
  ⟨{ quiet with h := A.h, mat := A.mat, keygen := A.keygen, sign := A.sign, verify := A.verify }, fun _ _ => 0⟩
theorem standard_lengths (X : Fips204.Xof) : Refine.RangeKeys.Code.Lengths (standard X).toRange :=
  have s := Code.standard_sized X
  ⟨quiet_lengths.kemKey, quiet_lengths.encaps, quiet_lengths.decaps, s.keys, s.once, s.made, s.full, s.taken⟩
theorem standard_is (X : Fips204.Xof) : Refine.Nilas.IsStandard X (standard X).toRange.toOracles where
  h _ _ := rfl
  mat ρ A h := by
    show Fips204.matrixOf X.G _ ρ = _
    rw [Fips204.matrixOf, Fips204.expandA_congr (X := ⟨fun _ _ => 0, X.G⟩) (X' := X) rfl, Option.mem_def.1 h]; rfl
  keygen s _ := by simp only [standard, standardAnswers, setFrom_setNo]
  sign s _ _ _ := by simp only [standard, standardAnswers, setFrom_setNo]
  verify s _ _ _ := by
    simp only [standard, standardAnswers, if_neg (Refine.Nilas.Code.not_zero s), setFrom_setNo, decide_eq_true_eq]
  stock _ _ _ := by simp only [standard, standardAnswers, if_true, decide_eq_true_eq]

variable [Lock]
/-- The element with these nine coordinates. -/
def gathered : (Fin 9 → Fq) →ₗ[Fq] F := Fintype.linearCombination Fq fun k : Fin 9 => U ^ k.val
theorem gathered_eq (v : Fin 9 → Fq) : ofVals (.ofFn v) 0 = gathered v := by
  rw [ofVals, gathered, Fintype.linearCombination_apply, Finset.sum_range]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Nat.zero_add, getElem!_pos _ _ (by simp), List.getElem_ofFn, Algebra.smul_def, ← map_natCast (algebraMap Fq F), ZMod.natCast_zmod_val]
theorem gathered_bijective : Bijective gathered := by
  refine (Nat.bijective_iff_surjective_and_card _).2 ⟨fun y => ?_, ?_⟩
  · obtain ⟨a, -, rfl⟩ := Lock.onto y
    refine ⟨fun k => (a.val[k.val]!.val : Fq), ?_⟩
    rw [gathered, Fintype.linearCombination_apply, Refine.QuorumLock.elem, Finset.sum_range]
    exact Finset.sum_congr rfl fun k _ => by rw [Algebra.smul_def, map_natCast]
  · rw [Nat.card_fun, Nat.card_zmod, Nat.card_fin, Nat.card_eq_fintype_card, fieldExists.2]
def coords : F ≃ₗ[Fq] (Fin 9 → Fq) := (LinearEquiv.ofBijective gathered gathered_bijective).symm

omit [Lock] in
theorem span_le (s : Spec.Setting) : s.span ≤ 1024 := by unfold Setting.span; split_ifs <;> omega
omit [Lock] in
theorem settingMet : SettingMet := by
  refine ⟨fun X => ⟨standard X, ⟨standard_lengths X, fun _ _ => by norm_num [standard]⟩, standard_is X⟩, fun s hw ok => ?_⟩
  have hf : s.f + 1 ≤ s.n := by have := ok.1; unfold Setting.f; omega
  obtain ⟨w, mem, hL, hb, h1, h2, h3, h4, rows⟩ := Code.rowsMet s
  refine ⟨(Finset.exists_subset_card_eq (s := Finset.univ) (by simpa using Nat.le_of_succ_le hf)).imp fun _ h => h.2, w, mem, hL, ?_⟩
  intro C K U span sn sk frame domain lasting SK keygen sign O hC k1 k16 l1 l2 hn hk hO
  have big := usize_big
  have top := span_le s
  have views : 1 ≤ K * span ∧ K * span ≤ 16 * span := ⟨Nat.mul_pos k1 l1, Nat.mul_le_mul_right _ k16⟩
  let sh : prepare.shape.Shape := ⟨vecOf [1], 0#u64, ⟨.ofNat _ (K * span)⟩, ⟨.ofNat _ span⟩, ⟨.ofNat _ sn⟩, ⟨.ofNat _ sk⟩, 0#u8⟩
  have e : shapeOf sh = ⟨[1], 0, K * span, span, sn, sk, 0⟩ := by
    rw [shapeOf, vecOf_bytes (by simp only [List.length_singleton]; omega), usize_mk_val _ (by omega), usize_mk_val _ (by omega),
      usize_mk_val _ (by omega), usize_mk_val _ (by omega)]
    rfl
  obtain ⟨-, fit, near, -⟩ := rows span (hL ▸ l2)
  refine ⟨fun _ => sh, coords.toLinearMap, calls, ⟨hw, ok, hC, ⟨k1, l1⟩, ⟨hb, h1, h2, h3, h4⟩, fun κ => ?_, fun y => ?_, coords.surjective, hO.1, hO.2,
    calls_run⟩, fit, Witness.Design.imageE_bounds.1, near, Rows.rowsRawNear_core.2.1, Rows.rowsRawNear_core.1 w mem, ⟨(0, 0)⟩, ⟨Fin.castLEEmb hf⟩,
    fun _ => pure ⟨0#usize, Code.slice [], Code.slice [], Code.slice []⟩, 0, 0, 0, fun _ => ⟨trivial, trivial, trivial⟩⟩
  · refine ⟨?_, by rw [e]; rfl, fun _ _ => rfl⟩
    rw [e]
    refine ⟨⟨_, if_neg ?_⟩, by simp, by simp, hn, hk⟩
    show ¬ (K * span = 0 ∨ span = 0 ∨ s.span < span ∨ 16 * span < K * span ∨ 2 ^ 64 ≤ 0 + K * span)
    omega
  · rw [gathered_eq]
    exact (LinearEquiv.ofBijective gathered gathered_bijective).apply_symm_apply y

end Refine.Freshet.Whole.Sound
