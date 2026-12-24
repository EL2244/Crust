import Quantum.Proof.BuiltOwn
import Quantum.Proof.WalkChainRuleCut
import Moulin.Proof.Chain.DitherCoset
import Moulin.Proof.Gauss.Core.OneJoinBase
import Moulin.Proof.Oracle.Lifted.Base
import Moulin.Proof.Signer.Whole.AlgRingRoot
import Moulin.Proof.Signer.Whole.Base
import MoulinMajority.Proof.ByteGauss
import MoulinMajority.Proof.LinkPlaceBase
import MoulinMajority.Proof.Packed.SizeForms
noncomputable section
namespace MoulinMajority.ByteBlame.Finding.Slice
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open scoped ENNReal

def head (u : Stream) : Fin 192 → Fin 256 := fun i => u (i.castLE (by decide))
theorem head_law : (unif Stream).map head = unif (Fin 192 → Fin 256) := Byte.marginal _ (Fin.castLE_injective _)
theorem read_head (u : Stream) : u.read 0 192 = List.ofFn (head u) := by
  refine List.ext_getElem (by rw [Stream.read, List.length_map, List.length_range, List.length_ofFn]) fun i h _ => ?_
  have l : i < 192 := by rwa [Stream.read, List.length_map, List.length_range] at h
  simp only [Stream.read, List.getElem_map, List.getElem_range, List.getElem_ofFn, Nat.zero_add, nth, head]
  rw [dif_pos (by omega)]; rfl
def Rare {W : Type} (f : W → Stream) : Prop := ∃ e e', e ≠ e' ∧ head (f e) = head (f e')
variable {W : Type} [Fintype W] [inst : Fintype (W → Stream)]
omit [Fintype W] in
theorem pair_mass {e e' : W} (h : e ≠ e') : (unif (W → Stream)).toOuterMeasure {f | head (f e) = head (f e')} ≤ ((256 ^ 192 : ℕ) : ℝ≥0∞)⁻¹ := by
  rw [← Linking.Place.unif_lens (A := W → Stream) (B := Stream) (· e) (fun b f => update f e b) (fun f => update_eq_self ..)
    (fun b f => update_self ..) fun b b' f => update_idem .., PMF.toOuterMeasure_bind_apply]
  refine (ENNReal.tsum_le_tsum fun f => mul_le_mul_right (?_ : _ ≤ ((256 ^ 192 : ℕ) : ℝ≥0∞)⁻¹) _).trans
    (by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul])
  rw [PMF.toOuterMeasure_map_apply]
  have : (fun b => update f e b) ⁻¹' {f | head (f e) = head (f e')} = head ⁻¹' {head (f e')} := by
    ext b; simp [update_of_ne h.symm]
  rw [this, ← PMF.toOuterMeasure_map_apply, head_law, PMF.toOuterMeasure_apply_singleton, PMF.uniformOfFintype_apply, Fintype.card_fun,
    Fintype.card_fin, Fintype.card_fin]
theorem half_pairs (n : ℕ) : 2 * #{x : Fin n × Fin n | x.1 < x.2} ≤ n * n := by
  have e : #{x : Fin n × Fin n | x.1 < x.2} = #{x : Fin n × Fin n | x.2 < x.1} :=
    card_bij' (fun x _ => x.swap) (fun x _ => x.swap) (by simp) (by simp) (by simp) (by simp)
  have d : Disjoint ({x : Fin n × Fin n | x.1 < x.2} : Finset _) ({x : Fin n × Fin n | x.2 < x.1} : Finset _) :=
    disjoint_filter.2 fun x _ h h' => lt_asymm h h'
  have := (card_union_of_disjoint d).symm.trans_le (card_le_univ _)
  simp only [Fintype.card_prod, Fintype.card_fin] at this; omega
theorem count_small {a n : ℕ} (h : 2 * a ≤ n * n) (hn : n ≤ 2 ^ 512 + 2 ^ 300) : a * 2 ^ 512 ≤ 256 ^ 192 := by
  have e : 256 ^ 192 = 2 ^ 512 * 2 ^ 512 * 2 ^ 512 := by rw [← pow_add, ← pow_add, show 256 = 2 ^ 8 from rfl, ← pow_mul]
  have l : 4 * 2 ^ 300 ≤ 2 ^ 512 := by
    rw [show 4 = 2 ^ 2 from rfl, ← pow_add]; exact @Nat.pow_le_pow_right 2 (by decide) (2 + 300) 512 (by omega)
  rw [e]; generalize 2 ^ 512 = p at *; generalize 2 ^ 300 = r at *
  have := Nat.mul_le_mul hn hn
  exact Nat.mul_le_mul_right _ (by nlinarith)
theorem rare_mass (hn : Fintype.card W ≤ 2 ^ 512 + 2 ^ 300) :
    (unif (W → Stream)).toOuterMeasure {f | Rare f} ≤ .ofReal (1 / 2 ^ 512) := by
  let i := Fintype.equivFin W; let P : Finset (Fin (Fintype.card W) × Fin (Fintype.card W)) := {x | x.1 < x.2}
  have sub : {f : W → Stream | Rare f} ⊆ ⋃ x ∈ P, {f | head (f (i.symm x.1)) = head (f (i.symm x.2))} := by
    rintro f ⟨e, e', n, h⟩
    rcases lt_trichotomy (i e) (i e') with l | l | l
    · exact Set.mem_biUnion (x := (i e, i e')) (by simpa [P] using l) (by simpa using h)
    · exact (n (i.injective l)).elim
    · exact Set.mem_biUnion (x := (i e', i e)) (by simpa [P] using l) (by simpa using h.symm)
  refine le_trans (MeasureTheory.measure_mono (μ := (unif (W → Stream)).toOuterMeasure) sub)
    ((MeasureTheory.measure_biUnion_finset_le (μ := (unif (W → Stream)).toOuterMeasure) P _).trans ?_)
  refine (sum_le_card_nsmul P _ _ fun x m => pair_mass fun e => (mem_filter.1 m).2.ne (i.symm.injective e)).trans ?_
  have c := count_small (half_pairs (Fintype.card W)) hn
  have e : ENNReal.ofReal (1 / 2 ^ 512) = ((2 ^ 512 : ℕ) : ℝ≥0∞)⁻¹ := by
    rw [one_div, ENNReal.ofReal_inv_of_pos (by positivity), ← ENNReal.ofReal_natCast, Nat.cast_pow, Nat.cast_ofNat]
  have p1 : 0 < 2 ^ 512 := Nat.pow_pos (by decide)
  have p2 : 0 < 256 ^ 192 := Nat.pow_pos (by decide)
  rw [e, nsmul_eq_mul]
  generalize 2 ^ 512 = p at *; generalize 256 ^ 192 = D at *
  rw [← div_eq_mul_inv, ENNReal.div_le_iff (by exact_mod_cast p2.ne') (ENNReal.natCast_ne_top _), mul_comm, ← div_eq_mul_inv,
    ENNReal.le_div_iff_mul_le (.inl (by exact_mod_cast p1.ne')) (.inl (ENNReal.natCast_ne_top _))]
  exact_mod_cast c
end MoulinMajority.ByteBlame.Finding.Slice
