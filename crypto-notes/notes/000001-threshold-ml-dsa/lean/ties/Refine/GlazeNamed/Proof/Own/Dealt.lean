import Refine.GlazeNamed.Statement.Own
import Glaze.Proof.Spectrum
/-! # A dealt key lies in the ranges of the crate -/
noncomputable section
namespace Refine.Glaze.Play
open Rust
open Common (Bytes Pair)
open _root_.Glaze (Elt value avg sd Checked)
open _root_.Glaze.Proof (avg_value_sq)
open _root_.Glaze.Game hiding Pool Coins Four Coin Block Setting Series Shape

theorem sq_listed (v : Fin 256 → ℤ) : ((sq (Vector.ofFn v).toList : ℤ) : ℝ) = ∑ k, (v k : ℝ) ^ 2 := by
  rw [sq, Vector.toList_ofFn, List.map_ofFn, List.sum_ofFn]; simp only [Function.comp]; push_cast; rfl
theorem sq_vec (v : Vector ℤ 256) : ((sq v.toList : ℤ) : ℝ) = ∑ k : Fin 256, (v[k] : ℝ) ^ 2 := by
  rw [← sq_listed, show (Vector.ofFn fun k : Fin 256 => v[k]) = v from Vector.ext fun k hk => by simp]
/-- An element whose values at the roots are at most c has squared length at most c^2. -/
theorem short_of_values {e : Elt} {c : ℝ} (h : ∀ j, ‖value e j‖ ≤ c) : ∑ k, e k ^ 2 ≤ c ^ 2 := by
  rw [← avg_value_sq, avg, div_le_iff₀ (by norm_num)]
  refine (Finset.sum_le_card_nsmul _ _ (c ^ 2) fun j _ => pow_le_pow_left₀ (norm_nonneg _) (h j) 2).trans (le_of_eq ?_)
  simp [mul_comm]
theorem value_le {k c e : ℝ} {z : ℂ} (hc : 0 < c) (hk : c ≤ k) (h : ‖k * z - 1‖ ≤ e) : ‖z‖ ≤ (1 + e) / c := by
  have : k * ‖z‖ ≤ 1 + e := by
    have := norm_add_le (k * z - 1) 1
    rw [sub_add_cancel, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hc.le.trans hk), norm_one] at this
    linarith
  rw [le_div_iff₀ hc]
  nlinarith [norm_nonneg z]
theorem scaled_le {D : ℕ} {v : Vector ℤ 256} {c : ℝ} {b : ℤ} (h : ∀ j, ‖value (fun e => D * (v[e] : ℝ) / 2 ^ 96) j‖ ≤ c) (hb : (2 ^ 96 * c) ^ 2 ≤ b) :
    (D : ℤ) ^ 2 * sq v.toList ≤ b := by
  have := short_of_values h
  simp only [div_pow, mul_pow, ← Finset.sum_div, ← Finset.mul_sum] at this
  rw [div_le_iff₀ (by positivity), ← sq_vec] at this
  have : ((D : ℝ)) ^ 2 * (sq v.toList : ℤ) ≤ b := by rw [mul_pow] at hb; linarith
  exact_mod_cast this

theorem dealtIn : DealtIn := by
  intro ρ row shape x κ sharp pass
  have facts : ∀ ρ ∈ rows, (1 ≤ ρ.D ∧ ρ.D < 2 ^ 23) ∧ Gauss.Fits (Spec.variance ρ 0) (Spec.variance ρ 2) 5 6 ∧
      (∀ b, 0 < (Spec.variance ρ b).1 ∧ (Spec.variance ρ b).1 < 2 ^ 50 ∧ 0 < (Spec.variance ρ b).2 ∧ (Spec.variance ρ b).2 < 2 ^ 31 ∧
        (Spec.variance ρ b).1 ≤ 2 ^ 32 * (Spec.variance ρ b).2) ∧ 0 < ρ.T' ∧ 0 < ρ.bt ∧ ρ.bt ≤ 2000 ∧ 256 * ρ.T' ≤ ρ.dev₁ ^ 2 ∧
      (∀ d ∈ [ρ.dev₂, if ρ.dev₀ ≠ 0 then ρ.dev₀ else ρ.dev₂], ρ.T' * ρ.cell ^ 2 + 256 * (12 * ρ.T') ≤ 12 * d ^ 2) ∧
      (Spec.variance ρ 1 = Spec.variance ρ 2 ∨ Gauss.FitsPlanes (Spec.variance ρ 1) 1 ∧ 1 ≤ 6) := by
    decide +kernel
  obtain ⟨hD, fits, var, T0, b0, b1, p1, p2, third⟩ := facts _ row
  have ⟨short, _, low, _, _, load⟩ := pass
  let K := ρ.checked x κ
  let R : Nonce.Rest := restAt ρ x (shape x κ)
  have D0 : (0 : ℝ) < ρ.D := by exact_mod_cast hD.1
  have T0' : (0 : ℝ) < ρ.T' := by exact_mod_cast T0
  have vj (j : ℕ) : ∃ b, R.var 5 j = Spec.variance ρ b := by
    unfold Nonce.Rest.var; split_ifs; exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩]
  have second (d : ℕ) (h : ρ.T' * ρ.cell ^ 2 + 256 * (12 * ρ.T') ≤ 12 * d ^ 2) : √(ρ.second d ^ 2 - 16 ^ 2) ^ 2 =
      ((12 * d ^ 2 - ρ.T' * ρ.cell ^ 2 - 256 * (12 * ρ.T') : ℕ) : ℝ) / ((12 * ρ.T' : ℕ) : ℝ) := by
    have a2 : (ρ.T' * ρ.cell ^ 2 + 256 * (12 * ρ.T') : ℝ) ≤ 12 * d ^ 2 := by exact_mod_cast h
    rw [Row.second, Real.sq_sqrt (div_nonneg (by linarith) (by linarith)), Real.sq_sqrt (by rw [sub_nonneg, le_div_iff₀ (by linarith)]; linarith),
      Nat.sub_sub, Nat.cast_sub h]
    push_cast; field_simp; ring
  have dev (p : Fin 11) : K.dev p ^ 2 = (R.var 5 p).1 / (R.var 5 p).2 := by
    have a1 : (256 * ρ.T' : ℝ) ≤ ρ.dev₁ ^ 2 := by exact_mod_cast p1
    show (if _ then _ else _ : ℝ) ^ 2 = _
    unfold Nonce.Rest.var Row.dev Row.devZero
    split
    · rw [Real.sq_sqrt (div_nonneg (sq_nonneg _) T0'.le), Real.sq_sqrt (by rw [sub_nonneg, le_div_iff₀ T0']; linarith)]
      simp only [R, restAt, Spec.variance, if_true, Nat.cast_sub p1]
      push_cast; field_simp; ring
    · split
      · have := second _ (p2 _ (.tail _ (.head _)))
        by_cases c : ρ.dev₀ = 0 <;> simpa [R, restAt, Spec.variance, c] using this
      · simpa [R, restAt, Spec.variance] using second _ (p2 _ (.head _))
  have poly (p : Fin 11) : ((sq (polys x)[p.val]!.toList : ℤ) : ℝ) = ρ.D ^ 2 * ∑ k, K.poly p k ^ 2 := by
    rw [polys, getElem!_pos _ _ (by simp), List.getElem_ofFn, sq_listed, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have : Spec.poly (Spec.flat x) p k = if h : p.val < 5 then x.1 (finProdFinEquiv (⟨p, h⟩, k)) else x.2 (finProdFinEquiv (⟨p - 5, by omega⟩, k)) := by
      have := k.isLt
      unfold Spec.poly Spec.flat
      by_cases c : p.val < 5
      · rw [dif_pos c, dif_pos (by rw [finProdFinEquiv_apply_val]; dsimp only; omega)]; rfl
      · rw [dif_neg c, dif_neg (by rw [finProdFinEquiv_apply_val]; dsimp only; omega)]
        refine congrArg x.2 (Fin.ext ?_)
        simp only [finProdFinEquiv_apply_val]; omega
    show ((Spec.poly (Spec.flat x) p k : ℤ) : ℝ) ^ 2 = ρ.D ^ 2 * ((_ : ℤ) / (ρ.D : ℝ)) ^ 2
    rw [← this]; field_simp
  have B : ρ.B ^ 2 ≤ 0.04 := by
    have s : 0 < ρ.scale := by
      have : 0 < ρ.m₀ := by unfold Row.m₀; omega
      have := Real.log_pos (show (1 : ℝ) < 2 by norm_num)
      unfold Row.scale; positivity
    have bt : (ρ.bt : ℝ) ≤ 2000 := by exact_mod_cast b1
    have u : ρ.B ≤ 0.2 := by
      rw [Row.B, div_le_iff₀ s]
      exact (Int.floor_le _).trans (by nlinarith)
    have l : 0 ≤ ρ.B := div_nonneg (by exact_mod_cast Int.floor_nonneg.2 (by positivity)) s.le
    nlinarith
  have mean : avg K.load = ∑ p, (∑ k, K.poly p k ^ 2) / K.dev p ^ 2 := by
    simp only [← avg_value_sq]
    simp only [avg, Checked.load]
    rw [Finset.sum_comm, Finset.sum_div]
    exact Finset.sum_congr rfl fun p _ => by rw [← Finset.sum_div]; ring
  have total : ∑ j ∈ Finset.range (5 + 6), ((sq R.x[j]!.toList : ℤ) : ℝ) * (R.var 5 j).2 / (R.var 5 j).1 ≤ (R.scale : ℝ) ^ 2 / 2 ^ 10 := by
    have sd0 : 0 ≤ sd K.load := Real.sqrt_nonneg _
    have : avg K.load ≤ 1 / 2 ^ 10 := by
      have : 49 * avg K.load + 44.76 * sd K.load ≤ ρ.B ^ 2 - 0.0159925 ^ 2 := load
      norm_num at this ⊢; linarith
    rw [Finset.sum_range (n := 11)]
    refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left this (sq_nonneg (ρ.D : ℝ))).trans (le_of_eq (by simp [R, restAt, div_eq_mul_inv])))
    rw [mean, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [show R.x = polys x from rfl, poly, dev, div_div_eq_mul_div]; ring
  have sq0 (l : List ℤ) : 0 ≤ sq l := List.sum_nonneg fun _ h => by obtain ⟨_, -, rfl⟩ := List.mem_map.1 h; positivity
  refine ⟨⟨by simp [restAt, polys], by dsimp only [restAt]; exact_mod_cast hD, fits, fun v hv => ?_, fun j hj => ?_, total, ?_, ?_, third⟩, fun v hv => ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl <;> exact ⟨(var _).2.1, (var _).2.2.2.1⟩
  · obtain ⟨c, ec⟩ := vj j
    obtain ⟨v1, -, v2, -, v3⟩ := var c
    rw [← ec] at v1 v2 v3
    have one := (Finset.single_le_sum (f := fun j => ((sq R.x[j]!.toList : ℤ) : ℝ) * (R.var 5 j).2 / (R.var 5 j).1)
      (fun j _ => by have : (0 : ℝ) ≤ (sq R.x[j]!.toList : ℤ) := by exact_mod_cast sq0 _
                     positivity) (Finset.mem_range.2 hj)).trans total
    rw [div_le_div_iff₀ (by exact_mod_cast v1) (by norm_num)] at one
    have first : sq R.x[j]!.toList * (R.var 5 j).2 * 2 ^ 10 ≤ R.scale ^ 2 * (R.var 5 j).1 := by exact_mod_cast one
    refine ⟨first, ?_⟩
    have a : ((R.var 5 j).1 : ℤ) ≤ 2 ^ 32 * (R.var 5 j).2 := by exact_mod_cast v3
    have b : (0 : ℤ) < (R.var 5 j).2 := by exact_mod_cast v2
    show sq R.x[j]!.toList ≤ (R.scale * 2 ^ 11) ^ 2
    refine le_of_mul_le_mul_right (a := ((R.var 5 j).2 : ℤ) * 2 ^ 10) ?_ (by positivity)
    nlinarith [mul_le_mul_of_nonneg_left a (sq_nonneg R.scale)]
  · exact scaled_le (fun j => value_le (c := 2⁻¹ ^ 10) (by positivity) (low j) (sharp x _ pass j).1) (by norm_num)
  · refine scaled_le (fun j => value_le (c := 2⁻¹ ^ 20) (by positivity) ?_ (sharp x _ pass j).2) (by norm_num)
    have := pow_le_pow_left₀ (by positivity) (low j) 2
    rw [← pow_mul] at this
    exact this.trans (le_mul_of_one_le_right (sq_nonneg _) (le_add_of_nonneg_right (Real.sqrt_nonneg _)))
  · obtain ⟨k, hk, rfl⟩ := Vector.getElem_of_mem hv
    have (e : Fin 128) : |κ e| < 2 ^ 31 := (short e).trans_lt (by split <;> norm_num)
    rw [Vector.getElem_ofFn, Glaze.Game.selfAdjoint]
    split_ifs
    exacts [this _, by norm_num, by rw [abs_neg]; exact this _]

end Refine.Glaze.Play
