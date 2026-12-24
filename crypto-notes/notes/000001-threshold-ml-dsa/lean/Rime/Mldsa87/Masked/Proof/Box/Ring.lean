import Common.Tools.Challenge
import Common.Tools.Encoding
import Common.Tools.Rounding
import Rime.Mldsa87.Model.Verifier
open Common Common.Negacyclic
noncomputable section
namespace Rime.Mldsa87.MaskedForm
open Classical Finset Function Shared.Games
namespace Ring
def Kept (s : (ℕ → ℤ) × ℕ) : Prop :=
  s.2 ≤ 256 ∧ (∀ k, s.2 ≤ k → s.1 k = 0) ∧ ∑ k ∈ range 256, |s.1 k| ≤ (s.2 : ℤ) - 196
theorem Kept.step {c : ℕ → ℤ} {i j : ℕ} {x : ℤ} (h : Kept (c, i)) (hi : i < 256) (hj : j ≤ i) (hx : |x| = 1) :
    Kept (update (update c i (c j)) j x, i + 1) := by
  obtain ⟨-, h3, h4⟩ := h
  simp only at h3 h4
  refine ⟨by simp only; omega, fun k hk => ?_, ?_⟩
  · simp only at hk ⊢
    rw [update_of_ne (by omega), update_of_ne (by omega)]
    exact h3 k (by omega)
  · have hc : update c i (c j) j = c j := by
      by_cases hji : j = i
      · subst hji; exact update_self ..
      · exact update_of_ne hji ..
    simp only
    rw [sum_abs_update _ (by omega), sum_abs_update _ hi, hc, h3 i le_rfl, hx]
    push_cast
    simp only [abs_zero]
    omega
def turn (o : Out) : (ℕ → ℤ) × ℕ → Fin 256 → (ℕ → ℤ) × ℕ := fun (c, i) j =>
  if i < 256 ∧ j.val ≤ i then (update (update c i (c j)) j
    (if (o (.ofNat _ ((i - 196) / 8))).val.testBit ((i - 196) % 8) then -1 else 1), i + 1) else (c, i)
def ball (o : Out) : (ℕ → ℤ) × ℕ := ((List.ofFn o).drop 8).foldl (turn o) (fun _ => 0, 196)
theorem ball_eq (o : Out) (k : Fin 256) : sampleInBall o k = (ball o).1 k := by
  unfold sampleInBall ball
  generalize (List.ofFn o).drop 8 = l
  rfl
theorem ball_sum (o : Out) : ∑ k : Fin 256, |sampleInBall o k| ≤ 60 := by
  have h : Kept (ball o) := by
    refine foldl_inv Kept (turn o) (fun s j hs => ?_) _ _ ⟨by simp, fun _ _ => rfl, by simp⟩
    obtain ⟨c, i⟩ := s
    simp only [turn]
    split_ifs with h1 h2
    · exact hs.step h1.1 h1.2 (by simp)
    · exact hs.step h1.1 h1.2 (by simp)
    · exact hs
  obtain ⟨h2, -, h4⟩ := h
  rw [sum_range] at h4
  simp only [ball_eq]
  exact h4.trans (by omega)
theorem scale_short {n w η : ℕ} {c : Fin 256 → ℤ} (hc : ∑ k, |c k| ≤ w) {s : Vec n Fq} (hs : size (centred s) ≤ η) :
    size (centred (scale c s)) ≤ w * η := by
  rw [size_le_iff] at hs ⊢
  intro i
  set t : Vec n ℤ := centred s
  have ht : ∀ i, s i = (t i : Fq) := fun i => (ZMod.coe_valMinAbs (s i)).symm
  refine size_le_of_int (e := ∑ e, (if e ≤ i.modNat then c (i.modNat - e) else -c (i.modNat - e)) *
    t (finProdFinEquiv (i.divNat, e))) ?_ ?_
  · simp only [scale, ringMul, Int.cast_sum, Int.cast_mul, apply_ite (Int.cast (R := Fq)), Int.cast_neg]
    refine sum_congr rfl fun e _ => ?_
    rw [ht]
  · have hb : |∑ e, (if e ≤ i.modNat then c (i.modNat - e) else -c (i.modNat - e)) *
        t (finProdFinEquiv (i.divNat, e))| ≤ w * η := by
      refine (abs_sum_le_sum_abs _ _).trans ?_
      have h1 : ∀ e, |(if e ≤ i.modNat then c (i.modNat - e) else -c (i.modNat - e)) *
          t (finProdFinEquiv (i.divNat, e))| ≤ |c (i.modNat - e)| * η := by
        intro e
        have a : |if e ≤ i.modNat then c (i.modNat - e) else -c (i.modNat - e)| = |c (i.modNat - e)| := by
          split_ifs <;> simp
        have b : |t (finProdFinEquiv (i.divNat, e))| ≤ η := by
          have := hs (finProdFinEquiv (i.divNat, e)); rw [Int.abs_eq_natAbs]; exact_mod_cast this
        rw [abs_mul, a]
        exact mul_le_mul_of_nonneg_left b (abs_nonneg _)
      refine (sum_le_sum fun e _ => h1 e).trans ?_
      rw [← sum_mul, show (∑ e, |c (i.modNat - e)|) = ∑ e, |c e| from (Equiv.subLeft i.modNat).sum_comp fun e => |c e|]
      exact mul_le_mul_of_nonneg_right hc (by positivity)
    rw [← Int.natCast_natAbs] at hb
    exact_mod_cast hb
theorem low_short (t : Vec 8 Fq) (i : Fin (8 * 256)) : (t i - ((high t i).val * 2 ^ 13 : Fq)).valMinAbs.natAbs ≤ 4096 := by
  have hr0 : (0 : ℤ) ≤ (t i).val := Int.natCast_nonneg _
  have hr1 : ((t i).val : ℤ) < 8380417 := by exact_mod_cast ZMod.val_lt (t i)
  have hd : ((t i).val - modpm (t i).val 8192) % 8192 = 0 := by unfold modpm; split_ifs <;> omega
  have hb : ((t i).val - modpm (t i).val 8192) / 8192 < 1024 := by unfold modpm; split_ifs <;> omega
  have hb0 : 0 ≤ ((t i).val - modpm (t i).val 8192) / 8192 := by unfold modpm; split_ifs <;> omega
  have hh : ((high t i).val : ℤ) * 8192 = (t i).val - modpm (t i).val 8192 := by
    simp only [high_form, Fin.val_ofNat]
    rw [Nat.mod_eq_of_lt (by omega), Int.toNat_of_nonneg hb0]
    omega
  refine size_le_of_int (e := modpm (t i).val 8192) ?_ (by unfold modpm; split_ifs <;> omega)
  have h2 : (((high t i).val : ℤ) * 8192 : ℤ) = (((t i).val - modpm (t i).val 8192 : ℤ) : Fq) := by rw [hh]
  push_cast at h2
  rw [ZMod.natCast_zmod_val] at h2
  rw [show (2 : Fq) ^ 13 = 8192 by norm_num, h2]; ring
theorem elt_app (A : Mat) (v : Vec 7 Fq) (r : Fin 8) : elt (A.app v) r = fun k => ∑ j, ringMul (A r j) v j k := by
  funext k; simp only [elt, Mat.app, divNat_pair, modNat_pair]
theorem app_scale (A : Mat) (c : Fin 256 → ℤ) (v : Vec 7 Fq) : A.app (scale c v) = scale c (A.app v) := by
  refine ext_ev fun r => ?_
  rw [elt_app, ev_sum, ev_scale, elt_app, ev_sum, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [ev_ringMul, ev_ringMul, ev_scale]; ring
end Ring
theorem encodings : (∀ w1, (w1Encode w1).length = 1024) ∧ Injective w1Encode := by
  refine ⟨fun w1 => ?_, fun w w' h => ?_⟩
  · rw [w1Encode_form, bitPack_length]
  · have := bitPack_inj (b := 4) (by norm_num) (fun i => ZMod.val_lt (w i)) (fun i => ZMod.val_lt (w' i)) ((w1Encode_form _).symm.trans (h.trans (w1Encode_form _)))
    exact funext fun i => ZMod.val_injective _ (congrFun this i)
theorem solves (A : Mat) (tk : Vec 8 Fq) (z : Vec 7 Fq) (h : Vec 8 Bool) (o : Out) :
    let c := sampleInBall o
    let w1 := fun i => useHint (h i) ((A.app z - scale c fun i => ((high tk i).val * 2 ^ 13 : Fq)) i)
    size (centred ((fun k => (523776 * (w1 k).val : Fq)) - (A.app z - scale c tk))) ≤ 769537 := by
  intro c w1
  set t1 : Vec 8 Fq := fun i => ((high tk i).val * 2 ^ 13 : Fq) with ht1
  have h0 : size (centred (scale c (tk - t1))) ≤ 60 * 4096 :=
    Ring.scale_short (by exact_mod_cast Ring.ball_sum o) (size_le_iff.2 fun i => Ring.low_short tk i)
  have e : ((fun k => (523776 * (w1 k).val : Fq)) - (A.app z - scale c tk)) =
      ((fun k => (523776 * (w1 k).val : Fq)) - (A.app z - scale c t1)) + scale c (tk - t1) := by
    rw [scale_sub]; abel
  rw [e]
  refine (size_add _ _).trans ?_
  have h1 : size (centred ((fun k => (523776 * (w1 k).val : Fq)) - (A.app z - scale c t1))) ≤ 523777 :=
    size_le_iff.2 fun k => useHint_near _ _
  omega
end Rime.Mldsa87.MaskedForm
