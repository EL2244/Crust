import ExactSeeds.Proof.ValuesTests
import Common.Tools.Challenge
import Common.Tools.Prog
/-! # With no lie the steps after the message give the standard's pass -/
noncomputable section
namespace ExactSeeds.Proof
open Classical Finset Common
open LowerBounds.Exact (fixedHash)

theorem split : Split := fun _ _ _ _ => rfl

/-! ## The shifts -/

theorem abs_shift {n : ℕ} (o : Out) {s : Vec n ℤ} (hs : size s ≤ 4) (i) : |scale (sampleInBall o) s i| ≤ 196 :=
  abs_scale_challenge o s 4 (size_le_iff_abs.1 hs) i
theorem abs_hint_shift (o : Out) (t : Vec 6 Fq) (k) : |scale (sampleInBall o) (low t) k| ≤ 200704 :=
  abs_scale_challenge o (low t) 4096 (size_le_iff_abs.1 (size_low_le t)) k
theorem scale_modq_apply {n : ℕ} (c : Chal) (s : Vec n ℤ) (i) : scale c (modq s) i = ((scale c s i : ℤ) : Fq) := by
  rw [← modq_scale]; rfl

/-! ## The three tests on vectors -/

/-- All places of the low part pass exactly if the standard's test on the low bits passes. -/
theorem lowTest_vec (w : Vec 6 Fq) {e : Vec 6 ℤ} (he : ∀ k, |e k| ≤ 196) :
    (∀ k, ¬ Refused (leakW w e k)) ↔ size (lowBits (w - modq e)) < 261888 - 196 := by
  rw [size_lt_iff (by norm_num)]
  refine forall_congr' fun k => ?_
  have := (lowTest (w k) (e k) (he k)).1
  rw [leakW, this, not_not, Int.abs_eq_natAbs]
  simp only [lowBits_form, modq, Pi.sub_apply]
  omega
/-- All places of the nonce pass exactly if the standard's test on the response passes. -/
theorem nonceTest_vec {n : ℕ} {y e : Vec n ℤ} (hy : ∀ i, -524287 ≤ y i ∧ y i ≤ 524288) (he : ∀ i, |e i| ≤ 196) :
    (∀ i, ¬ Refused (leakY y e i)) ↔ size (centred (modq y + modq e)) < 524288 - 196 := by
  rw [size_lt_iff (by norm_num)]
  refine forall_congr' fun i => ?_
  have a := hy i
  have b := abs_le.1 (he i)
  have c : centred (modq y + modq e) i = y i + e i :=
    Regularity.centred_of (Int.cast_add _ _).symm (by omega) (by omega)
  rw [leakY, passY_iff a.1 a.2 (he i), c]
  omega
/-- If the low part passes, a place hints by the rule exactly if MakeHint marks it. -/
theorem hints_iff_makeHint {w : Vec 6 Fq} {e e' : Vec 6 ℤ} (he : ∀ k, |e k| ≤ 196) (he' : ∀ k, |e' k| ≤ 200704)
    (h : ∀ k, ¬ Refused (leakW w e k)) (k) :
    Hints (top (w k)) (e' k) (kappa (w k) + e k) ↔ makeHint (-modq e') (w - modq e + modq e') k = true := by
  obtain ⟨a, b⟩ := lowTest (w k) (e k) (he k)
  obtain ⟨-, b1, b2, -⟩ := b (h k)
  rw [b1, b2, hintRule _ _ (not_not.1 (mt a.2 (h k))) (he' k), makeHint_form, decide_eq_true_iff, add_neg_cancel_right]
  rfl
theorem card_hints_eq_weight {w : Vec 6 Fq} {e e' : Vec 6 ℤ} (he : ∀ k, |e k| ≤ 196) (he' : ∀ k, |e' k| ≤ 200704)
    (h : ∀ k, ¬ Refused (leakW w e k)) :
    #{k | Hints (top (w k)) (e' k) (kappa (w k) + e k)} = weight (makeHint (-modq e') (w - modq e + modq e')) :=
  congrArg card (filter_congr fun k _ => hints_iff_makeHint he he' h k)
theorem tops_eq_highBits {w : Vec 6 Fq} (h : ∀ k, kappa (w k) ≠ -1) : tops w = highBits w :=
  funext fun k => top_eq_high (h k)
theorem ne_lone_of_pass {w : Fq} {e : ℤ} (h : ¬ Refused (leakAt (kindW w) (distW w) e)) : kappa w ≠ -1 :=
  fun x => h ((refused_leakAt ..).2 (.inl (kindW_lone.2 x)))

/-- `A z - c t = A y - c s₂`. -/
theorem app_response (A : Mat) (s : Pair) (c : Chal) (y : Vec 5 Fq) :
    A.app (y + scale c (modq s.1)) - scale c (image A s) = A.app y - scale c (modq s.2) := by
  rw [app_add, app_scale, Common.image, scale_add]; abel
/-- `A z - c t₁ 2^d = A y - c s₂ + c t₀`. -/
theorem app_response_high (A : Mat) (s : Pair) (c : Chal) (y : Vec 5 Fq) :
    A.app (y + scale c (modq s.1)) - scale c (scaleUp (high (image A s))) =
      A.app y - scale c (modq s.2) + scale c (modq (low (image A s))) := by
  rw [← app_response, ← sub_scaleUp_high, scale_sub]; abel
/-- If the low part passes, the coordinator's hint is the standard's. -/
theorem assemble_eq (A : Mat) (s : Pair) (ct : Bytes) {c : Chal} (y : Vec 5 Fq) (he : ∀ k, |scale c s.2 k| ≤ 196)
    (h : ∀ k, ¬ Refused (leakW (A.app y) (scale c s.2) k)) :
    assemble A (image A s) (tops (A.app y)) ct c (y + scale c (modq s.1)) =
      ⟨ct, y + scale c (modq s.1), makeHint (-scale c (modq (low (image A s))))
        (A.app y - scale c (modq s.2) + scale c (modq (low (image A s))))⟩ := by
  rw [assemble, app_response_high]
  refine congrArg (Sig.mk ct _) (funext fun k => ?_)
  rw [makeHint_form, add_neg_cancel_right, tops, ((lowTest _ _ (he k)).2 (h k)).2.1, ← scale_modq_apply]
  simp only [highBits_form]
  rfl

/-! ## One attempt under a fixed hash -/

/-- The commitment hash and the challenge under a fixed function. -/
theorem challengeOf_fixed (H : Bytes → Out) (mu : Bytes) (w1 : Tops) : challengeOf (fixedHash H) mu w1 =
    pure (take 48 (H (mu ++ w1Encode w1)), sampleInBall (H (take 48 (H (mu ++ w1Encode w1))))) := rfl
/-- The standard's four tests, as the two norm tests on places and the count of the places that hint. -/
theorem stock_tests (w : Vec 6 Fq) {y d : Vec 5 ℤ} {e e' : Vec 6 ℤ} (hy : ∀ i, -524287 ≤ y i ∧ y i ≤ 524288)
    (hd : ∀ i, |d i| ≤ 196) (he : ∀ k, |e k| ≤ 196) (he' : ∀ k, |e' k| ≤ 200704) :
    (size (centred (modq y + modq d)) < 524288 - 196 ∧ size (lowBits (w - modq e)) < 261888 - 196 ∧
      size (centred (modq e')) < 261888 ∧ weight (makeHint (-modq e') (w - modq e + modq e')) ≤ 55) ↔
    (∀ k, ¬ Refused (leakW w e k)) ∧ (∀ i, ¬ Refused (leakY y d i)) ∧
      #{k | Hints (top (w k)) (e' k) (kappa (w k) + e k)} ≤ 55 := by
  have t0 : size (centred (modq e')) < 261888 :=
    ((size_centred_modq _).trans (size_le_iff_abs.2 he' : size e' ≤ 200704)).trans_lt (by norm_num)
  rw [← lowTest_vec w he, ← nonceTest_vec hy hd, and_iff_right t0, and_left_comm]
  exact and_congr_right fun a => by rw [card_hints_eq_weight he he' a]
/-- All marks are 0 exactly if no part overflows and all places pass. -/
theorem clear_iff (σ : Slots) (lw : Leak 6) (ly : Leak 5) : σ.low.Clear lw ∧ σ.ClearY ly ↔
    ¬ σ.Over lw ly ∧ (∀ k, ¬ Refused (lw k)) ∧ ∀ i, ¬ Refused (ly i) := by
  rw [forall_parts ly fun x => ¬ Refused x]
  simp only [Slots.ClearY, Sorting.Clear, Slots.Over, not_or]
  tauto
theorem over_shift (σ : Slots) (w : Vec 6 Fq) (y : Vec 5 ℤ) (e e' : Vec 6 ℤ) (d d' : Vec 5 ℤ) :
    σ.Over (leakW w e) (leakY y d) ↔ σ.Over (leakW w e') (leakY y d') := by
  simp only [Slots.Over, keptOf_leakY, freshOf_leakY]
  rw [near_leakW w e e', near_leakY _ (keptOf d) (keptOf d'), near_leakY _ (freshOf d) (freshOf d')]

/-- With a lone point the standard's pass refuses, whatever the hash gives. -/
theorem pass_lone (H : Bytes → Out) (A : Mat) {s : Pair} (mu : Bytes) (y : Vec 5 ℤ) (h2 : size s.2 ≤ 4) {k}
    (hk : kappa (A.app (modq y) k) = -1) : pass (fixedHash H) A s mu y = pure none := by
  simp only [pass, challengeOf_fixed, Prog.pure_eq, Prog.ret_seq]
  refine congrArg Prog.ret (if_neg fun h => ?_)
  have := h.2.1
  rw [← modq_scale, ← lowTest_vec _ (abs_shift _ h2)] at this
  exact ne_lone_of_pass (this k) hk
/-- The standard's pass under a fixed hash, in the terms of the slots. -/
theorem pass_fixed (H : Bytes → Out) (A : Mat) {s : Pair} (mu : Bytes) {y : Vec 5 ℤ} (h1 : size s.1 ≤ 4) (h2 : size s.2 ≤ 4)
    (hy : ∀ i, -524287 ≤ y i ∧ y i ≤ 524288) {w : Vec 6 Fq} {ct : Bytes} {c : Chal} (hw : w = A.app (modq y))
    (hct : ct = take 48 (H (mu ++ w1Encode (tops w)))) (hc : c = sampleInBall (H ct)) :
    pass (fixedHash H) A s mu y = pure (if (∀ k, ¬ Refused (leakW w (scale c s.2) k)) ∧ (∀ i, ¬ Refused (leakY y (scale c s.1) i)) ∧
      #{k | Hints (top (w k)) (scale c (low (image A s)) k) (kappa (w k) + scale c s.2 k)} ≤ 55 then
      some (assemble A (image A s) (tops w) ct c (modq y + scale c (modq s.1))) else none) := by
  have hd (i) : |scale c s.1 i| ≤ 196 := hc ▸ abs_shift _ h1 i
  have he (k) : |scale c s.2 k| ≤ 196 := hc ▸ abs_shift _ h2 k
  have he' (k) : |scale c (low (image A s)) k| ≤ 200704 := hc ▸ abs_hint_shift _ _ k
  by_cases lone : ∀ k, kappa (w k) ≠ -1
  · have t := stock_tests w hy hd he he'
    simp only [modq_scale] at t
    simp only [pass, challengeOf_fixed, Prog.pure_eq, Prog.ret_seq]
    rw [← hw, ← tops_eq_highBits lone, ← hct, ← hc]
    refine congrArg Prog.ret ?_
    by_cases p : (∀ k, ¬ Refused (leakW w (scale c s.2) k)) ∧ (∀ i, ¬ Refused (leakY y (scale c s.1) i)) ∧
      #{k | Hints (top (w k)) (scale c (low (image A s)) k) (kappa (w k) + scale c s.2 k)} ≤ 55
    · rw [if_pos p, if_pos (t.2 p), hw, assemble_eq A s ct _ he (hw ▸ p.1)]
    · rw [if_neg p, if_neg (mt t.1 p)]
  · obtain ⟨k, hk⟩ := not_forall.1 lone
    rw [pass_lone H A mu y h2 (hw ▸ not_not.1 hk), if_neg fun p => hk (ne_lone_of_pass (p.1 k))]
/-- The steps after the message under a fixed hash, with the count resolved. -/
theorem honest_fixed (H : Bytes → Out) (σ : Slots) {B : ℤ} (A : Mat) {s : Pair} (mu : Bytes) (y : Vec 5 ℤ) {m : Vec 6 ℤ}
    (h2 : size s.2 ≤ 4) (hm : ∀ k, 0 ≤ m k ∧ m k ≤ B) {w : Vec 6 Fq} {ct : Bytes} {c : Chal} (hw : w = A.app (modq y))
    (hct : ct = take 48 (H (mu ++ w1Encode (tops w)))) (hc : c = sampleInBall (H ct)) :
    honest (fixedHash H) σ B A s mu y m = pure (if ¬ σ.Over (leakW w 0) (leakY y 0) ∧
      (∀ k, ¬ Refused (leakW w (scale c s.2) k)) ∧ (∀ i, ¬ Refused (leakY y (scale c s.1) i)) ∧
      #{k | Hints (top (w k)) (scale c (low (image A s)) k) (kappa (w k) + scale c s.2 k)} ≤ 55 then
      some (assemble A (image A s) (tops w) ct c (modq y + scale c (modq s.1))) else none) := by
  have he (k) : |scale c s.2 k| ≤ 196 := hc ▸ abs_shift _ h2 k
  have he' (k) : |scale c (low (image A s)) k| ≤ 200704 := hc ▸ abs_hint_shift _ _ k
  have e : (fun k => top (w k)) = tops w := rfl
  simp only [honest, challengeOf_fixed, Prog.pure_eq, Prog.ret_seq]
  rw [← hw, e, ← hct, ← hc]
  refine congrArg Prog.ret (if_congr ?_ rfl rfl)
  rw [← and_assoc, clear_iff, over_shift σ w y _ 0 _ 0, and_assoc, and_assoc]
  refine and_congr_right fun _ => and_congr_right fun a => and_congr_right fun _ => ?_
  exact countRule B (tops w) _ (fun k => kappa (w k) + scale c s.2 k) m (fun k => (passW_iff _ (he k)).1 (a k)) hm he'

theorem exact : Exact := fun H σ B A s mu y m h1 h2 hy hm => by
  rw [honest_fixed H σ A mu y h2 hm rfl rfl rfl]
  by_cases o : σ.Over (leakW (A.app (modq y)) 0) (leakY y 0)
  · rw [if_pos o, if_neg fun h => h.1 o]
  · rw [if_neg o, pass_fixed H A mu h1 h2 hy rfl rfl rfl]
    exact congrArg pure (if_congr (and_iff_right o) rfl rfl)
end ExactSeeds.Proof
