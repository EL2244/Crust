import Potluck.Spec.TightIdeal
import Potluck.Tight.SignMain
/-! The theorems of `Potluck/Spec/TightIdeal.lean`. -/
namespace Faest.Tight
open Quantum Quantum.Sign Quantum.Final Final

theorem numbersIdeal : NumbersIdeal := fun s T b strong hT hW A q qp hA hp hI hU hq g => by
  obtain ⟨hk, ht⟩ := g
  refine Rat.le_trans (unforgeable s T b strong hT hW A q qp hA hp hI hU 64 (Nat.le_refl _) hp _ ht) ?_
  refine Rat.le_trans (Rat.add_le_add_right.2 (Rat.mul_le_mul_of_nonneg_left
    (Rat.le_trans (Rat.add_le_add_right.2 hk) (Rat.add_le_add_left.2 (stat_mono _ q hp))) (Rat.mul_nonneg (by decide) Rat.natCast_nonneg))) ?_
  simp only [stat, generic, Ctx.qidealTreeZero, show (faest s T b).P = s.params from rfl, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hq ⊢
  clear hk ht hU hA hp A hT hW hI T
  rcases hq with ⟨e, rfl⟩ | ⟨e, rfl⟩ | ⟨e, rfl⟩ <;> revert e <;> cases s <;> decide +kernel

theorem thresholdNumbersIdeal : ThresholdNumbersIdeal := by
  intro s T b m t f r hn G E hc hs A q hA F strong h n hT hW hI hU e hq hF g
  obtain ⟨hk, ht⟩ := g
  subst e
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hq
  refine Rat.le_trans (threshold s T b m t f r hn E hc hs A _ hA hT hW hI hU rfl (if n ≤ 2 ^ 50 then 50 else 64) (by split <;> omega)
    (by show n ≤ _; split <;> rcases hq with ⟨-, -, e⟩ | ⟨-, -, e⟩ | ⟨-, -, e⟩ <;> omega) F strong (h + 3 * n) _
    (fun t => by simp only [Static.qReduction]; split <;> split <;> omega)
    ⟨ht.1, ht.2.1, fun f v hv => ht.2.2 f v (Nat.le_trans hv (by split <;> omega))⟩) ?_
  refine Rat.le_trans (Rat.add_le_add_left.2 (Rat.add_le_add_right.2 hF)) (Rat.le_trans (Rat.add_le_add_right.2 (Rat.add_le_add_right.2
    (Rat.mul_le_mul_of_nonneg_left (Rat.add_le_add_right.2 hk) (Rat.mul_nonneg (by decide) Rat.natCast_nonneg)))) ?_)
  simp only [G, stat, generic, Ctx.qidealTreeZero, Static.epsQuantum, show (faest s T b).P = s.params from rfl] at hq ⊢
  clear hF hk ht hU hA hT hW hI F A hs hc E G T hn
  rcases hq with ⟨e, rfl, rfl⟩ | ⟨e, rfl, rfl⟩ | ⟨e, rfl, rfl⟩ <;> revert e <;> cases s <;> decide +kernel

theorem signNumbersIdeal : SignNumbersIdeal := fun s T b strong hT hW A q qs qp hA hn hI hU N m hN hs hm => by
  have h := fun r => withSigning s T b strong hT hW A q qs qp hA hn hI hU 64 (Nat.le_refl _) (by omega)
    ((faest s T b).qidealTreeZero (q + 2 ^ 22 * 2 ^ m) (2 ^ 22 * N)) q r fun pk => (hA pk).1 _
  refine ⟨fun hq hrep g ht => Rat.le_trans ((h _).1 ht 1 (1 / 256) hrep (root_of g.1.2 ?_) (by decide +kernel) _ (.head _))
      (Rat.le_trans (add_le (Rat.mul_le_mul_of_nonneg_left (randomised_le (by decide +kernel) g.1.1 g.2 (by omega) hN (Nat.le_refl 1)) (by decide))
        (Final.epsPre_le _ _ _ _ (show qs ≤ N by omega))) ?_),
    fun hq g ht => Rat.le_trans ((h _).2 ht (root_of g.1.2 ?_) _ (.head _))
      (Rat.le_trans (add_le (Rat.mul_le_mul_of_nonneg_left (chosen_le g.1.1 g.2 (by omega) hN) (by decide))
        (Final.epsPre_le _ _ _ _ (show qs ≤ N by omega))) ?_)⟩
  all_goals
    simp only [epsAt, epsPre, generic, calls, Ctx.qidealTree, Ctx.qidealTreeZero, Quantum.stat, show (faest s T b).P = s.params from rfl, List.mem_cons, Prod.mk.injEq,
      List.not_mem_nil, or_false] at hq hm ⊢
    clear g hA hn hN hs hT hW hI hU h ht
    first | clear hrep | skip
    clear A T
    repeat' rcases hq with ⟨e, rfl, rfl⟩ | hq
    all_goals first | obtain ⟨e, rfl, rfl⟩ := hq | skip
    all_goals rcases hm with ⟨e', rfl⟩ | ⟨e', rfl⟩ | ⟨e', rfl⟩ <;> revert e e' <;> cases s <;> decide +kernel

theorem idealWeaker : IdealWeaker := fun s T b => by
  have k : (0 : Rat) ≤ (2 ^ (faest s T b).P.lam)⁻¹ := Rat.le_of_lt (Rat.inv_pos.2 (step_two_pow_pos _))
  have l : (128 : Rat) ≤ (faest s T b).P.lam := by
    simp only [show (faest s T b).P = s.params from rfl]; clear k T; cases s <;> decide +kernel
  have z : (1 : Rat) / 2 ^ 45 ≤ 1 / 2 ^ (if (faest s T b).P.lam = 128 then 23 else 38) := by split <;> decide +kernel
  refine ⟨fun strong A q qp h => ?_, fun strong B n w N q h => ⟨h.1, Rat.le_trans h.2 ?_⟩, fun q m h => ?_⟩
  · generalize faest s T b = C at *
    have e : (64 * (q : Rat) ^ 2 + 8 * 2 ^ 86) / 2 ^ C.P.lam + 1 / 2 ^ 45 ≤ C.qidealTreeZero q (2 ^ 86) := by
      have := Rat.mul_nonneg (Rat.add_nonneg (Rat.mul_nonneg (show (0 : Rat) ≤ 64 by decide) (pow_two_nonneg (q : Rat)))
        (show (0 : Rat) ≤ 8 * 2 ^ 86 by decide +kernel)) k
      simp only [Ctx.qidealTreeZero, Rat.div_def _ (2 ^ C.P.lam)]
      generalize ((2 : Rat) ^ C.P.lam)⁻¹ = k at *
      generalize (1 : Rat) / 2 ^ (if C.P.lam = 128 then 23 else 38) = y at *
      grind
    refine ⟨Rat.le_trans h.1 (Std.le_of_eq ?_), Rat.le_trans h.2.1 e, Rat.le_trans h.2.2.1 e,
      fun f v hv B hB => Rat.le_trans (h.2.2.2 f v hv B hB) e⟩
    simp only [generic]; rw [show (2 : Rat) ^ 22 * ((2 ^ 64 : Nat) : Rat) = 2 ^ 86 by decide +kernel]
  · generalize faest s T b = C at *
    have e : (calls C w).2 * q = (((if w then if C.P.lam = 128 then 3 else 5 else 1) * q : Nat) : Rat) := by
      simp only [calls]; cases w <;> by_cases h : C.P.lam = 128 <;> simp [h]
    simp only [generic, Ctx.qidealTree, e]
    refine div_le_div_right' (Rat.pow_nonneg (by decide)) ?_
    have e' : ((2 ^ 22 * N : Nat) : Rat) = 2 ^ 22 * N := by push_cast; rfl
    rw [← e']
    generalize ((if w then if C.P.lam = 128 then 3 else 5 else 1) * q : Nat) = p
    generalize (2 ^ 22 * N : Nat) = c
    have p0 : (0 : Rat) ≤ p := Rat.natCast_nonneg
    have c0 : (0 : Rat) ≤ c := Rat.natCast_nonneg
    have pp := Rat.mul_nonneg p0 p0
    have := Rat.mul_le_mul_of_nonneg_right l (show 0 ≤ (p : Rat) * p + c / 8 by grind)
    grind
  · simp only [generic, Ctx.qidealTreeZero, show (faest s T b).P = s.params from rfl, List.mem_cons, Prod.mk.injEq,
      List.not_mem_nil, or_false] at h ⊢
    clear k l z T
    rcases h with ⟨e, rfl, rfl⟩ | ⟨e, rfl, rfl⟩ | ⟨e, rfl, rfl⟩ <;> revert e <;> cases s <;> decide +kernel

theorem _root_.Faest.qSignNumbersIdeal : QSignNumbersIdeal := fun s T b strong hT hW A q qs qp hA hn h0 N hN => by
  subst h0
  refine ⟨fun hq hrep g => Rat.le_trans (alone (qSignRandomised s T b strong hT hW A q qs 0 hA hn q 1 _ (1 / 32) (fun pk => (hA pk).1 _) hrep
      (root_of g.1.2 ?_) (by decide +kernel) _ (.head _)) (randomised_le (by decide +kernel) (by rw [Nat.zero_add]; exact g.1.1)
        (by rw [Nat.zero_add]; exact g.2) hN (by omega) (Nat.le_refl 1))) ?_,
    fun hq g => Rat.le_trans (alone (qSignChosen s T b strong hT hW A q qs 0 hA hn q _ (fun pk => (hA pk).1 _)
      (root_of g.1.2 ?_) _ (.head _)) (chosen_le (by rw [Nat.zero_add]; exact g.1.1) (by rw [Nat.zero_add]; exact g.2) hN (by omega))) ?_⟩
  all_goals
    simp only [epsAt, generic, calls, Ctx.qidealTree, Quantum.stat, show (faest s T b).P = s.params from rfl, List.mem_cons, Prod.mk.injEq,
      List.not_mem_nil, or_false] at hq ⊢
    clear g hA hn hN hT hW
    first | clear hrep | skip
    clear A T
    repeat' rcases hq with ⟨e, rfl, rfl⟩ | hq
    all_goals first | obtain ⟨e, rfl, rfl⟩ := hq | skip
    all_goals revert e; cases s <;> decide +kernel

end Faest.Tight
