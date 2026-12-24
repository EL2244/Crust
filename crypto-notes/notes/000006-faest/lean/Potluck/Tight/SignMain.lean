import Potluck.Tight.Signing
import Potluck.Quantum.SignMain
/-! The theorems of `Potluck/Spec/TightStatement.lean` with ordinary signatures. -/
namespace Faest.Tight
open Quantum Quantum.Sign Quantum.Final

theorem Final.close (s T b) (G : Good (faest s T b)) {strong} {A : (faest s T b).QPreForger} {q qs qp K α ε}
    (hA : (faest s T b).QPreBounded A q qs qp) (hn : qp + qs ≤ 2 ^ 64) (hU : ∀ pk, (A.run pk).Unitary) (k1 : K ≤ 64) (hK : qp ≤ 2 ^ K)
    (ht : TreeHidesSigning _ strong (remembered _ A) qp K α) (h : Covered _ strong (remembered _ A) q qp ε) :
    probQROM ((faest s T b).qPreGame strong A) ≤ 2 * ε + epsPre (faest s T b) q K α qs := by
  have u := (facts s T b).u
  have h0 := Rat.le_trans (remembered_le strong A) (real_le_keyed strong (remembered_bounded hA))
  have h1 := signing_hop G (small s).1 (small s).2 (remembered_bounded hA) (by omega) (remembered_unitary hU) k1 hK ht
  have one := probQROM_le_one ((faest s T b).qPreGame strong A)
  have p : 0 ≤ epsPre (faest s T b) q K α qs := Rat.add_nonneg
    (Rat.mul_nonneg (Rat.mul_nonneg (by decide) (pow_two_nonneg _)) (Rat.le_trans (max0 _).1 ht.1))
    (step_div_nn (Rat.mul_nonneg (by decide +kernel) (pow_two_nonneg _)) (step_two_pow_pos _))
  clear hA hU ht G
  rcases h with ⟨-, h⟩ | h <;> grind

theorem withSigning : WithSigning := fun s T b _ hT hW _ _ _ _ hA hn hI hU _ k1 hK _ _ _ h3 =>
  have G := Final.good s T b hT hW hI
  ⟨fun ht _ _ hrep hr h0 _ hE => Final.close s T b G (randomised_bounded hA) hn (randomised_unitary hU) k1 hK ht
    (randomised_covered s T b hT hA hn h3 hrep hr h0 hE),
   fun ht hr _ hE => Final.close s T b G hA hn hU k1 hK ht (chosen_covered s T b hT hA hn h3 hr hE)⟩

theorem Final.epsPre_le (C : Ctx) (q K α) {n N : Nat} (h : n ≤ N) : epsPre C q K α n ≤ epsPre C q K α N := by
  have a : (0 : Rat) ≤ q + 2 ^ 32 * n + 1 := Rat.add_nonneg (Rat.add_nonneg Rat.natCast_nonneg
    (Rat.mul_nonneg (by decide +kernel) Rat.natCast_nonneg)) (by decide)
  exact Rat.add_le_add_left.2 (div_le_div_right' (Rat.pow_nonneg (by decide)) (Rat.mul_le_mul_of_nonneg_left (NoKey.sq_mono a
    (Rat.add_le_add_right.2 (Rat.add_le_add_left.2 (Rat.mul_le_mul_of_nonneg_left (Rat.natCast_le_natCast.2 h) (by decide +kernel)))))
    (by decide +kernel)))

theorem signNumbers : SignNumbers := fun s T b strong hT hW A q qs qp hA hn hI hU N m hN hs hm => by
  have h := fun r => withSigning s T b strong hT hW A q qs qp hA hn hI hU 64 (Nat.le_refl _) (by omega)
    (generic (faest s T b) N (q + 2 ^ 22 * 2 ^ m) + 1 / 2 ^ 45) q r fun pk => (hA pk).1 _
  refine ⟨fun hq hrep g ht => Rat.le_trans ((h _).1 ht 1 (1 / 32) hrep (root_of g.1.2 ?_) (by decide +kernel) _ (.head _))
      (Rat.le_trans (add_le (Rat.mul_le_mul_of_nonneg_left (randomised_le (by decide +kernel) g.1.1 g.2 (by omega) hN (Nat.le_refl 1)) (by decide))
        (Final.epsPre_le _ _ _ _ (show qs ≤ N by omega))) ?_),
    fun hq g ht => Rat.le_trans ((h _).2 ht (root_of g.1.2 ?_) _ (.head _))
      (Rat.le_trans (add_le (Rat.mul_le_mul_of_nonneg_left (chosen_le g.1.1 g.2 (by omega) hN) (by decide))
        (Final.epsPre_le _ _ _ _ (show qs ≤ N by omega))) ?_)⟩
  all_goals
    simp only [epsAt, epsPre, generic, calls, Quantum.stat, show (faest s T b).P = s.params from rfl, List.mem_cons, Prod.mk.injEq,
      List.not_mem_nil, or_false] at hq hm ⊢
    clear g hA hn hN hs hT hW hI hU h ht
    first | clear hrep | skip
    clear A T
    repeat' rcases hq with ⟨e, rfl, rfl⟩ | hq
    all_goals first | obtain ⟨e, rfl, rfl⟩ := hq | skip
    all_goals rcases hm with ⟨e', rfl⟩ | ⟨e', rfl⟩ | ⟨e', rfl⟩ <;> revert e e' <;> cases s <;> decide +kernel

end Faest.Tight
