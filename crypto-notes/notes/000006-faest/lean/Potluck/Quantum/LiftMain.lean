import Potluck.Quantum.LiftRules
import Potluck.Quantum.Main
/-! The theorems of `Spec/QuantumThreshold.lean` and `Spec/QuantumStatic.lean`. All but the compositions are in
`Lift.lean`, `LiftStatic.lean` and `LiftRules.lean`. -/
namespace Faest

theorem qThresholdUnforgeable : QThresholdUnforgeable := Quantum.Lift.compose qPreUnforgeable qPreUnforgeablePRP

namespace Static

theorem qUnforgeable : QUnforgeable := by
  intro s T b n t f r hn G E hc hs A q hA hT hW h0 hp F strong Q hQ
  have hB := QLift.bounded E hA hQ
  rw [h0] at hB
  have le := qToPreROM s T b n t f r hn E hc hs A q hA F strong
  exact ⟨Rat.le_trans le (Rat.add_le_add_right.2 (qPreUnforgeable s T b strong hT hW _ _ _ hB hp)),
    Rat.le_trans le (Rat.add_le_add_right.2 (qPreUnforgeablePRP s T b strong hT hW _ _ _ hB hp))⟩

theorem qNumbers : QNumbers := by
  intro s T b n t f r hn G E hc hs A q hA F strong qp p C B h generic hT hW e hq hF hk ht hj
  subst e
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hq
  refine Rat.le_trans (qUnforgeable s T b n t f r hn E hc hs A _ hA hT hW rfl
    (by show qp ≤ _; rcases hq with ⟨e, -⟩ | ⟨e, -⟩ <;> omega) F strong (3 * h + qp)
    (fun t => by simp only [qReduction]; split <;> split <;> omega)).2 ?_
  have add : ∀ {a b c e : Rat}, a ≤ b → c ≤ e → a + c ≤ b + e := fun h k =>
    Rat.le_trans (Rat.add_le_add_right.2 h) (Rat.add_le_add_left.2 k)
  refine Rat.le_trans (add (add (add
    (Rat.mul_le_mul_of_nonneg_left (Rat.add_le_add_right.2 hk) (Rat.mul_nonneg (by decide) Rat.natCast_nonneg))
    (Rat.mul_le_mul_of_nonneg_left (cc_sumTo fun l _ => cc_sumTo fun J _ => ht l J) (by decide)))
    (Rat.mul_le_mul_of_nonneg_left (cc_sumTo fun j _ => cc_sumTo fun J _ => add (hj false j J) (hj true j J)) (by decide)))
    (Rat.add_le_add_right.2 hF)) ?_
  simp only [generic, h, C, G, Quantum.stat, Ctx.nh, Ctx.D, Ctx.nMarked, epsQuantum, show (faest s T b).P = s.params from rfl] at hq ⊢
  clear hF hk ht hj hA hT hW generic h B C F A hs hc E G T hn
  rcases hq with hq | hq <;> rw [hq.1, hq.2] <;> clear hq <;> cases s <;> decide +kernel

end Static
end Faest
