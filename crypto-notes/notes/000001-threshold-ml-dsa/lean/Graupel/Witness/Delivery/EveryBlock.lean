import Graupel.Proof.TwoRealWitRing
import Graupel.Witness.Delivery.EveryBlockSpec
import Graupel.Witness.Delivery.EveryNonce
import Graupel.Witness.Delivery.EveryRare
/-! # Graupel: an evaluator that passes every block -/
noncomputable section
namespace Graupel.Luck.Every
open Classical Common
open Graupel.Proof.Two.Actual.Wit (clear gives)
open Graupel.Proof.Up.Sums.Wit (small_le q6_big)

/-- The secrets of some short key with the table T, if there is one. -/
def secretsOf (T : Table) : rowsSk.Sec × Pair × Gamma :=
  if h : ∃ κ, Short κ ∧ κ.table = T then (h.choose.sk, h.choose.s, h.choose.Γ) else 0
theorem secretsOf_eq {κ : Keys} (h : Short κ) (binds : Binding (κ.table.halvesOk.2.2.1 0)) :
    secretsOf κ.table = (κ.sk, κ.s, κ.Γ) := by
  have ex : ∃ κ', Short κ' ∧ κ'.table = κ.table := ⟨κ, h, rfl⟩
  obtain ⟨h', same⟩ := ex.choose_spec
  rw [secretsOf, dif_pos ex, sk_whole h h' same.symm binds, s_eq h h' same.symm binds, gamma_eq h h' same.symm binds]
/-- A block holds the secrets read off the table and the streams. The ciphertexts hold the plaintexts in the clear. -/
def searching : Evaluator where
  Block := (rowsSk.Sec × Pair × Gamma) × Streams
  eval T α := (secretsOf T, α)
  passes _ := True
  ctNonce b j := ((shows_nonces b.1.1 b.2).choose j, 0)
  ctValue _ b k c := clear ((rejectionTest (generate (seedOf b.1.1) b.2) k c b.1.2.1 b.1.2.2).1.val / P4)
  ctReject _ b k j := let y := generate (seedOf b.1.1) b.2
    clear ((if window (maskBits y k) j then 0 else 1) / P)
  scaled k m x := (x.val * (m * 2 ^ k) / Q : ℕ)
  scaled_near k m x := ⟨0, by simpa only [q6, Int.cast_zero, add_zero] using Proof.Actual.Wit.cut_near k m x⟩
theorem searching_alike : searching.Alike := ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
theorem searching_right {κ : Keys} (h : secretsOf κ.table = (κ.sk, κ.s, κ.Γ)) : searching.Right κ := by
  have block (α) : searching.eval κ.table α = ((κ.sk, κ.s, κ.Γ), α) := congrArg (·, α) h
  refine ⟨fun α k _ => ?_, fun α k c _ _ _ => ?_, searching_alike.products κ⟩
  · have same : (fun j => phase κ.ok (searching.ctNonce ((κ.sk, κ.s, κ.Γ), α) j)) = (shows_nonces κ.sk α).choose :=
      funext fun j => (congrArg _ (zero_mul _)).trans (add_zero _)
    rw [block, same]
    exact (shows_nonces κ.sk α).choose_spec k
  · rw [block, q6]
    refine ⟨gives _ _ ?_ ?_, fun g => gives _ _ ?_ ?_⟩
    · have := small_le (x := -101.49) 102 (by norm_num)
      have := one_div_le_one_div_of_le (by positivity) q6_big
      linarith
    · linarith [small_le (x := -118.55) 119 (by norm_num)]
    · linarith [small_le (x := -123) 123 (by norm_num)]
    · linarith [small_le (x := -123.9) 124 (by norm_num)]
theorem searching_correct : searching.Correct (2 ^ (-990 : ℝ)) := by
  refine le_trans (MeasureTheory.measure_mono fun κ bad => ?_) rare
  exact fun good => bad (searching_right (secretsOf_eq good.1 good.2))
theorem everyBlock : EveryBlock := ⟨searching, fun _ => trivial, searching_correct, searching_alike⟩
end Graupel.Luck.Every
