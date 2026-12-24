import Pingo.Powers.Statement.Game
import Common.Tools.Calls
/-! The figure of Theorem P, and the calls of the simulator. -/
noncomputable section
namespace Pingo.Powers.Proof
open Common Finset Function Classical Setting
open scoped ENNReal
variable {G : Setting}

theorem two_le : (1 : ℝ) + 1 / 2 ^ 130 ≤ 2 ^ (0.1 : ℝ) := by
  have h : (1 + 1 / 2 ^ 130 : ℝ) ^ 10 ≤ 2 := by
    calc (1 + 1 / 2 ^ 130 : ℝ) ^ 10 ≤ (1 + 1 / 100) ^ 10 := by gcongr; norm_num
      _ ≤ 2 := by norm_num
  refine le_of_pow_le_pow_left₀ (n := 10) (by norm_num) (by positivity) (h.trans (le_of_eq ?_))
  rw [← Real.rpow_natCast, ← Real.rpow_mul two_pos.le]
  norm_num

set_option exponentiation.threshold 600 in
theorem figure : Figure := fun Q N hN => by
  have n : (N : ℝ) ≤ 2 ^ 64 := by exact_mod_cast hN
  have q : (0 : ℝ) ≤ Q := Nat.cast_nonneg Q
  have a : (N : ℝ) / 2 ^ 224 ≤ 1 / 2 ^ 160 := by
    calc (N : ℝ) / 2 ^ 224 ≤ 2 ^ 64 / 2 ^ 224 := by gcongr
      _ = _ := by norm_num
  have b : (Q : ℝ) * N ^ 2 / 2 ^ 512 ≤ Q * (1 / 2 ^ 130 / 2 ^ 254) := by
    calc (Q : ℝ) * N ^ 2 / 2 ^ 512 ≤ Q * (2 ^ 64) ^ 2 / 2 ^ 512 := by gcongr
      _ = _ := by rw [mul_div_assoc]; norm_num
  have c : (2 : ℝ) ^ (-253.9 : ℝ) = 2 ^ (0.1 : ℝ) / 2 ^ 254 := by
    rw [← Real.rpow_natCast, ← Real.rpow_sub two_pos]; norm_num
  have d : (Q : ℝ) * ((1 + 1 / 2 ^ 130) / 2 ^ 254) ≤ Q * (2 ^ (0.1 : ℝ) / 2 ^ 254) := by gcongr; exact two_le
  have e : (Q : ℝ) * ((1 + 1 / 2 ^ 130) / 2 ^ 254) = Q / 2 ^ 254 + Q * (1 / 2 ^ 130 / 2 ^ 254) := by ring
  rw [bound, c]
  linarith

theorem advance_calls (o : G.FCall → Bool) (L : G.Lay) (v : G.View) (e : G.Str) {n : ℕ} (h : ∀ z, (o (.hash z)).toNat ≤ n) :
    (advance (R := FCall.Ans G) (fun z => call (FCall.hash z)) L v e).Calls o n := by
  unfold advance
  split
  · trivial
  · exact ⟨h _, fun _ => trivial⟩

theorem reply_calls (o : G.FCall → Bool) (s : G.Sim) (i ν e) {n : ℕ} (h : ∀ z, (o (.hash z)).toNat ≤ n) :
    (simulator (.reply i ν e) s).Calls o n := by
  simp only [simulator]
  split
  · split_ifs
    · refine Prog.Calls.bind (b := 0) (advance_calls o _ _ e h) fun a => ?_
      split
      · trivial
      · exact fun _ => trivial
    · trivial
  · trivial

theorem verdict_calls (o : G.FCall → Bool) (s : G.Sim) (i ν y) {n : ℕ} (h : ∀ z, (o (.judge i ν z)).toNat ≤ n) :
    (simulator (.verdict i ν y) s).Calls o n := by
  simp only [simulator]
  split
  · split_ifs
    · trivial
    all_goals exact ⟨h _, fun _ => trivial⟩
  · trivial

theorem forwards : Forwards := fun G s => by
  refine ⟨fun _ => rfl, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun i ν x => ⟨_, rfl, fun a => ?_⟩,
    fun k => ⟨_, rfl⟩, fun i ν e => ⟨reply_calls _ s i ν e fun _ => le_rfl, reply_calls _ s i ν e fun _ => le_rfl⟩,
    fun i ν y => ⟨verdict_calls _ s i ν y fun _ => le_rfl, verdict_calls _ s i ν y fun _ => by simp⟩⟩
  split
  · exact fun _ => trivial
  · trivial

end Pingo.Powers.Proof
