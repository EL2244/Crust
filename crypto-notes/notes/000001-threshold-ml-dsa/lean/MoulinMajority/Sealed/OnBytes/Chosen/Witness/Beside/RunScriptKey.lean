import MoulinMajority.Sealed.OnBytes.Chosen.Witness.Beside.KeyAll
/-! # The run beside a corrupt member: RunScriptKey -/
open MoulinMajority.Witness hiding KeyEarly KeyLate keepK keyR key_early_of' key_late_of key_late_of' make_early make_ok make_values mk0 mk0_ok trio trio_ok trio_on_zero
open MoulinMajority.Witness.Beside
noncomputable section
namespace MoulinMajority.Beside.ByteMove.Run.Script
open MoulinMajority.ByteMove
open MoulinMajority.ByteMove.Run hiding Early' Fits Has Hit KeyRun Keys Late' Plain Sit Tested Tri all_rounds at' commonOf handOf heard hit_one keyRun_of keyRun_zero listOf listed lvl lvl_next lvl_other lvl_out lvl_self number_inj outOf ownOf padEnd padEnd_inj padEnd_length padEnd_one privateOf seatAt spotAt sumOf tableG tablePrf
open MoulinMajority.ByteMove.Run.Script hiding At Kind ListTight SumTight Tight Wk alike_own at_succ check_at depthOf done_at earlyB early_of entry_out hand_deal keys_alike lateB late_of listOf_eq list_one list_zero next_eq out_eq plainOf plain_of stage_at sumForm sumOf_eq tight_at van_padded walk_at wholeB whole_early whole_late widths wk_bind wk_fitted wk_keying wk_listing wk_require wk_spread
open Classical Finset Shared.Games Moulin.Proof Common MoulinMajority.Linking MoulinMajority.Linking.Core
open MoulinMajority.Witness hiding KeyEarly KeyLate keepK keyR key_early_of' key_late_of key_late_of' make_early make_ok make_values mk0 mk0_ok trio trio_ok trio_on_zero
open MoulinMajority.Witness.Beside
variable {t : Task Tri}
def wholeB (t : Task Tri) (a b : ℕ → Sit → Message Tri) (n : ℕ) : Sit → Message Tri := if n < passAt t then a n else b (n - passAt t)
theorem whole_early {a b} (n) (u : n < passAt t) : wholeB t a b n = a n := if_pos u
theorem whole_late {a b} (n) : wholeB t a b (passAt t + n) = b n := by rw [wholeB, if_neg (by omega), Nat.add_sub_cancel_left]
theorem entry_out (k : Kind t) {T δ r N κ} {B : ℕ → Sit → Message Tri} (hB : B 1 = earlyB t T δ r 1) (long : 1 < N)
    (zero : ∀ j c, c ∈ Tri.corrupt → T j c = 0 ∧ T c j = 0)
    (done : ∀ j, Witness.after t j (L t T δ r N) = .done (κ j)) (j : Sit) :
    (entryAt t T δ r [] (N - 1) j (κ j)).out = outOf t (plainOf T) (dithOf t δ) B κ j := by
  rw [out_eq k hB (done j)]
  simp only [entryAt, show N - 1 + 1 = N by omega, own_ge_twoC t T δ r zero long j k.k]
  simp [passedAfter]
end MoulinMajority.Beside.ByteMove.Run.Script
namespace MoulinMajority.Beside.ByteMove.Run
open MoulinMajority.ByteMove
open MoulinMajority.ByteMove.Run hiding Early' Fits Has Hit KeyRun Keys Late' Plain Sit Tested Tri all_rounds at' commonOf handOf heard hit_one keyRun_of keyRun_zero listOf listed lvl lvl_next lvl_other lvl_out lvl_self number_inj outOf ownOf padEnd padEnd_inj padEnd_length padEnd_one privateOf seatAt spotAt sumOf tableG tablePrf
open Classical Finset Shared.Games Moulin.Proof Common MoulinMajority.Linking MoulinMajority.Linking.Core
open MoulinMajority.Witness hiding KeyEarly KeyLate keepK keyR key_early_of' key_late_of key_late_of' make_early make_ok make_values mk0 mk0_ok trio trio_ok trio_on_zero
open MoulinMajority.Witness.Beside
open MoulinMajority.ByteMove.Run.Script hiding At Kind ListTight SumTight Tight Wk alike_own at_succ check_at depthOf done_at earlyB early_of entry_out hand_deal keys_alike lateB late_of listOf_eq list_one list_zero next_eq out_eq plainOf plain_of stage_at sumForm sumOf_eq tight_at van_padded walk_at wholeB whole_early whole_late widths wk_bind wk_fitted wk_keying wk_listing wk_require wk_spread
open MoulinMajority.Beside.ByteMove.Run.Script
end MoulinMajority.Beside.ByteMove.Run
