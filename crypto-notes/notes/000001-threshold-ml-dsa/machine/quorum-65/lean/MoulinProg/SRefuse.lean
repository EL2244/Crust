import MoulinProg.SStartA0
import MoulinProg.HearCode
/-! Starts, and calls of hear, that stop at the tests of the store or the stored share, of lengths and of heads. -/
namespace Threshold.JPf
open E2E hiding Vec Head
open Threshold.Lang Threshold.JCode Threshold.Code Classical
variable (O : Oracle) (pub sec inp msg priv coins : Vec) (bi : Bnd inp 256) (bm : Bnd msg 256)

def HeadIs (msg : Vec) (o : Nat) : Prop := 193 ≤ rd msg (o + 9) ∧ rd msg (o + 9) < 192 + rd msg (o + 8) ∧ rd msg (o + 8) ≤ rd msg (o + 10) ∧
  2 * rd msg (o + 9) < 384 + rd msg (o + 10) ∧ rd msg (o + 10) ≤ 128 ∧ rd msg (o + 9) < 192 + rd msg (o + 11) ∧
  (rd msg (o + 11) ≤ rd msg (o + 8) ∨ rd msg (o + 11) + 383 ≤ 2 * rd msg (o + 9))
def Quits (pub sec : Vec) (tr : Events) : Prop := tr = [.commit (pub.toList, sec.toList), .reply [] []]
theorem bit_zero {p : Prop} [Decidable p] : bit p = 0 ↔ ¬ p := by by_cases p <;> simp [bit, *]
include bi bm

theorem keygen_quits (h : rd pub 0 = 0 → priv.size = 1248 → ¬ HeadIs msg 1185) : j_keygene.Gives O [pub, sec, inp, msg, priv, coins] (Quits pub sec) := by
  vc_start
  vc_step 2
  · vc; rfl
  have h := h (by omega)
  clear hc h_j_used
  vc_step 2
  · vc; rfl
  have h := h (by omega)
  vc_step 4
  · vc; rfl
  rw [h_j_comok, bit_zero] at hc
  exact absurd (.inl (.inl h)) hc
theorem batch_quits (h : rd pub 0 = 0 → priv.size = 26528 → ¬ HeadIs msg 7808) : j_batche.Gives O [pub, sec, inp, msg, priv, coins] (Quits pub sec) := by
  vc_start
  vc_step 2
  · vc; rfl
  have h := h (by omega)
  clear hc h_j_used
  vc_step 2
  · vc; rfl
  have h := h (by omega)
  vc_step 5
  · vc; rfl
  rw [h_j_comok, h_j_set, bit_and', bit_zero] at hc
  exact absurd (fun c => h c.1) hc
theorem leave_quits (h : rd pub 0 = 0 → priv.size = 26528 → HeadIs msg 7808 → ¬ HeadIs msg 7821) :
    j_leavee.Gives O [pub, sec, inp, msg, priv, coins] (Quits pub sec) := by
  vc_start
  vc_step 2
  · vc; rfl
  have h := h (by omega)
  clear hc h_j_used
  vc_step 2
  · vc; rfl
  have h := h (by omega)
  vc_step 6
  · vc; rfl
  rw [h_j_comok_0, h_j_comok, h_j_set, bit_and', bit_and', bit_and', bit_zero] at hc
  exact absurd (fun c => h c.1.1.1 c.1.1.2) hc
theorem join_quits (h : rd pub 0 = 0 → priv.size = 1248 → HeadIs msg 1185 → ¬ HeadIs msg (1197 + 1184 * rd msg 1195)) :
    j_joine.Gives O [pub, sec, inp, msg, priv, coins] (Quits pub sec) := by
  have b := bm 1195
  vc_start
  vc_step 2
  · vc; rfl
  have h := h (by omega)
  clear hc h_j_used
  vc_step 2
  · vc; rfl
  have h := h (by omega)
  vc_step 4
  · vc; rfl
  rw [h_j_comok, bit_zero] at hc
  have h := h (Classical.not_not.1 fun c => hc (.inl (.inl c)))
  rw [← ho] at h
  vc_step 5
  · vc; rfl
  rw [h_j_comok, h_j_set, bit_and', bit_and', bit_zero] at hc
  exact absurd (fun c => h c.1.1) hc
theorem hear_quits (h : msg.size = 6637 → priv.size = 25280 → HeadIs msg 6624 → rd msg 6636 < rd msg 6634 → slice inp 0 64 ≠ slice msg 0 64) :
    j_hear.Gives O [pub, sec, inp, msg, priv, coins] (Quits pub sec) := by
  vc_start
  vc_step 1
  · vc; rfl
  have h := h (by omega) (by omega)
  vc_step 6
  · vc; rfl
  rw [h_j_comok, h_same, bit_and', bit_and', bit_and', bit_zero] at hc
  exact absurd (fun c => h c.1.1.1 (by omega) c.2) hc
end Threshold.JPf
