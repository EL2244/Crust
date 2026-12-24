import MoulinProg.HearB0
import MoulinProg.HearCode
/-! The reader of claims. -/
namespace Threshold.JPf
open E2E hiding Vec Head
open E2E.RO Fields MM Threshold.Lang Threshold.Moulin Threshold.Moulin.Spec Threshold.Num Threshold.JCode Threshold.Code Classical
variable (O : Oracle) {s key : Vec} {st : Claim}

open Rd
theorem terns_succ {k : Nat} (h : 1 ≤ k) : Terns s (k + 1) ↔ Terns s k ∧ ((k = 1 ∨ rd s k ≤ 1) ∨ rd s k = 255) := by
  unfold Terns
  rw [forall_lt_succ']
  exact and_congr_right fun _ => by omega
theorem echoed_run (bs : Bnd s 256) : j_echoed.Does O [] [s] fun r _ => r = bit (EchoIs s) := by
  have b1 := bs 1
  have n1 : 1 ≤ nameLen s ∧ nameLen s < 2 ^ 20 := by unfold nameLen; split <;> omega
  vc_start
  vc
  · vc_cut l = nameLen s
    · vc
      all_goals (unfold nameLen; split <;> omega)
    have bl : 1 ≤ l ∧ l < 2 ^ 20 := hcut ▸ n1
    rw [EchoIs, ← hcut]
    vc
    · rw [le_slice_zero (Nat.le_refl _)] at h_load32 h_load32_0
      rw [← h_load32.1, ← h_load32_0.1]
      have la := lenP_le a
      vc_call (j_lenp.spec O a (by omega))
      subst h_j_lenp
      vc
      · vc_call (okv_run O s (l + 8) a b 0 16291530649 ⟨by omega, by omega, by omega⟩ (by omega) (by omega) bs (Nat.le_refl _))
        rw [Nat.add_sub_cancel] at h_j_okv
        vc_for ok = bit (SegV s l (a, b) 0 16291530649 ∧ Terns s k)
        · rw [h_j_okv]
          exact bit_congr ⟨fun c => ⟨c, fun k u v => by omega⟩, And.left⟩
        · have := bit_le (p := SegV s l (a, b) 0 16291530649 ∧ Terns s k)
          vc
          rw [hok, inv, band]
          exact bit_congr (by rw [terns_succ lo_k, and_assoc])
        · vc
          rw [inv]
          exact bit_congr ⟨fun c => ⟨by omega, by omega, c⟩, fun c => c.2.2⟩
      · exact (bit_neg fun c => by have := c.2.1; omega).symm
    · exact (bit_neg fun c => by have := c.1; have := c.2.1; omega).symm
  · exact (bit_neg fun c => by have := c.2.1; omega).symm
theorem tauLen_le : tauLen s ≤ 192 := by
  have k : ∀ (p : Prop) (_ : Decidable p) (n : Nat), n ≤ 192 → n * bit p ≤ 192 := fun p _ n h => Nat.le_trans (Nat.mul_le_mul_left n bit_le) (by omega)
  unfold tauLen
  repeat' split
  all_goals first | exact k _ _ _ (by decide) | decide
theorem claim_run {name : Vec} (bs : Bnd s 256) (hm : name.size = 64 ∧ Bnd name 256) : j_claim.Does O [] [s, name] fun r _ =>
    r = if 197 ≤ s.size ∧ rd s 0 = 5 ∧ slice s 1 64 = name then tauLen s else 0 := by
  have sm := hm.1
  have bm := hm.2
  have tl : tauLen s ≤ 192 := tauLen_le
  vc_start
  vc
  · vc_cut n = tauLen s
    · unfold tauLen
      vc
      · rw [if_pos hc]; exact hn
      · vc_call (echoed_run O (s := slice s 196 (s.size - 196)) bs.slice)
        have := bit_le (p := EchoIs (slice s 196 (s.size - 196)))
        vc
        rw [if_neg (by omega), if_pos hc, hn, h_j_echoed]
      · rw [if_neg (by omega), if_neg (by omega), if_pos hc]; exact hn
      · vc_call (j_okp.spec O (slice s 198 5) 1 0 16291530649 (size_slice (by omega)) (by decide) bs.slice (Nat.le_refl _))
        vc_call (j_okp.spec O (slice s 203 45) 10 0 16291530649 (size_slice (by omega)) (by decide) bs.slice (Nat.le_refl _))
        have e1 : SegP (slice s 198 5) 0 1 0 16291530649 ↔ _ := segP_slice (n := 1) (show 198 + 5 ≤ _ by omega)
        have e2 : SegP (slice s 203 45) 0 10 0 16291530649 ↔ _ := segP_slice (n := 10) (show 203 + 45 ≤ _ by omega)
        subst h_j_okp h_j_okp_0
        vc
        rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos hc, hn]
        first | exact congrArg _ (bit_congr (by rw [e1, e2])) | (rw [band, band]; exact congrArg _ (bit_congr (by rw [e1, e2])))
      · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg hc]
    have bn0 : n ≤ 192 := hcut ▸ tl
    vc
    rw [hn, h_same, band, hcut]
    exact mul_bit ⟨fun c => ⟨hc, c⟩, And.right⟩
  · rw [if_neg fun c => hc c.1]
theorem claim_spec {name : Vec} {nm : Y} (bs : Bnd s 256) (hn : name.toList = bytesOf nm) :
    j_claim.Does O [] [s, name] fun r _ => (r ≠ 0 → ∃ st, Reads s st) ∧
      ∀ st, Reads s st → r = if st.name = nm ∧ st.Form then st.tau.length else 0 := by
  have bn : Bnd name 256 := Pf.bnd_of_bytes hn fun x hx => by obtain ⟨k, _, rfl⟩ := List.mem_map.1 hx; exact Fin.isLt _
  refine (claim_run O bs ⟨by rw [size_of_toList hn, hear_y], bn⟩).mono fun r _ e => ⟨fun c => ?_, fun st h => ?_⟩
  · split at e
    · next a => exact tau_to bs a.1 a.2.1 (e ▸ c)
    · exact absurd e c
  · have l := h.laid
    have z := h.facts.2.2.1.1
    have g := l.name.slice
    rw [hear_y] at g
    have q : slice s 1 64 = name ↔ st.name = nm := by
      rw [← Array.toList_inj, g, hn]
      exact ⟨fun c => funext fun k => Fin.ext (by simpa [bytesOf] using congrArg (·[k.val]?) c), congrArg _⟩
    rw [e, tau_of bs h]
    by_cases c : st.name = nm
    · rw [if_pos ⟨by omega, l.zero, q.2 c⟩]; simp only [c, true_and]
    · rw [if_neg fun d => c (q.1 d.2.2), if_neg fun d => c d.1]
end Threshold.JPf
