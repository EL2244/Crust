import MoulinProg.SFirstE
import MoulinProg.SStartCode
/-! The parts of the entry first. -/
namespace Threshold.JPf
open E2E hiding Vec Head
open E2E.RO Fields MM Threshold.Lang Threshold.Moulin Threshold.Moulin.Spec Threshold.Num Threshold.JCode Threshold.Code Classical
variable (O : Oracle)
variable {pub sec : Vec}

theorem word_put {a : Vec} {x v : Nat} (h : Has a x (Moulin.le 8 v)) (hv : v < 2 ^ 64) : word a x = v := by
  have e : ∀ k, k < 8 → a.toList.getD (x + k) 0 = v / 256 ^ k % 256 := fun k hk => by
    rw [getD_toList, h.get (by rw [length_le]; exact hk)]; simp [Moulin.le, tab, hk]
  have g : ∀ n, n ≤ 8 → Num.le a.toList x n = v % 256 ^ n := fun n => by
    induction n with
    | zero => intro _; rw [Nat.pow_zero, Nat.mod_one]; rfl
    | succ n ih => intro hn; rw [le_step, ih (by omega), e n (by omega), Nat.mod_pow_succ, Nat.mul_comm]
  rw [word, g 8 (Nat.le_refl _)]
  exact Nat.mod_eq_of_lt hv
theorem begun_spec (pub hd res : Vec) (hp : 108800 ≤ pub.size ∧ Bnd pub 256) (hh : hd.size = 608 ∧ Bnd hd 256)
    (hr : res.size = 4 ∧ rd res 2 < 2 ^ 64 ∧ rd res 3 < 2 ^ 64) :
    j_begun.Does O [] [pub, hd, res] fun _ out => Bnd (out 0) 256 ∧ rd (out 0) 0 = 2 ∧ rd (out 0) 8745 = 2 ∧ word (out 0) 9040 = rd res 2 ∧
      word (out 0) 9048 = rd res 3 ∧ (∀ n, (1 ≤ n ∧ n < 8736) ∨ 9344 ≤ n → rd (out 0) n = rd pub n) ∧
      ∀ n, n < 608 → n ≠ 9 → n < 304 ∨ 320 ≤ n → rd (out 0) (8736 + n) = rd hd n := by
  obtain ⟨p1, p2⟩ := hp
  obtain ⟨h1, h2⟩ := hh
  obtain ⟨r1, r2, r3⟩ := hr
  vc_start
  vc
  vc_call (j_put64.spec O _ _ (size_slice (by simp; omega)) r2)
  vc_call (j_put64.spec O _ _ (size_slice (by simp; omega)) r3)
  vc
  have b0 := Pf.bnd_of_bytes h_j_put64_0 (le_bytes _ _)
  have b1 := Pf.bnd_of_bytes h_j_put64 (le_bytes _ _)
  have e : ∀ n, n < 608 → rd (wr (splice pub 8736 (splice (splice (wr hd 9 2) 304 hd'_0) 312 hd')) 0 2) (8736 + n) =
      rd (splice (splice (wr hd 9 2) 304 hd'_0) 312 hd') n := fun n hn => by
    rw [rd_wr_ne (by omega), rd_splice_add (by simp; omega) (by simp; omega)]
  refine ⟨(p2.splice (((h2.wr (by decide)).splice b0).splice b1)).wr (by decide), rd_wr_same (by simp; omega), ?_, word_put ?_ r2, word_put ?_ r3,
    fun n hn => by rw [rd_wr_ne (by omega), rd_splice_out (by simp; omega)], fun n a b c => ?_⟩
  · rw [e 9 (by omega), rd_splice_out (by omega), rd_splice_out (by omega), rd_wr_same (by omega)]
  · refine has_iff.2 ⟨by simp [length_le]; omega, fun k hk => ?_⟩
    rw [length_le] at hk
    rw [show 9040 + k = 8736 + (304 + k) by omega, e _ (by omega), rd_splice_out (by omega), rd_splice_add (by omega) (by simp; omega), rd_of_toList h_j_put64_0]
  · refine has_iff.2 ⟨by simp [length_le]; omega, fun k hk => ?_⟩
    rw [length_le] at hk
    rw [show 9048 + k = 8736 + (312 + k) by omega, e _ (by omega), rd_splice_add (by omega) (by simp; omega), rd_of_toList h_j_put64]
  · rw [e n a, rd_splice_out (by omega), rd_splice_out (by omega), rd_wr_ne b]
end Threshold.JPf
