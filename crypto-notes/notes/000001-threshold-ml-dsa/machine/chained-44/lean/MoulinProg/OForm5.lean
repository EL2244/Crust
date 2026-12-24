import MoulinProg.OForm0
import MoulinProg.OPhaseCode
/-! Admitted cells, and vectors that are written whole. -/
namespace Threshold.JPf
open E2E hiding Vec Head
open E2E.RO Fields MM Threshold.Lang Threshold.Moulin Threshold.Moulin.Spec Threshold.Num Threshold.JCode Threshold.Code Classical
open MM.Share (sym groups)
open Threshold.Pf (Res Coefs Hats IsA IsC IsC8 Tern)
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast
variable (O : Oracle)

theorem sub_mod_int {a b m : Nat} {M : Int} (e : (m : Int) = M) (h : b ≤ a + m) : (((a + m - b) % m : Nat) : Int) = ((a : Int) - b) % M := by
  rw [Int.natCast_emod, show ((a + m - b : Nat) : Int) = (a - b) + m by omega, Int.add_emod_right, e]
theorem adm_iff {v j lo hi : Nat} (hj : j < 122) (h : lo = j * 2 ^ 27) (h' : hi = if j < 121 then lo + 134217728 else 16291530649) :
    (1546657819 ≤ (v + 16291530649 + 1 - hi) % 16291530649 ∧ (v + 16291530649 + 1 - hi) % 16291530649 ≤ (v + 16291530649 - lo) % 16291530649) ∧
      (v + 16291530649 - lo) % 16291530649 < 5496951294 ↔ rowL.Admits v (2 ^ 27 * j : Nat) := by
  have l : hi ≤ 16291530649 := by split at h' <;> omega
  have e0 : ((2 ^ 27 * j : Nat) : Int) / ((134217728 : Nat) : Int) * ((134217728 : Nat) : Int) = (lo : Int) := by omega
  have e1 : min ((lo : Int) + ((134217728 : Nat) : Int)) 16291530649 = (hi : Int) := by split at h' <;> omega
  have e2 := sub_mod_int (a := v) (b := lo) (m := 16291530649) (M := 16291530649) rfl (by omega)
  have e3 := sub_mod_int (a := v + 1) (b := hi) (m := 16291530649) (M := 16291530649) rfl (by omega)
  rw [show ((v + 1 : Nat) : Int) - hi = v - hi + 1 by omega, show v + 1 + 16291530649 = v + 16291530649 + 1 by omega] at e3
  unfold Lighter.Row.Admits
  simp only [e0, e1, ← e2, ← e3, show rowL.wlo = 1546657819 from rfl, show rowL.whi = 5496951294 from rfl]
  omega
theorem _root_.Threshold.JCode.j_admits.spec (v j : Nat) (hv : v < 16291530649) (hj : j < 122) :
    j_admits.Does O [v, j] [] fun r _ => r = bit (rowL.Admits v (2 ^ 27 * j : Nat)) := by
  vc_start
  vc_step 2
  have e4 : hi ≤ 16291530649 := by split at hhi <;> omega
  vc
  exact bit_congr (hup ▸ hdn ▸ adm_iff hj hlo hhi)
theorem put_one {s t : Vec} {x : Nat} {l : List FP} (bs : Bnd s 256) (ht : t.toList = encZ l) (hs : x + lenZ Fields.P l.length ≤ s.size) :
    Put s (splice s x t) x ⟨l, []⟩ := by
  have e1 : body ⟨l, []⟩ = [] ++ encZ l := by rw [encZ_P]; exact List.append_nil _
  rw [Put, e1]
  exact put_more (put_start (by omega)).1 bs (put_start (by omega)).2 ht (encZ_bytes _) rfl (by rw [length_encZ]; exact hs)
theorem word_at {s : Vec} {y n j : Nat} {f : Nat → FP} (h : Wd 8 s y n f) (hj : j < n) : Num.le (slice s (y + 8 * j) 8).toList 0 8 = (f j).val := by
  rw [le_slice_zero (Nat.le_refl _), h.2 j hj]
end Threshold.JPf
